theory Share_Through
  imports Threshold_MLKEM_Release.MLKEM_Keygen
begin

text \<open>
  Facts about Shamir sharings of vectors that the session model needs: sharings add, a map that
  is linear on each share sends a sharing to a sharing (this is the interface a conversion
  between sharings has to meet), a sharing of degree at most d is fixed by its secret and its
  values at d points, and the translation that moves a sharing to prescribed values on a set of
  parties without touching the secret.
\<close>

section \<open>Sharings add, and linear maps act on them share by share\<close>

lemma shamir_eval_Nil [simp]: "shamir_eval s [] x = s"
  by (simp add: shamir_eval_def)

lemma shamir_eval_Cons: "shamir_eval s (c # cs) x = (\<lambda>m. s m + x * shamir_eval c cs x m)"
  by (simp add: shamir_eval_def)

lemma shamir_eval_add:
  "length cs = length cs' \<Longrightarrow>
   shamir_eval (\<lambda>m. s m + s' m) (map2 (\<lambda>c c'. \<lambda>m. c m + c' m) cs cs') x
   = (\<lambda>m. shamir_eval s cs x m + shamir_eval s' cs' x m)"
proof (induction cs cs' arbitrary: s s' rule: list_induct2)
  case Nil show ?case by simp
next
  case (Cons c cs c' cs')
  have "shamir_eval (\<lambda>m. s m + s' m) (map2 (\<lambda>c c'. \<lambda>m. c m + c' m) (c # cs) (c' # cs')) x
      = (\<lambda>m. s m + s' m + x * shamir_eval (\<lambda>m. c m + c' m) (map2 (\<lambda>c c'. \<lambda>m. c m + c' m) cs cs') x m)"
    by (simp add: shamir_eval_Cons)
  also have "\<dots> = (\<lambda>m. s m + s' m + x * (shamir_eval c cs x m + shamir_eval c' cs' x m))"
    by (simp only: Cons.IH)
  also have "\<dots> = (\<lambda>m. shamir_eval s (c # cs) x m + shamir_eval s' (c' # cs') x m)"
    by (simp add: shamir_eval_Cons algebra_simps)
  finally show ?case .
qed

lemma shamir_eval_secret_add:
  "shamir_eval (\<lambda>m. s m + a m) cs x = (\<lambda>m. shamir_eval s cs x m + a m)"
  by (cases cs) (simp_all add: shamir_eval_Cons algebra_simps)

text \<open>A map between vectors that is additive and commutes with scalars.\<close>

definition vlinear :: "(('a \<Rightarrow> 'f::field) \<Rightarrow> ('b \<Rightarrow> 'f)) \<Rightarrow> bool" where
  "vlinear L \<longleftrightarrow> (\<forall>u v. L (\<lambda>i. u i + v i) = (\<lambda>m. L u m + L v m)) \<and> (\<forall>c u. L (\<lambda>i. c * u i) = (\<lambda>m. c * L u m))"

lemma vlinear_add: "vlinear L \<Longrightarrow> L (\<lambda>i. u i + v i) = (\<lambda>m. L u m + L v m)"
  unfolding vlinear_def by blast

lemma vlinear_scale: "vlinear L \<Longrightarrow> L (\<lambda>i. c * u i) = (\<lambda>m. c * L u m)"
  unfolding vlinear_def by blast

text \<open>The interface of a verified linear map between sharings: applied to every share, it
  turns a sharing of s with coefficients cs into the sharing of \<open>L s\<close> with coefficients
  \<open>map L cs\<close>, of the same degree.\<close>

lemma shamir_eval_linear:
  assumes lin: "vlinear L"
  shows "L (shamir_eval s cs x) = shamir_eval (L s) (map L cs) x"
proof (induction cs arbitrary: s)
  case Nil show ?case by simp
next
  case (Cons c cs)
  have "L (shamir_eval s (c # cs) x) = L (\<lambda>m. s m + x * shamir_eval c cs x m)"
    by (simp add: shamir_eval_Cons)
  also have "\<dots> = (\<lambda>m. L s m + L (\<lambda>i. x * shamir_eval c cs x i) m)"
    by (rule vlinear_add[OF lin, where u=s and v="\<lambda>i. x * shamir_eval c cs x i"])
  also have "L (\<lambda>i. x * shamir_eval c cs x i) = (\<lambda>m. x * L (shamir_eval c cs x) m)"
    by (rule vlinear_scale[OF lin, where c=x and u="shamir_eval c cs x"])
  also have "(\<lambda>m. L s m + (\<lambda>m. x * L (shamir_eval c cs x) m) m) = shamir_eval (L s) (map L (c # cs)) x"
    by (simp add: shamir_eval_Cons Cons.IH)
  finally show ?case .
qed

lemma vlinear_mult: "vlinear (\<lambda>v. \<lambda>b. v b * w b)"
  by (simp add: vlinear_def algebra_simps)

lemma vlinear_comp_add:
  assumes "vlinear L1" "vlinear L2" "vlinear L3"
  shows "vlinear (\<lambda>v. \<lambda>m. L3 (L1 v) m + L2 v m)"
  unfolding vlinear_def
proof (intro conjI allI)
  fix u v
  show "(\<lambda>m. L3 (L1 (\<lambda>i. u i + v i)) m + L2 (\<lambda>i. u i + v i) m)
      = (\<lambda>m. L3 (L1 u) m + L2 u m + (L3 (L1 v) m + L2 v m))"
    by (simp add: vlinear_add[OF assms(1)] vlinear_add[OF assms(2)] vlinear_add[OF assms(3)] algebra_simps)
next
  fix c u
  show "(\<lambda>m. L3 (L1 (\<lambda>i. c * u i)) m + L2 (\<lambda>i. c * u i) m) = (\<lambda>m. c * (L3 (L1 u) m + L2 u m))"
    by (simp add: vlinear_scale[OF assms(1)] vlinear_scale[OF assms(2)] vlinear_scale[OF assms(3)] algebra_simps)
qed

section \<open>A sharing is fixed by its secret and its values at d points\<close>

definition evs :: "'f::field list \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "evs ps s cs = map (shamir_eval s cs) ps"

definition cat :: "'f::field list \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "cat ps s vs = the_inv_into {cs. length cs = length ps} (evs ps s) vs"

locale evpts =
  fixes ps :: "'f::{field,finite} list"
  assumes ps_distinct: "distinct ps" and ps_nonzero: "0 \<notin> set ps"
begin

lemma evs_bij:
  "bij_betw (evs ps (s :: 'm::finite \<Rightarrow> 'f)) {cs. length cs = length ps} {vs. length vs = length ps}"
proof -
  let ?A = "{cs :: ('m \<Rightarrow> 'f) list. length cs = length ps}"
  have e: "evs ps s = (\<lambda>cs. map (shamir_eval s cs) ps)" by (rule ext) (simp add: evs_def)
  have fin: "finite ?A" using finite_lists_length_eq[of "UNIV :: ('m \<Rightarrow> 'f) set" "length ps"] by simp
  have inj: "inj_on (evs ps s) ?A" unfolding e by (rule shamir_eval_inj[OF ps_distinct ps_nonzero refl])
  have sub: "evs ps s ` ?A \<subseteq> ?A" by (auto simp add: evs_def)
  have "card (evs ps s ` ?A) = card ?A" using inj by (rule card_image)
  then have "evs ps s ` ?A = ?A" using sub fin by (simp add: card_subset_eq)
  then show ?thesis using inj by (simp add: bij_betw_def)
qed

lemma cat_evs: "length cs = length ps \<Longrightarrow> cat ps s (evs ps s cs) = (cs :: ('m::finite \<Rightarrow> 'f) list)"
  unfolding cat_def by (rule the_inv_into_f_f[OF bij_betw_imp_inj_on[OF evs_bij]]) simp

lemma evs_cat: "length vs = length ps \<Longrightarrow> evs ps s (cat ps s vs) = (vs :: ('m::finite \<Rightarrow> 'f) list)"
  unfolding cat_def by (rule f_the_inv_into_f_bij_betw[OF evs_bij]) simp

lemma length_cat: "length vs = length ps \<Longrightarrow> length (cat ps s (vs :: ('m::finite \<Rightarrow> 'f) list)) = length ps"
proof -
  assume l: "length vs = length ps"
  have "cat ps s vs \<in> {cs. length cs = length ps}"
    unfolding cat_def
    by (rule the_inv_into_into[OF bij_betw_imp_inj_on[OF evs_bij] _ subset_refl])
       (use l bij_betw_imp_surj_on[OF evs_bij[of s]] in simp)
  then show ?thesis by simp
qed

lemma cat_uniform:
  "map_spmf (cat ps (s :: 'm::finite \<Rightarrow> 'f)) (iid (length ps) (spmf_of_set UNIV)) = iid (length ps) (spmf_of_set UNIV)"
proof -
  have u: "map_spmf (evs ps s) (iid (length ps) (spmf_of_set UNIV)) = iid (length ps) (spmf_of_set UNIV)"
    using points_uniform[OF ps_distinct ps_nonzero refl, of s] by (simp add: evs_def[abs_def])
  have "map_spmf (cat ps s) (iid (length ps) (spmf_of_set UNIV))
      = map_spmf (cat ps s) (map_spmf (evs ps s) (iid (length ps) (spmf_of_set UNIV)))"
    by (simp only: u)
  also have "\<dots> = map_spmf (\<lambda>cs. cs) (iid (length ps) (spmf_of_set UNIV))"
    unfolding spmf.map_comp o_def
    by (rule map_spmf_cong[OF refl]) (simp add: cat_evs set_iid_length)
  finally show ?thesis by simp
qed

end

section \<open>Moving a sharing to given values on a set of parties\<close>

text \<open>
  \<open>xs\<close> are the evaluation points of the parties, \<open>js\<close> a list of d parties that contains the
  set C. \<open>dlt\<close> is the sharing of zero that takes the value \<open>w j - g j\<close> at every party j of C
  and 0 at the other parties of js. Adding it to a sharing whose shares on C are g gives the
  sharing of the same secret whose shares on C are w and whose shares on the rest of js are
  unchanged. Only the values of g on C are used.
\<close>

definition dlt :: "'f::field list \<Rightarrow> nat list \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "dlt xs js C w g = cat (map ((!) xs) js) (\<lambda>_. 0)
     (map (\<lambda>j. if j \<in> C then (\<lambda>m. w j m - g j m) else (\<lambda>_. 0)) js)"

definition trsh :: "'f::field list \<Rightarrow> nat list \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> 'f)
    \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "trsh xs js C w g k v = (\<lambda>m. v m + shamir_eval (\<lambda>_. 0) (dlt xs js C w g) (xs ! k) m)"

lemma trsh_local: "(\<And>j. j \<in> C \<Longrightarrow> g j = g' j) \<Longrightarrow> trsh xs js C w g = trsh xs js C w g'"
proof -
  assume a: "\<And>j. j \<in> C \<Longrightarrow> g j = g' j"
  have "dlt xs js C w g = dlt xs js C w g'"
    unfolding dlt_def by (rule arg_cong[where f="cat _ _"]) (rule map_cong[OF refl], simp add: a)
  then show ?thesis by (simp add: trsh_def fun_eq_iff)
qed

lemma trsh_through:
  fixes xs :: "'f::{field,finite} list" and s :: "'m::finite \<Rightarrow> 'f"
  assumes ev: "evpts (map ((!) xs) js)" and l: "length cs = length js"
  shows "trsh xs js C w (\<lambda>i. shamir_eval s cs (xs ! i)) k (shamir_eval s cs (xs ! k))
       = shamir_eval s (cat (map ((!) xs) js) s (map (\<lambda>j. if j \<in> C then w j else shamir_eval s cs (xs ! j)) js)) (xs ! k)"
proof -
  interpret evpts "map ((!) xs) js" by (rule ev)
  let ?ps = "map ((!) xs) js"
  let ?g = "\<lambda>i. shamir_eval s cs (xs ! i)"
  let ?tv = "map (\<lambda>j. if j \<in> C then (\<lambda>m. w j m - ?g j m) else (\<lambda>_. 0)) js"
  define \<delta> where "\<delta> = dlt xs js C w ?g"
  define cs' where "cs' = map2 (\<lambda>c c'. \<lambda>m. c m + c' m) cs \<delta>"
  have l\<delta>: "length \<delta> = length js" unfolding \<delta>_def dlt_def using length_cat[of ?tv "\<lambda>_. 0"] by simp
  have e\<delta>: "evs ?ps (\<lambda>_. 0) \<delta> = ?tv" unfolding \<delta>_def dlt_def by (rule evs_cat) simp
  have lc: "length cs' = length ?ps" by (simp add: cs'_def l l\<delta>)
  have sum: "shamir_eval s cs' x = (\<lambda>m. shamir_eval s cs x m + shamir_eval (\<lambda>_. 0) \<delta> x m)" for x
    using shamir_eval_add[of cs \<delta> s "\<lambda>_. 0" x] l l\<delta> by (simp add: cs'_def)
  have at: "shamir_eval (\<lambda>_. 0) \<delta> (xs ! (js ! i)) = ?tv ! i" if "i < length js" for i
  proof -
    have "evs ?ps (\<lambda>_. 0) \<delta> ! i = shamir_eval (\<lambda>_. 0) \<delta> (xs ! (js ! i))" using that by (simp add: evs_def)
    then show ?thesis by (simp only: e\<delta>)
  qed
  have "evs ?ps s cs' = map (\<lambda>j. if j \<in> C then w j else ?g j) js"
  proof (rule nth_equalityI)
    show "length (evs ?ps s cs') = length (map (\<lambda>j. if j \<in> C then w j else ?g j) js)" by (simp add: evs_def)
    fix i assume "i < length (evs ?ps s cs')"
    then have i: "i < length js" by (simp add: evs_def)
    show "evs ?ps s cs' ! i = map (\<lambda>j. if j \<in> C then w j else ?g j) js ! i"
      using i by (simp add: evs_def sum at fun_eq_iff)
  qed
  then have "cat ?ps s (map (\<lambda>j. if j \<in> C then w j else ?g j) js) = cs'"
    using cat_evs[OF lc, of s] by simp
  then show ?thesis by (simp add: trsh_def \<delta>_def[symmetric] sum)
qed

section \<open>A list of d parties that contains a given set\<close>

definition padl :: "nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat list" where
  "padl n d C = sorted_list_of_set C @ take (d - card C) (sorted_list_of_set ({..<n} - C))"

lemma padl:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and dn: "d < n"
  shows "distinct (padl n d C)" "set (padl n d C) \<subseteq> {..<n}" "length (padl n d C) = d" "C \<subseteq> set (padl n d C)"
proof -
  have fC: "finite C" using C(1) by (rule finite_subset) simp
  define av where "av = sorted_list_of_set ({..<n} - C)"
  have av: "distinct av" "set av = {..<n} - C" by (simp_all add: av_def)
  have "length av = card ({..<n} - C)" using distinct_card[OF av(1)] av(2) by simp
  also have "\<dots> = n - card C" using C(1) fC by (simp add: card_Diff_subset)
  finally have lav: "length av = n - card C" .
  have lC: "length (sorted_list_of_set C) = card C"
    using distinct_card[of "sorted_list_of_set C"] fC by simp
  show "distinct (padl n d C)" using av fC by (auto simp add: padl_def av_def[symmetric] dest: in_set_takeD)
  show "set (padl n d C) \<subseteq> {..<n}" using av fC C(1) by (auto simp add: padl_def av_def[symmetric] dest: in_set_takeD)
  show "length (padl n d C) = d" using lav lC C(2) dn by (simp add: padl_def av_def[symmetric])
  show "C \<subseteq> set (padl n d C)" using fC by (simp add: padl_def)
qed

lemma padl_points:
  fixes xs :: "'f::{field,finite} list"
  assumes xs: "distinct xs" "0 \<notin> set xs" "length xs = n"
    and C: "C \<subseteq> {..<n}" "card C \<le> d" and dn: "d < n"
  shows "evpts (map ((!) xs) (padl n d C))"
proof
  note e = padl[OF C dn]
  show "distinct (map ((!) xs) (padl n d C))"
    using e xs by (auto simp add: distinct_map inj_on_def nth_eq_iff_index_eq subset_iff)
  show "0 \<notin> set (map ((!) xs) (padl n d C))"
  proof
    assume "0 \<in> set (map ((!) xs) (padl n d C))"
    then obtain i where i: "i \<in> set (padl n d C)" "xs ! i = 0" by auto
    have "i < length xs" using i(1) e(2) xs by auto
    then have "xs ! i \<in> set xs" by (rule nth_mem)
    then show False using i(2) xs by simp
  qed
qed

text \<open>The position of a party in such a list.\<close>

definition posn :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "posn js j = the (map_of (zip js [0..<length js]) j)"

lemma posn_nth: "distinct js \<Longrightarrow> i < length js \<Longrightarrow> posn js (js ! i) = i"
  by (simp add: posn_def map_of_zip_nth)

section \<open>Uniform images\<close>

text \<open>A surjective homomorphism of finite groups sends the uniform distribution to the uniform
  distribution. The group operations are passed explicitly.\<close>

lemma uniform_translate:
  fixes f :: "'g::finite \<Rightarrow> 'g"
  assumes "inj f"
  shows "map_spmf f (spmf_of_set UNIV) = spmf_of_set UNIV"
proof -
  have "range f = UNIV" by (rule finite_UNIV_inj_surj) (simp_all add: assms)
  then show ?thesis using assms by (simp add: map_spmf_of_set_inj_on)
qed

lemma uniform_hom_image:
  fixes h :: "'g::finite \<Rightarrow> 'h::finite" and pg :: "'g \<Rightarrow> 'g \<Rightarrow> 'g" and ph :: "'h \<Rightarrow> 'h \<Rightarrow> 'h"
  assumes hom: "\<And>x t. h (pg x t) = ph (h x) (h t)"
    and injg: "\<And>t. inj (\<lambda>x. pg x t)" and injh: "\<And>z. inj (ph z)" and surj: "surj h"
  shows "map_spmf h (spmf_of_set UNIV) = spmf_of_set UNIV"
proof -
  let ?G = "spmf_of_set (UNIV :: 'g set)" and ?H = "spmf_of_set (UNIV :: 'h set)"
  have lg: "lossless_spmf ?G" and lh: "lossless_spmf ?H" by simp_all
  have "?H = ?G \<bind> (\<lambda>x. map_spmf (ph (h x)) ?H)"
    by (simp add: uniform_translate[OF injh] bind_spmf_const lg lossless_weight_spmfD)
  also have "\<dots> = ?H \<bind> (\<lambda>y. map_spmf (\<lambda>x. ph (h x) y) ?G)"
    unfolding map_spmf_conv_bind_spmf by (rule bind_commute_spmf)
  also have "\<dots> = ?H \<bind> (\<lambda>y. map_spmf h (map_spmf (\<lambda>x. pg x (inv_into UNIV h y)) ?G))"
    by (simp add: spmf.map_comp o_def hom surj_f_inv_f[OF surj])
  also have "\<dots> = map_spmf h ?G"
    by (simp add: uniform_translate[OF injg] bind_spmf_const lh lossless_weight_spmfD)
  finally show ?thesis by simp
qed

lemma uniform_linear_pair:
  fixes L1 L2 :: "('b::finite \<Rightarrow> 'f::{field,finite}) \<Rightarrow> ('m::finite \<Rightarrow> 'f)"
  assumes l1: "vlinear L1" and l2: "vlinear L2" and surj: "surj (\<lambda>v. (L1 v, L2 v))"
  shows "map_spmf (\<lambda>v. (L1 v, L2 v)) (spmf_of_set UNIV) = spmf_of_set UNIV"
proof (rule uniform_hom_image[where pg="\<lambda>x t. \<lambda>i. x i + t i"
      and ph="\<lambda>y z. (\<lambda>m. fst y m + fst z m, \<lambda>m. snd y m + snd z m)"])
  show "(L1 (\<lambda>i. x i + t i), L2 (\<lambda>i. x i + t i)) = (\<lambda>m. fst (L1 x, L2 x) m + fst (L1 t, L2 t) m,
      \<lambda>m. snd (L1 x, L2 x) m + snd (L1 t, L2 t) m)" for x t
    by (simp add: vlinear_add[OF l1] vlinear_add[OF l2])
  show "inj (\<lambda>x :: 'b \<Rightarrow> 'f. \<lambda>i. x i + t i)" for t by (rule injI) (simp add: fun_eq_iff)
  show "inj (\<lambda>z :: ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f). (\<lambda>m. fst y m + fst z m, \<lambda>m. snd y m + snd z m))" for y
    by (rule injI) (auto simp add: fun_eq_iff prod_eq_iff)
  show "surj (\<lambda>v. (L1 v, L2 v))" by (rule surj)
qed

section \<open>Independent repetition, position by position\<close>

lemma set_iid_set: "xs \<in> set_spmf (iid k q) \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<in> set_spmf q"
  by (induction k arbitrary: xs) auto

lemma iid_map_pos_step:
  "map_spmf (\<lambda>xs. map (\<lambda>i. F i (xs ! i)) [0..<Suc k]) (iid (Suc k) r)
   = do { a \<leftarrow> map_spmf (F 0) r; as \<leftarrow> map_spmf (\<lambda>xs. map (\<lambda>i. F (Suc i) (xs ! i)) [0..<k]) (iid k r);
          return_spmf (a # as) }"
  by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc map_upt_Suc del: upt_Suc)

lemma iid_map_pos:
  assumes "\<And>i. i < k \<Longrightarrow> map_spmf (f i) p = map_spmf (g i) q"
  shows "map_spmf (\<lambda>xs. map (\<lambda>i. f i (xs ! i)) [0..<k]) (iid k p)
       = map_spmf (\<lambda>ys. map (\<lambda>i. g i (ys ! i)) [0..<k]) (iid k q)"
  using assms
proof (induction k arbitrary: f g)
  case 0 show ?case by simp
next
  case (Suc k)
  have ih: "map_spmf (\<lambda>xs. map (\<lambda>i. f (Suc i) (xs ! i)) [0..<k]) (iid k p)
      = map_spmf (\<lambda>ys. map (\<lambda>i. g (Suc i) (ys ! i)) [0..<k]) (iid k q)"
    by (rule Suc.IH) (simp add: Suc.prems)
  show ?case unfolding iid_map_pos_step ih Suc.prems[of 0, OF zero_less_Suc] ..
qed

section \<open>Sharings with several slot points\<close>

text \<open>
  A packed sharing is a polynomial of degree less than k given by all its k coefficients;
  \<open>pev cs x\<close> is its value at x, coordinate by coordinate. Some of the points at which it is
  read are slot points (they carry the shared values), the others are the points of parties.
  \<open>shamir_eval s cs\<close> is the case with one slot, at 0.

  The facts below are about any k distinct points, so they cover every shape of the packed
  session: a fresh sharing (l slots and tau parties, degree tau + l - 1), a stored block
  (l_s slots and f parties, degree f + l_s - 1), a row as a king reads it (all k points are
  parties of its basis).
\<close>

definition pev :: "('m \<Rightarrow> 'f::field) list \<Rightarrow> 'f \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "pev cs x = (\<lambda>m. poly (Poly (map (\<lambda>c. c m) cs)) x)"

lemma pev_shamir: "pev (s # cs) x = shamir_eval s cs x"
  by (simp add: pev_def shamir_eval_def)

text \<open>A polynomial of degree less than k is fixed by its values at k distinct points.\<close>

lemma pev_inj:
  fixes qs :: "'f::field list"
  assumes qs: "distinct qs" "length qs = k"
  shows "inj_on (\<lambda>cs. map (pev cs) qs) {cs :: ('m \<Rightarrow> 'f) list. length cs = k}"
proof (rule inj_onI)
  fix cs cs' :: "('m \<Rightarrow> 'f) list"
  assume cs: "cs \<in> {cs. length cs = k}" and cs': "cs' \<in> {cs. length cs = k}"
    and eq: "map (pev cs) qs = map (pev cs') qs"
  have coord: "cs ! l = cs' ! l" if "l < k" for l
  proof
    fix m
    define q where "q = Poly (map (\<lambda>c. c m) cs) - Poly (map (\<lambda>c. c m) cs')"
    have roots: "set qs \<subseteq> {x. poly q x = 0}"
    proof
      fix x assume "x \<in> set qs"
      then obtain i where "i < length qs" "qs ! i = x" by (auto simp add: in_set_conv_nth)
      then have "pev cs x = pev cs' x" using eq by (metis nth_map)
      then have "pev cs x m = pev cs' x m" by simp
      then show "x \<in> {x. poly q x = 0}" by (simp add: q_def pev_def)
    qed
    have "q = 0"
    proof (rule ccontr)
      assume "q \<noteq> 0"
      then have "card {x. poly q x = 0} \<le> degree q" by (rule poly_roots_degree)
      moreover have "degree q \<le> k - 1"
      proof -
        have "degree (Poly (map (\<lambda>c. c m) cs)) \<le> k - 1" "degree (Poly (map (\<lambda>c. c m) cs')) \<le> k - 1"
          using degree_Poly_less[of "map (\<lambda>c. c m) cs"] degree_Poly_less[of "map (\<lambda>c. c m) cs'"] cs cs' by auto
        then show ?thesis unfolding q_def using degree_diff_le by blast
      qed
      moreover have "card (set qs) = k" using qs by (simp add: distinct_card)
      moreover have "card (set qs) \<le> card {x. poly q x = 0}"
        using roots poly_roots_finite[OF \<open>q \<noteq> 0\<close>] by (rule card_mono[rotated])
      moreover have "0 < k" using that by simp
      ultimately show False by simp
    qed
    then have "Poly (map (\<lambda>c. c m) cs) = Poly (map (\<lambda>c. c m) cs')" by (simp add: q_def)
    then have "coeff (Poly (map (\<lambda>c. c m) cs)) l = coeff (Poly (map (\<lambda>c. c m) cs')) l" by simp
    then show "(cs ! l) m = (cs' ! l) m" using that cs cs' by (simp add: nth_default_def)
  qed
  show "cs = cs'" using cs cs' coord by (auto intro: nth_equalityI)
qed

text \<open>So uniform coefficients are uniform values at any k distinct points.\<close>

lemma pev_uniform:
  fixes qs :: "'f::{field,finite} list"
  assumes qs: "distinct qs" "length qs = k"
  shows "map_spmf (\<lambda>cs. map (pev cs) qs) (iid k (spmf_of_set UNIV))
       = iid k (spmf_of_set (UNIV :: ('m::finite \<Rightarrow> 'f) set))"
proof -
  let ?f = "\<lambda>cs :: ('m \<Rightarrow> 'f) list. map (pev cs) qs"
  let ?A = "{cs :: ('m \<Rightarrow> 'f) list. length cs = k}"
  have fin: "finite ?A" using finite_lists_length_eq[of "UNIV :: ('m \<Rightarrow> 'f) set" k] by simp
  have inj: "inj_on ?f ?A" using pev_inj[OF qs] .
  have sub: "?f ` ?A \<subseteq> ?A" using qs by auto
  have "card (?f ` ?A) = card ?A" using inj by (rule card_image)
  then have img: "?f ` ?A = ?A" using sub fin by (simp add: card_subset_eq)
  show ?thesis unfolding iid_uniform_lists using inj by (simp add: img)
qed

lemma iid_append: "iid (a + b) q = iid a q \<bind> (\<lambda>xs. iid b q \<bind> (\<lambda>ys. return_spmf (xs @ ys)))"
  by (induction a) (simp_all add: bind_spmf_assoc)

text \<open>
  Slots and shares. Let \<open>bs\<close> be the slot points and \<open>as\<close> the points of some parties, all
  distinct, and let the sharing have \<open>length bs + length as\<close> uniform coefficients. Then the
  slot values and the shares of those parties are independent and each uniform: these parties
  learn nothing about the slots. And the sharing is fixed by its slot values together with
  those shares (\<open>packed_fixed\<close>).

  For a stored block of the packed session: \<open>bs\<close> the l_s slot points, \<open>as\<close> the points of
  any f parties, degree f + l_s - 1.
\<close>

lemma packed_slots_shares_uniform:
  fixes bs as :: "'f::{field,finite} list"
  assumes d: "distinct (bs @ as)"
  shows "map_spmf (\<lambda>cs. (map (pev cs) bs, map (pev cs) as)) (iid (length bs + length as) (spmf_of_set UNIV))
       = pair_spmf (iid (length bs) (spmf_of_set UNIV))
           (iid (length as) (spmf_of_set (UNIV :: ('m::finite \<Rightarrow> 'f) set)))"
proof -
  let ?U = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  let ?k = "length bs + length as"
  have u: "map_spmf (\<lambda>cs. map (pev cs) (bs @ as)) (iid ?k ?U) = iid ?k ?U"
    by (rule pev_uniform[OF d]) simp
  have "map_spmf (\<lambda>cs. (map (pev cs) bs, map (pev cs) as)) (iid ?k ?U)
      = map_spmf (\<lambda>vs. (take (length bs) vs, drop (length bs) vs))
          (map_spmf (\<lambda>cs. map (pev cs) (bs @ as)) (iid ?k ?U))"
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

lemma packed_fixed:
  fixes bs as :: "'f::field list" and cs cs' :: "('m \<Rightarrow> 'f) list"
  assumes "distinct (bs @ as)"
    and "length cs = length bs + length as" "length cs' = length bs + length as"
    and "map (pev cs) bs = map (pev cs') bs" "map (pev cs) as = map (pev cs') as"
  shows "cs = cs'"
  by (rule inj_onD[OF pev_inj[OF assms(1) refl]]) (use assms in simp_all)

text \<open>
  Re-randomisation. The packed session adds \<open>Z * r\<close> to every row of the public vector
  before anything of it is opened: Z is the polynomial that vanishes at the slot points and r
  is a fresh uniform polynomial. At the slot points nothing changes. At the points \<open>as\<close> of
  any \<open>length as\<close> parties, where Z is not zero, the values of the masked row are uniform and
  independent of the row \<open>t0\<close>, if r has that many coefficients. With \<open>packed_fixed\<close>: the
  opened polynomial is the uniform one among those of its degree with the given slot values.
  (With z = 1 this is the row a king reads: the values of a row masked by a uniform
  polynomial of the same length at the points of the king's basis.)
\<close>

lemma rerand_uniform:
  fixes as :: "'f::{field,finite} list" and z :: "'f \<Rightarrow> 'f" and t0 :: "'f \<Rightarrow> ('m::finite \<Rightarrow> 'f)"
  assumes d: "distinct as" and z: "\<And>a. a \<in> set as \<Longrightarrow> z a \<noteq> 0"
  shows "map_spmf (\<lambda>rs. map (\<lambda>a. \<lambda>m. t0 a m + z a * pev rs a m) as) (iid (length as) (spmf_of_set UNIV))
       = iid (length as) (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set))"
proof -
  let ?U = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  let ?k = "length as"
  have tr: "map_spmf (\<lambda>v. \<lambda>m. t0 (as ! i) m + z (as ! i) * v m) ?U = map_spmf (\<lambda>v. v) ?U" if "i < ?k" for i
  proof -
    have nz: "z (as ! i) \<noteq> 0" using z that by simp
    have "inj (\<lambda>v :: 'm \<Rightarrow> 'f. \<lambda>m. t0 (as ! i) m + z (as ! i) * v m)"
      by (rule injI) (use nz in \<open>simp add: fun_eq_iff\<close>)
    then have "map_spmf (\<lambda>v. \<lambda>m. t0 (as ! i) m + z (as ! i) * v m) ?U = ?U" by (rule uniform_translate)
    then show ?thesis by simp
  qed
  have u: "map_spmf (\<lambda>rs. map (pev rs) as) (iid ?k ?U) = iid ?k ?U"
    by (rule pev_uniform[OF d refl])
  have "map_spmf (\<lambda>rs. map (\<lambda>a. \<lambda>m. t0 a m + z a * pev rs a m) as) (iid ?k ?U)
      = map_spmf (\<lambda>vs. map (\<lambda>i. \<lambda>m. t0 (as ! i) m + z (as ! i) * (vs ! i) m) [0..<?k])
          (map_spmf (\<lambda>rs. map (pev rs) as) (iid ?k ?U))"
    unfolding spmf.map_comp o_def by (rule map_spmf_cong[OF refl]) (rule nth_equalityI, simp_all)
  also have "\<dots> = map_spmf (\<lambda>vs. map (\<lambda>i. \<lambda>m. t0 (as ! i) m + z (as ! i) * (vs ! i) m) [0..<?k]) (iid ?k ?U)"
    by (simp only: u)
  also have "\<dots> = map_spmf (\<lambda>vs. map (\<lambda>i. vs ! i) [0..<?k]) (iid ?k ?U)"
    by (rule iid_map_pos[where f="\<lambda>i v. \<lambda>m. t0 (as ! i) m + z (as ! i) * v m" and g="\<lambda>i v. v"]) (rule tr)
  also have "\<dots> = map_spmf (\<lambda>vs. vs) (iid ?k ?U)"
  proof (rule map_spmf_cong[OF refl])
    fix vs assume "vs \<in> set_spmf (iid ?k ?U)"
    then have "length vs = ?k" by (rule set_iid_length)
    then show "map (\<lambda>i. vs ! i) [0..<?k] = vs" using map_nth[of vs] by simp
  qed
  finally show ?thesis by simp
qed

end
