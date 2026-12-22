theory Packed_Refill
  imports MPC_Adaptive.Core_Protocol Degree_Check
begin

text \<open>
  The squaring step of the packed key generation (\<open>packed.rs\<close>: rounds \<open>Square\<close>, \<open>Announce\<close>,
  \<open>Roots\<close>, the function \<open>Packed::announced\<close>, and the closure \<open>bit\<close> of round \<open>TSend\<close>), for
  one chunk.

  A chunk has one main row per bit position and \<open>SPARES\<close> spare rows; a row is a packed sharing
  with one slot per key of the chunk. The collector of a row learns the squares \<open>y\<close> of its slot
  values. A slot of a main row whose square is 0 is dead. Column u (the slot of key u): its
  dead positions, in the order of the rows, take its live spare rows, in their order. A member
  computes its share of the bit row as \<open>(U x + live + patch) / 2\<close> from its shares x of the main
  row and of the spare rows.

  \<^item> \<open>refill_S2\<close>: for every packed sharing of the rows whose announcement is sufficient, that
    member function is a polynomial with \<open>l - 1\<close> more coefficients, and its value at slot u is
    the bit of the row's own slot value where that is nonzero and of the assigned spare's slot
    value otherwise.
  \<^item> \<open>refill_bits_fair\<close>, \<open>refill_fair_cond\<close>, \<open>refill_S1_lists\<close>: with all slot values independent and uniform over the
    whole field, on the event that the announcement is sufficient, the bits so read are
    independent fair coins, independent of all squares (of main and spare rows).
  \<^item> \<open>public_data_complete\<close>, \<open>public_data_degree_caught\<close>, \<open>public_data_product_caught\<close>: the
    two check values over the public polynomials U and C (values 0 and 1 of a member's check
    post, \<open>check_values\<close>: \<open>RootDegree\<close>, \<open>RootProduct\<close>).

  What is public in the code: the dead marks and the squares of the spare rows are posted
  (\<open>encode_announce\<close>); U and C go to every member as one evaluation each, so any l members
  together know every square of a main row. The model gives the adversary all squares.
\<close>

section \<open>The Lagrange basis on the slot points\<close>

definition lagb :: "('u::finite \<Rightarrow> 'f::field) \<Rightarrow> 'u \<Rightarrow> 'f poly" where
  "lagb \<beta> u = (\<Prod>w\<in>UNIV - {u}. smult (inverse (\<beta> u - \<beta> w)) [:- \<beta> w, 1:])"

lemma poly_lagb_at: "poly (lagb \<beta> u) x = (\<Prod>w\<in>UNIV - {u}. inverse (\<beta> u - \<beta> w) * (x - \<beta> w))"
  unfolding lagb_def poly_prod by (rule prod.cong[OF refl]) (simp add: algebra_simps)

lemma poly_lagb:
  assumes "inj \<beta>"
  shows "poly (lagb \<beta> u) (\<beta> w) = (if w = u then 1 else 0)"
proof (cases "w = u")
  case True
  have "(\<Prod>v\<in>UNIV - {u}. inverse (\<beta> u - \<beta> v) * (\<beta> u - \<beta> v)) = (\<Prod>v\<in>UNIV - {u}. 1)"
    by (rule prod.cong[OF refl]) (use assms in \<open>auto simp add: inj_eq\<close>)
  then show ?thesis using True by (simp add: poly_lagb_at)
next
  case False
  have "(\<Prod>v\<in>UNIV - {u}. inverse (\<beta> u - \<beta> v) * (\<beta> w - \<beta> v)) = 0"
    by (rule prod_zero) (use False in \<open>auto intro!: bexI[of _ w]\<close>)
  then show ?thesis using False by (simp add: poly_lagb_at)
qed

lemma degree_lagb: "degree (lagb \<beta> (u :: 'u::finite)) \<le> CARD('u) - 1"
proof -
  have "degree (lagb \<beta> u) \<le> (\<Sum>w\<in>UNIV - {u}. degree (smult (inverse (\<beta> u - \<beta> w)) [:- \<beta> w, 1:]))"
    unfolding lagb_def using degree_prod_sum_le[of "UNIV - {u}" "\<lambda>w. smult (inverse (\<beta> u - \<beta> w)) [:- \<beta> w, 1:]"]
    by (simp add: o_def)
  also have "\<dots> \<le> (\<Sum>w\<in>UNIV - {u}. 1)"
    by (rule sum_mono) (rule order_trans[OF degree_smult_le], simp)
  also have "\<dots> = CARD('u) - 1" by (simp add: card_Diff_subset)
  finally show ?thesis .
qed

lemma sum_lag_delta:
  fixes T :: "'u \<Rightarrow> 'a::comm_ring_1"
  assumes "finite S"
  shows "(\<Sum>u\<in>S. (if w = u then 1 else 0) * T u) = (if w \<in> S then T w else 0)"
proof -
  have "(\<Sum>u\<in>S. (if w = u then 1 else 0) * T u) = (\<Sum>u\<in>S. if w = u then T u else 0)"
    by (rule sum.cong) auto
  then show ?thesis using assms by (simp add: sum.delta')
qed

text \<open>The interpolant of a table of slot values.\<close>

definition slint :: "('u::finite \<Rightarrow> 'f::field) \<Rightarrow> ('u \<Rightarrow> 'f) \<Rightarrow> 'f poly" where
  "slint \<beta> v = (\<Sum>u\<in>UNIV. smult (v u) (lagb \<beta> u))"

lemma poly_lint: "inj \<beta> \<Longrightarrow> poly (slint \<beta> v) (\<beta> w) = v w"
proof -
  assume i: "inj \<beta>"
  have "poly (slint \<beta> v) (\<beta> w) = (\<Sum>u\<in>UNIV. (if w = u then 1 else 0) * v u)"
    by (simp add: slint_def poly_sum poly_lagb[OF i] mult.commute)
  then show ?thesis by (simp add: sum_lag_delta)
qed

lemma degree_lint: "degree (slint \<beta> (v :: 'u::finite \<Rightarrow> 'f::field)) \<le> CARD('u) - 1"
  unfolding slint_def
proof (rule degree_sum_le)
  show "finite (UNIV :: 'u set)" by simp
  fix u :: 'u
  show "degree (smult (v u) (lagb \<beta> u)) \<le> CARD('u) - 1"
    by (rule order_trans[OF degree_smult_le degree_lagb])
qed

section \<open>Coefficient lists and polynomials\<close>

definition ppoly :: "('m \<Rightarrow> 'f::field) list \<Rightarrow> 'm \<Rightarrow> 'f poly" where
  "ppoly cs m = Poly (map (\<lambda>c. c m) cs)"

lemma pev_ppoly: "pev cs x m = poly (ppoly cs m) x"
  by (simp add: pev_def ppoly_def)

lemma degree_ppoly: "degree (ppoly cs m) \<le> length cs - 1"
proof -
  have "length (coeffs (Poly (map (\<lambda>c. c m) cs))) \<le> length cs"
    using length_strip_while_le[of "(=) 0" "map (\<lambda>c. c m) cs"] by simp
  then show ?thesis by (simp add: ppoly_def degree_eq_length_coeffs)
qed

lemma Poly_coeff_upt_deg: "degree p < k \<Longrightarrow> Poly (map (coeff p) [0..<k]) = (p :: 'f::zero poly)"
  by (rule poly_eqI) (simp add: nth_default_def coeff_eq_0)

lemma pev_of_polys:
  fixes P :: "'m \<Rightarrow> 'f::field poly"
  assumes "\<And>m. degree (P m) < k"
  shows "\<exists>cs. length cs = k \<and> (\<forall>x. pev cs x = (\<lambda>m. poly (P m) x))"
proof (intro exI conjI allI)
  let ?cs = "map (\<lambda>i. \<lambda>m. coeff (P m) i) [0..<k]"
  show "length ?cs = k" by simp
  fix x
  show "pev ?cs x = (\<lambda>m. poly (P m) x)"
    by (rule ext) (simp add: pev_def o_def Poly_coeff_upt_deg[OF assms])
qed

section \<open>Signs and coins\<close>

definition sg :: "bool \<Rightarrow> gf3329" where "sg c = (if c then 1 else - 1)"

lemma gf_one_nz: "(1 :: gf3329) \<noteq> 0" by simp

lemma sg_nz: "sg c \<noteq> 0" by (simp add: sg_def)

lemma sg_sq: "sg c * x * (sg c * x) = x * x" by (simp add: sg_def)

lemma gf_bit_sg: "x \<noteq> 0 \<Longrightarrow> gf_bit (sg c * x) \<longleftrightarrow> (c = gf_bit x)"
  by (cases c) (simp_all add: sg_def gf_bit_neg)

lemma gf_squares_nz: "y \<in> gf_squares \<Longrightarrow> y \<noteq> 0"
  by (auto simp add: gf_squares_def gf_units_def)

lemma gf_squares_sq: "a \<noteq> 0 \<Longrightarrow> a * a \<in> gf_squares"
  by (auto simp add: gf_squares_def gf_units_def)

text \<open>A uniform table of field elements is a uniform table multiplied by independent signs.\<close>

lemma sign_mix:
  fixes f :: "('k::finite \<Rightarrow> gf3329) \<Rightarrow> 'a spmf"
  shows "spmf_of_set (UNIV :: ('k \<Rightarrow> bool) set) \<bind> (\<lambda>c. spmf_of_set (UNIV :: ('k \<Rightarrow> gf3329) set) \<bind> (\<lambda>x. f (\<lambda>k. sg (c k) * x k)))
       = spmf_of_set UNIV \<bind> f"
proof -
  have t: "map_spmf (\<lambda>x. \<lambda>k. sg (c k) * x k) (spmf_of_set (UNIV :: ('k \<Rightarrow> gf3329) set)) = spmf_of_set UNIV"
    for c :: "'k \<Rightarrow> bool"
    by (rule uniform_translate) (rule injI, simp add: fun_eq_iff sg_nz)
  have "spmf_of_set (UNIV :: ('k \<Rightarrow> gf3329) set) \<bind> (\<lambda>x. f (\<lambda>k. sg (c k) * x k)) = spmf_of_set UNIV \<bind> f"
    for c :: "'k \<Rightarrow> bool"
  proof -
    have "spmf_of_set (UNIV :: ('k \<Rightarrow> gf3329) set) \<bind> (\<lambda>x. f (\<lambda>k. sg (c k) * x k))
        = map_spmf (\<lambda>x. \<lambda>k. sg (c k) * x k) (spmf_of_set UNIV) \<bind> f"
      by (simp add: bind_map_spmf o_def)
    then show ?thesis by (simp only: t)
  qed
  then show ?thesis by (simp add: bind_spmf_const)
qed

text \<open>Reading a uniform table of coins along an injection, and complementing some of the
  positions, gives a uniform table.\<close>

lemma restrict_flip_uniform:
  fixes \<sigma> :: "'j::finite \<Rightarrow> 'k::finite" and p :: "'j \<Rightarrow> bool"
  assumes "inj \<sigma>"
  shows "map_spmf (\<lambda>c. \<lambda>j. c (\<sigma> j) = p j) (spmf_of_set (UNIV :: ('k \<Rightarrow> bool) set))
       = spmf_of_set (UNIV :: ('j \<Rightarrow> bool) set)"
proof -
  have h: "map_spmf (\<lambda>c. \<lambda>j. c (\<sigma> j)) (spmf_of_set (UNIV :: ('k \<Rightarrow> bool) set))
      = spmf_of_set (UNIV :: ('j \<Rightarrow> bool) set)"
  proof (rule uniform_hom_image[where pg="\<lambda>x t. \<lambda>k. x k \<noteq> t k" and ph="\<lambda>y z. \<lambda>j. y j \<noteq> z j"])
    show "(\<lambda>j. x (\<sigma> j) \<noteq> t (\<sigma> j)) = (\<lambda>j. x (\<sigma> j) \<noteq> t (\<sigma> j))" for x t :: "'k \<Rightarrow> bool" by (rule refl)
    show "inj (\<lambda>x :: 'k \<Rightarrow> bool. \<lambda>k. x k \<noteq> t k)" for t
    proof (rule injI, rule ext)
      fix x y :: "'k \<Rightarrow> bool" and k
      assume "(\<lambda>k. x k \<noteq> t k) = (\<lambda>k. y k \<noteq> t k)"
      then have "(x k \<noteq> t k) = (y k \<noteq> t k)" by (rule fun_cong)
      then show "x k = y k" by auto
    qed
    show "inj (\<lambda>z :: 'j \<Rightarrow> bool. \<lambda>j. y j \<noteq> z j)" for y
    proof (rule injI, rule ext)
      fix x z :: "'j \<Rightarrow> bool" and j
      assume "(\<lambda>j. y j \<noteq> x j) = (\<lambda>j. y j \<noteq> z j)"
      then have "(y j \<noteq> x j) = (y j \<noteq> z j)" by (rule fun_cong)
      then show "x j = z j" by auto
    qed
    show "surj (\<lambda>c :: 'k \<Rightarrow> bool. \<lambda>j. c (\<sigma> j))"
      by (rule surjI[where f="\<lambda>g k. g (inv_into UNIV \<sigma> k)"]) (simp add: assms inv_into_f_f)
  qed
  have fl: "map_spmf (\<lambda>g. \<lambda>j. g j = p j) (spmf_of_set (UNIV :: ('j \<Rightarrow> bool) set)) = spmf_of_set UNIV"
  proof (rule uniform_translate, rule injI, rule ext)
    fix x z :: "'j \<Rightarrow> bool" and j
    assume "(\<lambda>j. x j = p j) = (\<lambda>j. z j = p j)"
    then have "(x j = p j) = (z j = p j)" by (rule fun_cong)
    then show "x j = z j" by auto
  qed
  have "map_spmf (\<lambda>c. \<lambda>j. c (\<sigma> j) = p j) (spmf_of_set (UNIV :: ('k \<Rightarrow> bool) set))
      = map_spmf (\<lambda>g. \<lambda>j. g j = p j) (map_spmf (\<lambda>c. \<lambda>j. c (\<sigma> j)) (spmf_of_set UNIV))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = spmf_of_set UNIV" by (simp only: h fl)
  finally show ?thesis .
qed

text \<open>The place of an element in a list without repetitions.\<close>

definition lpos :: "'a list \<Rightarrow> 'a \<Rightarrow> nat" where
  "lpos xs x = (THE i. i < length xs \<and> xs ! i = x)"

lemma lpos_nth: "distinct xs \<Longrightarrow> i < length xs \<Longrightarrow> lpos xs (xs ! i) = i"
  unfolding lpos_def by (rule the_equality) (auto simp add: nth_eq_iff_index_eq)

text \<open>Functions on an enumerated finite type are the lists of their values.\<close>

lemma fun_list_uniform:
  fixes el :: "'e::finite list"
  assumes el: "distinct el" "set el = UNIV"
  shows "map_spmf (\<lambda>h :: 'e \<Rightarrow> 'c::finite. map h el) (spmf_of_set UNIV) = iid (length el) (spmf_of_set UNIV)"
proof -
  have inj: "inj (\<lambda>h :: 'e \<Rightarrow> 'c. map h el)"
  proof (rule injI, rule ext)
    fix h h' :: "'e \<Rightarrow> 'c" and e
    assume a: "map h el = map h' el"
    have "e \<in> set el" using el(2) by simp
    then show "h e = h' e" using a by simp
  qed
  have img: "range (\<lambda>h :: 'e \<Rightarrow> 'c. map h el) = {zs. length zs = length el}" (is "?A = ?B")
  proof (rule equalityI)
    show "?A \<subseteq> ?B" by auto
    show "?B \<subseteq> ?A"
    proof (rule subsetI)
      fix zs :: "'c list"
      assume "zs \<in> ?B"
      then have l: "length zs = length el" by simp
      have "map (\<lambda>e. zs ! lpos el e) el = zs"
        by (rule nth_equalityI) (simp_all add: l lpos_nth[OF el(1)])
      then show "zs \<in> ?A" by (intro image_eqI[where x = "\<lambda>e. zs ! lpos el e"]) simp_all
    qed
  qed
  show ?thesis unfolding iid_uniform_lists using inj by (simp add: map_spmf_of_set_inj_on img)
qed

section \<open>The refill rule\<close>

text \<open>
  \<open>'b\<close> are the bit positions (main rows) in the order \<open>bl\<close>, \<open>'s\<close> the spare rows in the order
  \<open>sl\<close>, \<open>'u\<close> the slots, \<open>\<beta>\<close> the slot points. A cell is a row and a slot. \<open>Y\<close> is the table of
  squares as announced.

  \<^item> \<open>live_sq y\<close>: \<open>canonical_root_inv y\<close> is \<open>Some\<close> (a nonzero square);
  \<^item> \<open>dl Y u\<close>: the dead positions of column u, in order (\<open>Announced::dead\<close>, read by column);
  \<^item> \<open>lsp Y u\<close>: the live spares of column u, in order;
  \<^item> \<open>asg Y u b\<close>: the row whose slot u gives bit position b: the main row, or for a dead slot
    the spare at the same place in \<open>lsp\<close> as b has in \<open>dl\<close> (\<open>Announced::patches\<close>; the cursor
    \<open>next\<close> of \<open>Packed::announced\<close> moves one live spare per dead position);
  \<^item> \<open>sufficient Y\<close>: no column has more dead positions than live spares (\<open>insufficient\<close> is
    its negation; \<open>run_session\<close> then ends the session with too few rows).
\<close>

locale refill =
  fixes \<beta> :: "'u::finite \<Rightarrow> gf3329"
    and bl :: "'b::finite list"
    and sl :: "'s::finite list"
  assumes inj_\<beta>: "inj \<beta>"
    and bl: "distinct bl" "set bl = UNIV"
    and sl: "distinct sl"
begin

definition live_sq :: "gf3329 \<Rightarrow> bool" where "live_sq y \<longleftrightarrow> y \<in> gf_squares"

definition dl :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> 'u \<Rightarrow> 'b list" where
  "dl Y u = filter (\<lambda>b. Y (Inl b, u) = 0) bl"

definition lsp :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> 'u \<Rightarrow> 's list" where
  "lsp Y u = filter (\<lambda>s. live_sq (Y (Inr s, u))) sl"

definition sufficient :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> bool" where
  "sufficient Y \<longleftrightarrow> (\<forall>u. length (dl Y u) \<le> length (lsp Y u))"

definition spr :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> 'u \<Rightarrow> 'b \<Rightarrow> 's" where
  "spr Y u b = lsp Y u ! lpos (dl Y u) b"

definition asg :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> 'u \<Rightarrow> 'b \<Rightarrow> 'b + 's" where
  "asg Y u b = (if Y (Inl b, u) = 0 then Inr (spr Y u b) else Inl b)"

definition sqf :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> ('b + 's) \<times> 'u \<Rightarrow> gf3329" where
  "sqf x = (\<lambda>c. x c * x c)"

definition eff :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> 'u \<Rightarrow> 'b \<Rightarrow> gf3329" where
  "eff x u b = x (asg (sqf x) u b, u)"

definition bitf :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> 'u \<Rightarrow> 'b \<Rightarrow> bool" where
  "bitf x u b = gf_bit (eff x u b)"

lemma dead_pos:
  assumes "Y (Inl b, u) = 0"
  shows "lpos (dl Y u) b < length (dl Y u)" "dl Y u ! lpos (dl Y u) b = b"
proof -
  have "b \<in> set (dl Y u)" using assms bl by (simp add: dl_def)
  then obtain i where i: "i < length (dl Y u)" "dl Y u ! i = b" by (auto simp add: in_set_conv_nth)
  have d: "distinct (dl Y u)" using bl(1) by (simp add: dl_def)
  have "lpos (dl Y u) (dl Y u ! i) = i" by (rule lpos_nth[OF d i(1)])
  then show "lpos (dl Y u) b < length (dl Y u)" "dl Y u ! lpos (dl Y u) b = b" using i by simp_all
qed

lemma spare_pos:
  assumes "sufficient Y" "Y (Inl b, u) = 0"
  shows "lpos (dl Y u) b < length (lsp Y u)"
  using dead_pos(1)[where Y=Y and b=b and u=u, OF assms(2)] assms(1) by (auto simp add: sufficient_def intro: less_le_trans)

lemma spr_live:
  assumes "sufficient Y" "Y (Inl b, u) = 0"
  shows "live_sq (Y (Inr (spr Y u b), u))"
proof -
  have "lsp Y u ! lpos (dl Y u) b \<in> set (lsp Y u)" using spare_pos[where Y=Y and b=b and u=u, OF assms] by (rule nth_mem)
  then show ?thesis by (simp add: lsp_def spr_def)
qed

lemma asg_nz:
  assumes "sufficient Y"
  shows "Y (asg Y u b, u) \<noteq> 0"
proof (cases "Y (Inl b, u) = 0")
  case True
  then show ?thesis using spr_live[where Y=Y and b=b and u=u, OF assms True] by (simp add: asg_def live_sq_def gf_squares_nz)
next
  case False
  then show ?thesis by (simp add: asg_def)
qed

lemma asg_inj:
  assumes suf: "sufficient Y"
  shows "inj (\<lambda>j :: 'u \<times> 'b. (asg Y (fst j) (snd j), fst j))"
proof (rule injI)
  fix p q :: "'u \<times> 'b"
  assume e: "(asg Y (fst p) (snd p), fst p) = (asg Y (fst q) (snd q), fst q)"
  obtain u b where p: "p = (u, b)" by (cases p)
  obtain u' b' where q: "q = (u', b')" by (cases q)
  have uu: "u' = u" and a: "asg Y u b = asg Y u b'" using e p q by auto
  have "b = b'"
  proof (cases "Y (Inl b, u) = 0")
    case db: True
    show ?thesis
    proof (cases "Y (Inl b', u) = 0")
      case db': True
      let ?i = "lpos (dl Y u) b" and ?i' = "lpos (dl Y u) b'"
      have d: "distinct (lsp Y u)" using sl by (simp add: lsp_def)
      have "lsp Y u ! ?i = lsp Y u ! ?i'" using a db db' by (simp add: asg_def spr_def)
      then have "?i = ?i'"
        using d spare_pos[where Y=Y and b=b and u=u, OF suf db] spare_pos[where Y=Y and b=b' and u=u, OF suf db'] by (simp add: nth_eq_iff_index_eq)
      then have "dl Y u ! ?i = dl Y u ! ?i'" by (rule arg_cong)
      then show ?thesis
        by (simp only: dead_pos(2)[where Y=Y and b=b and u=u, OF db] dead_pos(2)[where Y=Y and b=b' and u=u, OF db'])
    next
      case False
      then show ?thesis using a db by (simp add: asg_def)
    qed
  next
    case lb: False
    show ?thesis
    proof (cases "Y (Inl b', u) = 0")
      case True
      then show ?thesis using a lb by (simp add: asg_def)
    next
      case False
      then show ?thesis using a lb by (simp add: asg_def)
    qed
  qed
  then show "p = q" using p q uu by simp
qed

subsection \<open>S1: the bits of the refilled rows are fair coins, independent of all squares\<close>

lemma if_bind_None:
  "(if P then return_spmf a else return_pmf None) \<bind> K = (if P then K a else return_pmf None)"
  by simp

theorem refill_bits_fair:
  "spmf_of_set (UNIV :: (('b + 's) \<times> 'u \<Rightarrow> gf3329) set) \<bind> (\<lambda>x.
       if sufficient (sqf x) then return_spmf (sqf x, \<lambda>j :: 'u \<times> 'b. bitf x (fst j) (snd j)) else return_pmf None)
   = bind_spmf (spmf_of_set UNIV \<bind> (\<lambda>x. if sufficient (sqf x) then return_spmf (sqf x) else return_pmf None))
       (\<lambda>Y. bind_spmf (spmf_of_set (UNIV :: ('u \<times> 'b \<Rightarrow> bool) set)) (\<lambda>g. return_spmf (Y, g)))"
proof -
  let ?U = "spmf_of_set (UNIV :: (('b + 's) \<times> 'u \<Rightarrow> gf3329) set)"
  let ?Uc = "spmf_of_set (UNIV :: (('b + 's) \<times> 'u \<Rightarrow> bool) set)"
  let ?Ug = "spmf_of_set (UNIV :: ('u \<times> 'b \<Rightarrow> bool) set)"
  let ?F = "\<lambda>x. if sufficient (sqf x) then return_spmf (sqf x, \<lambda>j :: 'u \<times> 'b. bitf x (fst j) (snd j)) else return_pmf None"
  have "?U \<bind> ?F = ?Uc \<bind> (\<lambda>c. ?U \<bind> (\<lambda>x. ?F (\<lambda>k. sg (c k) * x k)))"
    by (rule sign_mix[symmetric])
  also have "\<dots> = ?U \<bind> (\<lambda>x. ?Uc \<bind> (\<lambda>c. ?F (\<lambda>k. sg (c k) * x k)))"
    by (rule bind_commute_spmf)
  also have "\<dots> = ?U \<bind> (\<lambda>x. if sufficient (sqf x) then ?Ug \<bind> (\<lambda>g. return_spmf (sqf x, g)) else return_pmf None)"
  proof (rule bind_spmf_cong[OF refl])
    fix x :: "('b + 's) \<times> 'u \<Rightarrow> gf3329"
    have sq: "sqf (\<lambda>k. sg (c k) * x k) = sqf x" for c
      by (rule ext) (simp add: sqf_def sg_sq)
    show "?Uc \<bind> (\<lambda>c. ?F (\<lambda>k. sg (c k) * x k))
        = (if sufficient (sqf x) then ?Ug \<bind> (\<lambda>g. return_spmf (sqf x, g)) else return_pmf None)"
    proof (cases "sufficient (sqf x)")
      case False
      then show ?thesis by (simp add: sq)
    next
      case True
      let ?Y = "sqf x"
      let ?\<sigma> = "\<lambda>j :: 'u \<times> 'b. (asg ?Y (fst j) (snd j), fst j)"
      have nz: "x (?\<sigma> j) \<noteq> 0" for j
      proof -
        have "?Y (?\<sigma> j) \<noteq> 0" by (rule asg_nz[OF True])
        then show ?thesis by (auto simp add: sqf_def)
      qed
      have bit: "(\<lambda>j :: 'u \<times> 'b. bitf (\<lambda>k. sg (c k) * x k) (fst j) (snd j)) = (\<lambda>j. c (?\<sigma> j) = gf_bit (x (?\<sigma> j)))" for c
        by (rule ext) (simp add: bitf_def eff_def sq gf_bit_sg[OF nz])
      have "?Uc \<bind> (\<lambda>c. ?F (\<lambda>k. sg (c k) * x k)) = ?Uc \<bind> (\<lambda>c. return_spmf (?Y, \<lambda>j. c (?\<sigma> j) = gf_bit (x (?\<sigma> j))))"
        using True by (simp add: sq bit)
      also have "\<dots> = map_spmf (\<lambda>c. \<lambda>j. c (?\<sigma> j) = gf_bit (x (?\<sigma> j))) ?Uc \<bind> (\<lambda>g. return_spmf (?Y, g))"
        by (simp add: bind_map_spmf o_def)
      also have "\<dots> = ?Ug \<bind> (\<lambda>g. return_spmf (?Y, g))"
        by (simp only: restrict_flip_uniform[OF asg_inj[OF True]])
      finally show ?thesis using True by simp
    qed
  qed
  also have "\<dots> = bind_spmf ?U (\<lambda>x. bind_spmf (if sufficient (sqf x) then return_spmf (sqf x) else return_pmf None)
        (\<lambda>Y. bind_spmf ?Ug (\<lambda>g. return_spmf (Y, g))))"
    by (simp only: if_bind_None)
  finally show ?thesis by (simp only: bind_spmf_assoc)
qed

text \<open>
  The conditioned form. \<open>sgen\<close> is the law of the table of slot values given that the
  announcement is sufficient, \<open>ygen\<close> the law of the squares given the same.
\<close>

definition sgen0 :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) spmf" where
  "sgen0 = spmf_of_set UNIV \<bind> (\<lambda>x. if sufficient (sqf x) then return_spmf x else return_pmf None)"

definition sgen :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) spmf" where "sgen = mk_lossless sgen0"

definition ygen :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) spmf" where "ygen = map_spmf sqf sgen"

lemma mk_lossless_pair1:
  assumes "lossless_spmf q"
  shows "mk_lossless (pair_spmf p q) = pair_spmf (mk_lossless p) q"
proof (rule spmf_eqI)
  fix z
  show "spmf (mk_lossless (pair_spmf p q)) z = spmf (pair_spmf (mk_lossless p) q) z"
    using assms by (cases z) (simp add: lossless_weight_spmfD)
qed

theorem refill_fair_cond:
  "map_spmf (\<lambda>x. (sqf x, \<lambda>j :: 'u \<times> 'b. bitf x (fst j) (snd j))) sgen
   = pair_spmf ygen (spmf_of_set (UNIV :: ('u \<times> 'b \<Rightarrow> bool) set))"
proof -
  let ?Ug = "spmf_of_set (UNIV :: ('u \<times> 'b \<Rightarrow> bool) set)"
  have a: "map_spmf (\<lambda>x. (sqf x, \<lambda>j :: 'u \<times> 'b. bitf x (fst j) (snd j))) sgen0
      = spmf_of_set UNIV \<bind> (\<lambda>x. if sufficient (sqf x) then return_spmf (sqf x, \<lambda>j :: 'u \<times> 'b. bitf x (fst j) (snd j)) else return_pmf None)"
    unfolding sgen0_def map_bind_spmf o_def by (rule bind_spmf_cong[OF refl]) simp
  have b: "map_spmf sqf sgen0 = spmf_of_set UNIV \<bind> (\<lambda>x. if sufficient (sqf x) then return_spmf (sqf x) else return_pmf None)"
    unfolding sgen0_def map_bind_spmf o_def by (rule bind_spmf_cong[OF refl]) simp
  have "map_spmf (\<lambda>x. (sqf x, \<lambda>j :: 'u \<times> 'b. bitf x (fst j) (snd j))) sgen0 = pair_spmf (map_spmf sqf sgen0) ?Ug"
    unfolding a b refill_bits_fair by (simp add: pair_spmf_alt_def)
  then have "mk_lossless (map_spmf (\<lambda>x. (sqf x, \<lambda>j :: 'u \<times> 'b. bitf x (fst j) (snd j))) sgen0)
      = mk_lossless (pair_spmf (map_spmf sqf sgen0) ?Ug)" by simp
  then show ?thesis by (simp add: sgen_def ygen_def mk_lossless_pair1)
qed

text \<open>The same with the bits as one list per key, for an enumeration \<open>ul\<close> of the slots: the
  form of the packed session's assumption on its selection rule.\<close>

lemma coin_table_lists:
  assumes ul: "distinct ul" "set ul = (UNIV :: 'u set)"
  shows "map_spmf (\<lambda>g :: 'u \<times> 'b \<Rightarrow> bool. map (\<lambda>u. map (\<lambda>b. g (u, b)) bl) ul) (spmf_of_set UNIV)
       = iid (length ul) (iid (length bl) coin_spmf)"
proof -
  have cur: "map_spmf (\<lambda>g :: 'u \<times> 'b \<Rightarrow> bool. \<lambda>u b. g (u, b)) (spmf_of_set UNIV) = spmf_of_set UNIV"
  proof -
    have i: "inj (\<lambda>g :: 'u \<times> 'b \<Rightarrow> bool. \<lambda>u b. g (u, b))" by (rule injI) (auto simp add: fun_eq_iff)
    have s: "range (\<lambda>g :: 'u \<times> 'b \<Rightarrow> bool. \<lambda>u b. g (u, b)) = UNIV"
      by (rule surjI[where f="\<lambda>h p. h (fst p) (snd p)"]) simp
    show ?thesis using i by (simp add: map_spmf_of_set_inj_on s)
  qed
  have "map_spmf (\<lambda>g :: 'u \<times> 'b \<Rightarrow> bool. map (\<lambda>u. map (\<lambda>b. g (u, b)) bl) ul) (spmf_of_set UNIV)
      = map_spmf (map (\<lambda>h :: 'b \<Rightarrow> bool. map h bl)) (map_spmf (\<lambda>k :: 'u \<Rightarrow> 'b \<Rightarrow> bool. map k ul)
          (map_spmf (\<lambda>g :: 'u \<times> 'b \<Rightarrow> bool. \<lambda>u b. g (u, b)) (spmf_of_set UNIV)))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (map (\<lambda>h :: 'b \<Rightarrow> bool. map h bl)) (iid (length ul) (spmf_of_set UNIV))"
    by (simp only: cur fun_list_uniform[OF ul])
  also have "\<dots> = iid (length ul) (map_spmf (\<lambda>h :: 'b \<Rightarrow> bool. map h bl) (spmf_of_set UNIV))"
    by (rule iid_map)
  also have "\<dots> = iid (length ul) (iid (length bl) (spmf_of_set UNIV))"
    by (simp only: fun_list_uniform[OF bl])
  finally show ?thesis .
qed

theorem refill_S1_lists:
  assumes ul: "distinct ul" "set ul = (UNIV :: 'u set)"
  shows "map_spmf (\<lambda>x. (sqf x, map (\<lambda>u. map (bitf x u) bl) ul)) sgen
       = pair_spmf ygen (iid (length ul) (iid (length bl) coin_spmf))"
proof -
  let ?L = "\<lambda>g :: 'u \<times> 'b \<Rightarrow> bool. map (\<lambda>u. map (\<lambda>b. g (u, b)) bl) ul"
  have "map_spmf (\<lambda>x. (sqf x, map (\<lambda>u. map (bitf x u) bl) ul)) sgen
      = map_spmf (apsnd ?L) (map_spmf (\<lambda>x. (sqf x, \<lambda>j :: 'u \<times> 'b. bitf x (fst j) (snd j))) sgen)"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (apsnd ?L) (pair_spmf ygen (spmf_of_set UNIV))"
    by (simp only: refill_fair_cond)
  also have "\<dots> = pair_spmf ygen (map_spmf ?L (spmf_of_set UNIV))"
    by (simp only: pair_map_spmf2)
  finally show ?thesis by (simp only: coin_table_lists[OF ul])
qed

lemma sgen_sufficient: "x \<in> set_spmf sgen \<Longrightarrow> sufficient (sqf x)"
  by (auto simp add: sgen_def sgen0_def split: if_split_asm)

subsection \<open>S2: the member function is a polynomial, and its slot values are the bits\<close>

text \<open>
  \<open>uv y\<close> is the slot value of U and \<open>cv y\<close> that of C for a square y, as the collector computes
  them in round \<open>Roots\<close>: 0 on a dead slot, otherwise \<open>canonical_root_inv y\<close> and its inverse
  (1 for a value that is no square, which honest senders cannot produce). \<open>bsh Y x v\<close> is the
  closure \<open>bit\<close> of round \<open>TSend\<close> for a member at the point x that holds the shares v of all
  rows: \<open>(U x + live + patch) / 2\<close>.
\<close>

definition uv :: "gf3329 \<Rightarrow> gf3329" where
  "uv y = (if y = 0 then 0 else if y \<in> gf_squares then uy y else 1)"

definition cv :: "gf3329 \<Rightarrow> gf3329" where
  "cv y = (if y = 0 then 0 else inverse (uv y))"

definition Upoly :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> 'b \<Rightarrow> gf3329 poly" where
  "Upoly Y b = slint \<beta> (\<lambda>u. uv (Y (Inl b, u)))"

definition Cpoly :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> 'b \<Rightarrow> gf3329 poly" where
  "Cpoly Y b = slint \<beta> (\<lambda>u. cv (Y (Inl b, u)))"

definition patched :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> 'b \<Rightarrow> 'u set" where
  "patched Y b = {u. Y (Inl b, u) = 0 \<and> lpos (dl Y u) b < length (lsp Y u)}"

definition bsh :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> gf3329 \<Rightarrow> ('b + 's \<Rightarrow> gf3329) \<Rightarrow> 'b \<Rightarrow> gf3329" where
  "bsh Y x v = (\<lambda>b. (poly (Upoly Y b) x * v (Inl b)
       + (1 - (\<Sum>u\<in>{u. Y (Inl b, u) = 0}. poly (lagb \<beta> u) x))
       + (\<Sum>u\<in>patched Y b. poly (lagb \<beta> u) x * (uy (Y (Inr (spr Y u b), u)) * v (Inr (spr Y u b)) + 1))) / 2)"

definition slotv :: "('b + 's \<Rightarrow> gf3329) list \<Rightarrow> ('b + 's) \<times> 'u \<Rightarrow> gf3329" where
  "slotv X = (\<lambda>c. pev X (\<beta> (snd c)) (fst c))"

definition bpoly :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> ('b + 's \<Rightarrow> gf3329) list \<Rightarrow> 'b \<Rightarrow> gf3329 poly" where
  "bpoly Y X b = Upoly Y b * ppoly X (Inl b)
       + (1 - (\<Sum>u\<in>{u. Y (Inl b, u) = 0}. lagb \<beta> u))
       + (\<Sum>u\<in>patched Y b. lagb \<beta> u * (smult (uy (Y (Inr (spr Y u b), u))) (ppoly X (Inr (spr Y u b))) + 1))"

lemma poly_bpoly: "poly (bpoly Y X b) x / 2 = bsh Y x (pev X x) b"
  by (simp add: bpoly_def bsh_def poly_sum pev_ppoly)

lemma degree_bpoly:
  assumes "0 < length X"
  shows "degree (bpoly Y X b) \<le> length X + CARD('u) - 2"
proof -
  let ?N = "length X + CARD('u) - 2"
  have c: "0 < CARD('u)" by simp
  have dl: "degree (lagb \<beta> (u :: 'u)) \<le> CARD('u) - 1" for u by (rule degree_lagb)
  have dX: "degree (ppoly X r) \<le> length X - 1" for r by (rule degree_ppoly)
  have dU: "degree (Upoly Y b) \<le> CARD('u) - 1" unfolding Upoly_def by (rule degree_lint)
  have 1: "degree (Upoly Y b * ppoly X (Inl b)) \<le> ?N"
    using degree_mult_le[of "Upoly Y b" "ppoly X (Inl b)"] dU dX[of "Inl b"] assms c by linarith
  have s1: "degree (\<Sum>u\<in>{u. Y (Inl b, u) = 0}. lagb \<beta> u) \<le> CARD('u) - 1"
  proof (rule degree_sum_le)
    show "finite {u. Y (Inl b, u) = 0}" by simp
    fix u :: 'u
    show "degree (lagb \<beta> u) \<le> CARD('u) - 1" by (rule dl)
  qed
  have 2: "degree (1 - (\<Sum>u\<in>{u. Y (Inl b, u) = 0}. lagb \<beta> u)) \<le> ?N"
  proof (rule degree_diff_le)
    show "degree (1 :: gf3329 poly) \<le> ?N" by simp
    show "degree (\<Sum>u\<in>{u. Y (Inl b, u) = 0}. lagb \<beta> u) \<le> ?N" using s1 assms c by linarith
  qed
  have 3: "degree (\<Sum>u\<in>patched Y b. lagb \<beta> u * (smult (uy (Y (Inr (spr Y u b), u))) (ppoly X (Inr (spr Y u b))) + 1)) \<le> ?N"
  proof (rule degree_sum_le)
    show "finite (patched Y b)" by simp
    fix u assume "u \<in> patched Y b"
    let ?q = "smult (uy (Y (Inr (spr Y u b), u))) (ppoly X (Inr (spr Y u b))) + 1"
    have "degree ?q \<le> length X - 1"
    proof (rule degree_add_le)
      show "degree (smult (uy (Y (Inr (spr Y u b), u))) (ppoly X (Inr (spr Y u b)))) \<le> length X - 1"
        by (rule order_trans[OF degree_smult_le dX])
      show "degree (1 :: gf3329 poly) \<le> length X - 1" by simp
    qed
    then show "degree (lagb \<beta> u * ?q) \<le> ?N"
      using degree_mult_le[of "lagb \<beta> u" ?q] dl[of u] assms c by linarith
  qed
  show ?thesis unfolding bpoly_def by (intro degree_add_le 1 2 3)
qed

text \<open>At a slot point, on the slot values of the rows, the member function gives the bit.\<close>

lemma bsh_slot:
  fixes x :: "('b + 's) \<times> 'u \<Rightarrow> gf3329"
  assumes suf: "sufficient (sqf x)"
  shows "bsh (sqf x) (\<beta> w) (\<lambda>r. x (r, w)) b = of_bool (bitf x w b)"
proof -
  let ?Y = "sqf x"
  let ?a = "x (Inl b, w)"
  have U: "poly (Upoly ?Y b) (\<beta> w) = uv (?Y (Inl b, w))"
    unfolding Upoly_def by (rule poly_lint[OF inj_\<beta>])
  have D: "(\<Sum>u\<in>{u. ?Y (Inl b, u) = 0}. poly (lagb \<beta> u) (\<beta> w)) = (if ?Y (Inl b, w) = 0 then 1 else 0)"
    using sum_lag_delta[of "{u. ?Y (Inl b, u) = 0}" w "\<lambda>_. 1 :: gf3329"]
    by (simp add: poly_lagb[OF inj_\<beta>])
  have Pt: "(\<Sum>u\<in>patched ?Y b. poly (lagb \<beta> u) (\<beta> w) * T u) = (if w \<in> patched ?Y b then T w else 0)"
    for T :: "'u \<Rightarrow> gf3329"
    using sum_lag_delta[of "patched ?Y b" w T] by (simp add: poly_lagb[OF inj_\<beta>])
  show ?thesis
  proof (cases "?a = 0")
    case False
    have Yb: "?Y (Inl b, w) = ?a * ?a" by (simp add: sqf_def)
    have Ynz: "?Y (Inl b, w) \<noteq> 0" using False by (simp add: Yb)
    have np: "w \<notin> patched ?Y b" using Ynz by (simp add: patched_def)
    have "uv (?Y (Inl b, w)) = uy (?a * ?a)" using False gf_squares_sq[OF False] by (simp add: uv_def Yb)
    then have "bsh ?Y (\<beta> w) (\<lambda>r. x (r, w)) b = (?a * uy (?a * ?a) + 1) / 2"
      using Ynz np by (simp add: bsh_def U D Pt mult.commute)
    also have "\<dots> = of_bool (gf_bit ?a)" by (rule bit_affine[OF False])
    also have "\<dots> = of_bool (bitf x w b)" using Ynz by (simp add: bitf_def eff_def asg_def)
    finally show ?thesis .
  next
    case True
    let ?s = "spr ?Y w b"
    let ?a' = "x (Inr ?s, w)"
    have Y0: "?Y (Inl b, w) = 0" using True by (simp add: sqf_def)
    have p: "w \<in> patched ?Y b" using spare_pos[where Y="?Y" and b=b and u=w, OF suf Y0] Y0 by (simp add: patched_def)
    have "?Y (Inr ?s, w) \<noteq> 0" using spr_live[where Y="?Y" and b=b and u=w, OF suf Y0] by (simp add: live_sq_def gf_squares_nz)
    then have a': "?a' \<noteq> 0" by (auto simp add: sqf_def)
    have Ys: "?Y (Inr ?s, w) = ?a' * ?a'" by (simp add: sqf_def)
    have "bsh ?Y (\<beta> w) (\<lambda>r. x (r, w)) b = (?a' * uy (?a' * ?a') + 1) / 2"
      using Y0 p True by (simp add: bsh_def U D Pt uv_def Ys mult.commute)
    also have "\<dots> = of_bool (gf_bit ?a')" by (rule bit_affine[OF a'])
    also have "\<dots> = of_bool (bitf x w b)" using Y0 by (simp add: bitf_def eff_def asg_def)
    finally show ?thesis .
  qed
qed

theorem refill_S2:
  fixes X :: "('b + 's \<Rightarrow> gf3329) list"
  assumes len: "0 < length X" and suf: "sufficient (sqf (slotv X))"
  shows "\<exists>Bc. length Bc = length X + CARD('u) - 1
            \<and> (\<forall>x. pev Bc x = bsh (sqf (slotv X)) x (pev X x))
            \<and> (\<forall>u. pev Bc (\<beta> u) = (\<lambda>b. of_bool (bitf (slotv X) u b)))"
proof -
  let ?Y = "sqf (slotv X)"
  let ?P = "\<lambda>b. smult (1 / 2) (bpoly ?Y X b)"
  have "degree (?P b) < length X + CARD('u) - 1" for b
  proof -
    have "degree (?P b) \<le> length X + CARD('u) - 2"
      by (rule order_trans[OF degree_smult_le degree_bpoly[OF len]])
    moreover have "0 < CARD('u)" by simp
    ultimately show ?thesis using len by linarith
  qed
  then obtain Bc where Bc: "length Bc = length X + CARD('u) - 1" "\<And>x. pev Bc x = (\<lambda>b. poly (?P b) x)"
    using pev_of_polys[of ?P "length X + CARD('u) - 1"] by blast
  have ev: "pev Bc x = bsh ?Y x (pev X x)" for x
    by (rule ext) (simp add: Bc(2) poly_bpoly[symmetric])
  have slot: "bsh ?Y (\<beta> w) (pev X (\<beta> w)) b = of_bool (bitf (slotv X) w b)" for w b
  proof -
    have "pev X (\<beta> w) = (\<lambda>r. slotv X (r, w))" by (simp add: slotv_def)
    then show ?thesis using bsh_slot[where x="slotv X" and w=w and b=b, OF suf] by simp
  qed
  have atslot: "pev Bc (\<beta> w) = (\<lambda>b. of_bool (bitf (slotv X) w b))" for w
    by (rule ext) (simp add: ev slot)
  show ?thesis
    by (intro exI[of _ Bc] conjI allI Bc(1) ev atslot)
qed

subsection \<open>The check of the public polynomials U and C\<close>

text \<open>
  Values 0 and 1 of a member's check post (\<open>Round::Check\<close>: \<open>p1\<close>, \<open>p2\<close>) and their test in
  \<open>check_values\<close> (\<open>RootDegree\<close>: degree below l; \<open>RootProduct\<close>: degree at most \<open>2 l - 2\<close> and
  zero on every slot). A member i at the point \<open>pt i\<close> holds one value \<open>uu i b\<close> of U and one
  value \<open>cc i b\<close> of C per main row b, as the row's collector sent them. \<open>M b\<close> are the slots
  the collector marked dead in row b, and \<open>deadp M b\<close> is the polynomial whose value a member
  computes as \<open>dead\<close>. The challenge g has, per coordinate of the challenge field, one weight for
  each of U and C in \<open>p1\<close> (rows \<open>Inl b\<close>, \<open>Inr b\<close>: the code's \<open>g[0]\<close>, \<open>g[1]\<close>) and one for each
  of the two relations in \<open>p2\<close> (the code's \<open>g[2]\<close>, \<open>g[3]\<close>); it is drawn from coin 0, after
  the values a member holds are fixed.
\<close>

definition deadp :: "('b \<Rightarrow> 'u set) \<Rightarrow> 'b \<Rightarrow> gf3329 poly" where
  "deadp M b = (\<Sum>u\<in>M b. lagb \<beta> u)"

lemma poly_deadp: "poly (deadp M b) (\<beta> w) = (if w \<in> M b then 1 else 0)"
  using sum_lag_delta[of "M b" w "\<lambda>_. 1 :: gf3329"] by (simp add: deadp_def poly_sum poly_lagb[OF inj_\<beta>])

lemma degree_deadp: "degree (deadp M b) \<le> CARD('u) - 1"
  unfolding deadp_def
proof (rule degree_sum_le)
  show "finite (M b)" by simp
  fix u :: 'u
  show "degree (lagb \<beta> u) \<le> CARD('u) - 1" by (rule degree_lagb)
qed

lemma degree_live_mask: "degree (1 - deadp M b) \<le> CARD('u) - 1"
proof (rule degree_diff_le)
  show "degree (1 :: gf3329 poly) \<le> CARD('u) - 1" by simp
  show "degree (deadp M b) \<le> CARD('u) - 1" by (rule degree_deadp)
qed

definition slot0_on :: "nat \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> gf3329) \<Rightarrow> ('i \<Rightarrow> gf3329) set" where
  "slot0_on k H pt = {v. \<exists>p. degree p \<le> k \<and> (\<forall>u. poly p (\<beta> u) = 0) \<and> (\<forall>i\<in>H. v i = poly p (pt i))}"

lemma slot0_on_add:
  assumes "u \<in> slot0_on k H pt" "v \<in> slot0_on k H pt"
  shows "(\<lambda>i. u i + v i) \<in> slot0_on k H pt"
proof -
  obtain p where p: "degree p \<le> k" "\<forall>w. poly p (\<beta> w) = 0" "\<forall>i\<in>H. u i = poly p (pt i)"
    using assms(1) by (auto simp add: slot0_on_def)
  obtain q where q: "degree q \<le> k" "\<forall>w. poly q (\<beta> w) = 0" "\<forall>i\<in>H. v i = poly q (pt i)"
    using assms(2) by (auto simp add: slot0_on_def)
  have "degree (p + q) \<le> k" by (rule degree_add_le[OF p(1) q(1)])
  then show ?thesis unfolding slot0_on_def using p q by (intro CollectI exI[of _ "p + q"]) simp
qed

lemma slot0_on_scale:
  assumes "u \<in> slot0_on k H pt"
  shows "(\<lambda>i. c * u i) \<in> slot0_on k H pt"
proof -
  obtain p where p: "degree p \<le> k" "\<forall>w. poly p (\<beta> w) = 0" "\<forall>i\<in>H. u i = poly p (pt i)"
    using assms by (auto simp add: slot0_on_def)
  have "degree (smult c p) \<le> k" by (rule order_trans[OF degree_smult_le p(1)])
  then show ?thesis unfolding slot0_on_def using p by (intro CollectI exI[of _ "smult c p"]) simp
qed

definition p1 :: "('k \<Rightarrow> 'b + 'b \<Rightarrow> gf3329) \<Rightarrow> ('i \<Rightarrow> 'b \<Rightarrow> gf3329) \<Rightarrow> ('i \<Rightarrow> 'b \<Rightarrow> gf3329) \<Rightarrow> 'i \<Rightarrow> 'k \<Rightarrow> gf3329" where
  "p1 g uu cc i c = (\<Sum>r\<in>UNIV. g c r * (case r of Inl b \<Rightarrow> uu i b | Inr b \<Rightarrow> cc i b))"

definition p2 :: "('k \<Rightarrow> 'b + 'b \<Rightarrow> gf3329) \<Rightarrow> ('b \<Rightarrow> 'u set) \<Rightarrow> ('i \<Rightarrow> gf3329) \<Rightarrow> ('i \<Rightarrow> 'b \<Rightarrow> gf3329) \<Rightarrow> ('i \<Rightarrow> 'b \<Rightarrow> gf3329)
    \<Rightarrow> 'i \<Rightarrow> 'k \<Rightarrow> gf3329" where
  "p2 g M pt uu cc i c = (\<Sum>r\<in>UNIV. g c r * (case r of
       Inl b \<Rightarrow> uu i b * cc i b - (1 - poly (deadp M b) (pt i))
     | Inr b \<Rightarrow> cc i b * poly (deadp M b) (pt i)))"

text \<open>The two values in the order of the code: per main row, the weights of U and C, and of
  the two relations.\<close>

lemma sum_Plus_UNIV:
  fixes f :: "'x::finite + 'y::finite \<Rightarrow> 'a::comm_monoid_add"
  shows "(\<Sum>r\<in>UNIV. f r) = (\<Sum>a\<in>UNIV. f (Inl a)) + (\<Sum>b\<in>UNIV. f (Inr b))"
proof -
  have "sum f (UNIV :: ('x + 'y) set) = sum f (UNIV <+> UNIV)" by (simp only: UNIV_Plus_UNIV)
  also have "\<dots> = sum (f \<circ> Inl) UNIV + sum (f \<circ> Inr) UNIV" by (rule sum.Plus) simp_all
  finally show ?thesis by (simp add: o_def)
qed

lemma p1_rows: "p1 g uu cc i c = (\<Sum>b\<in>UNIV. g c (Inl b) * uu i b + g c (Inr b) * cc i b)"
  by (simp add: p1_def sum_Plus_UNIV sum.distrib)

lemma p2_rows: "p2 g M pt uu cc i c = (\<Sum>b\<in>UNIV. g c (Inl b) * (uu i b * cc i b - (1 - poly (deadp M b) (pt i)))
     + g c (Inr b) * (cc i b * poly (deadp M b) (pt i)))"
  by (simp add: p2_def sum_Plus_UNIV sum.distrib)

text \<open>What the rule prescribes passes: U and C of degree below l with product the live mask
  on the slots and C zero on the dead slots.\<close>

theorem public_data_complete:
  fixes Uh Ch :: "'b \<Rightarrow> gf3329 poly"
  assumes dU: "\<And>b. degree (Uh b) \<le> CARD('u) - 1" and dC: "\<And>b. degree (Ch b) \<le> CARD('u) - 1"
    and prod: "\<And>b w. poly (Uh b) (\<beta> w) * poly (Ch b) (\<beta> w) = (if w \<in> M b then 0 else 1)"
    and zero: "\<And>b w. w \<in> M b \<Longrightarrow> poly (Ch b) (\<beta> w) = 0"
    and uu: "\<And>i b. uu i b = poly (Uh b) (pt i)" and cc: "\<And>i b. cc i b = poly (Ch b) (pt i)"
  shows "(\<lambda>i. p1 g uu cc i c) \<in> deg_evals (CARD('u) - 1) pt"
    and "(\<lambda>i. p2 g M pt uu cc i c) \<in> slot0_on (2 * CARD('u) - 2) UNIV pt"
proof -
  let ?l = "CARD('u)"
  have l: "0 < ?l" by simp
  let ?A = "\<lambda>r. case r of Inl b \<Rightarrow> Uh b | Inr b \<Rightarrow> Ch b"
  let ?p = "\<Sum>r\<in>UNIV. smult (g c r) (?A r)"
  have "degree ?p \<le> ?l - 1"
  proof (rule degree_sum_le)
    show "finite (UNIV :: ('b + 'b) set)" by simp
    fix r :: "'b + 'b"
    have "degree (?A r) \<le> ?l - 1" by (cases r) (simp_all del: One_nat_def add: dU dC)
    then show "degree (smult (g c r) (?A r)) \<le> ?l - 1" by (rule order_trans[OF degree_smult_le])
  qed
  moreover have "(\<lambda>i. p1 g uu cc i c) = (\<lambda>i. poly ?p (pt i))"
  proof (rule ext)
    fix i
    have e: "(case r of Inl b \<Rightarrow> uu i b | Inr b \<Rightarrow> cc i b) = poly (?A r) (pt i)" for r
      by (cases r) (simp_all add: uu cc)
    show "p1 g uu cc i c = poly ?p (pt i)" by (simp only: p1_def poly_sum poly_smult e)
  qed
  ultimately show "(\<lambda>i. p1 g uu cc i c) \<in> deg_evals (?l - 1) pt" unfolding deg_evals_def by blast
  let ?B = "\<lambda>r. case r of Inl b \<Rightarrow> Uh b * Ch b - (1 - deadp M b) | Inr b \<Rightarrow> Ch b * deadp M b"
  let ?q = "\<Sum>r\<in>UNIV. smult (g c r) (?B r)"
  have dB: "degree (?B r) \<le> 2 * ?l - 2" for r
  proof (cases r)
    case (Inl b)
    have "degree (Uh b * Ch b) \<le> 2 * ?l - 2"
      using degree_mult_le[of "Uh b" "Ch b"] dU[of b] dC[of b] l by linarith
    moreover have "degree (1 - deadp M b) \<le> 2 * ?l - 2"
      using degree_live_mask[of M b] l by linarith
    ultimately have "degree (Uh b * Ch b - (1 - deadp M b)) \<le> 2 * ?l - 2" by (rule degree_diff_le)
    then show ?thesis by (simp only: Inl sum.case)
  next
    case (Inr b)
    have "degree (Ch b * deadp M b) \<le> 2 * ?l - 2"
      using degree_mult_le[of "Ch b" "deadp M b"] dC[of b] degree_deadp[of M b] l by linarith
    then show ?thesis by (simp only: Inr sum.case)
  qed
  have "degree ?q \<le> 2 * ?l - 2"
  proof (rule degree_sum_le)
    show "finite (UNIV :: ('b + 'b) set)" by simp
    fix r :: "'b + 'b"
    show "degree (smult (g c r) (?B r)) \<le> 2 * ?l - 2" by (rule order_trans[OF degree_smult_le dB])
  qed
  moreover have "poly ?q (\<beta> w) = 0" for w
  proof -
    have "poly (?B r) (\<beta> w) = 0" for r
      by (cases r) (simp_all add: poly_deadp prod zero)
    then show ?thesis by (simp add: poly_sum)
  qed
  moreover have "p2 g M pt uu cc i c = poly ?q (pt i)" for i
  proof -
    have e: "(case r of Inl b \<Rightarrow> uu i b * cc i b - (1 - poly (deadp M b) (pt i)) | Inr b \<Rightarrow> cc i b * poly (deadp M b) (pt i))
        = poly (?B r) (pt i)" for r
      by (cases r) (simp_all add: uu cc)
    show ?thesis by (simp only: p2_def poly_sum poly_smult e)
  qed
  ultimately show "(\<lambda>i. p2 g M pt uu cc i c) \<in> slot0_on (2 * ?l - 2) UNIV pt"
    unfolding slot0_on_def by blast
qed

text \<open>The polynomials an honest collector sends for squares Y satisfy those conditions, with
  the dead marks it posts.\<close>

lemma uv_cv: "uv y * cv y = (if y = 0 then 0 else 1)"
proof (cases "y = 0")
  case True then show ?thesis by (simp add: uv_def cv_def)
next
  case False
  have "uv y \<noteq> 0"
  proof (cases "y \<in> gf_squares")
    case True
    then obtain x where "x \<noteq> 0" "y = x * x" by (auto simp add: gf_squares_def gf_units_def)
    then show ?thesis using uy_nz[of x] True by (simp add: uv_def)
  next
    case False
    then show ?thesis using \<open>y \<noteq> 0\<close> by (simp add: uv_def)
  qed
  then show ?thesis using False by (simp add: cv_def)
qed

lemma honest_roots:
  shows "degree (Upoly Y b) \<le> CARD('u) - 1"
    and "degree (Cpoly Y b) \<le> CARD('u) - 1"
    and "poly (Upoly Y b) (\<beta> w) * poly (Cpoly Y b) (\<beta> w) = (if w \<in> {u. Y (Inl b, u) = 0} then 0 else 1)"
    and "w \<in> {u. Y (Inl b, u) = 0} \<Longrightarrow> poly (Cpoly Y b) (\<beta> w) = 0"
proof -
  show "degree (Upoly Y b) \<le> CARD('u) - 1" unfolding Upoly_def by (rule degree_lint)
  show "degree (Cpoly Y b) \<le> CARD('u) - 1" unfolding Cpoly_def by (rule degree_lint)
  show "poly (Upoly Y b) (\<beta> w) * poly (Cpoly Y b) (\<beta> w) = (if w \<in> {u. Y (Inl b, u) = 0} then 0 else 1)"
    by (simp add: Upoly_def Cpoly_def poly_lint[OF inj_\<beta>] uv_cv)
  show "poly (Cpoly Y b) (\<beta> w) = 0" if "w \<in> {u. Y (Inl b, u) = 0}"
    using that by (simp add: Cpoly_def poly_lint[OF inj_\<beta>] cv_def)
qed

text \<open>A value of U or C that is not on a polynomial of degree below l, on the honest
  positions, fails the first test.\<close>

theorem public_data_degree_caught:
  fixes uu cc :: "'i \<Rightarrow> 'b \<Rightarrow> gf3329"
  assumes bad: "(\<lambda>i. uu i b0) \<notin> deg_on (CARD('u) - 1) H pt \<or> (\<lambda>i. cc i b0) \<notin> deg_on (CARD('u) - 1) H pt"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k::finite \<Rightarrow> 'b + 'b \<Rightarrow> gf3329) set)))
           {g. \<forall>c. (\<lambda>i. p1 g uu cc i c) \<in> deg_on (CARD('u) - 1) H pt}
         \<le> 1 / real (CARD(gf3329) ^ CARD('k))"
proof -
  let ?E = "\<lambda>(r :: 'b + 'b) i. case r of Inl b \<Rightarrow> uu i b | Inr b \<Rightarrow> cc i b"
  obtain r0 where r0: "?E r0 \<notin> deg_on (CARD('u) - 1) H pt"
  proof (cases "(\<lambda>i. uu i b0) \<notin> deg_on (CARD('u) - 1) H pt")
    case True
    then have "?E (Inl b0) \<notin> deg_on (CARD('u) - 1) H pt" by simp
    then show ?thesis by (rule that)
  next
    case False
    then have "(\<lambda>i. cc i b0) \<notin> deg_on (CARD('u) - 1) H pt" using bad by simp
    then have "?E (Inr b0) \<notin> deg_on (CARD('u) - 1) H pt" by simp
    then show ?thesis by (rule that)
  qed
  have "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b + 'b \<Rightarrow> gf3329) set)))
          {g. \<forall>c. (\<lambda>i. (\<lambda>_ _. 0) i c + (\<Sum>r\<in>UNIV. g c r * ?E r i)) \<in> deg_on (CARD('u) - 1) H pt}
        \<le> 1 / real (CARD(gf3329) ^ CARD('k))"
    by (rule degree_check_on_sound[where E = ?E and ?b0.0 = r0, OF r0])
  then show ?thesis by (simp add: p1_def)
qed

text \<open>With more than \<open>2 l - 2\<close> honest positions on which U and C are polynomials of degree below
  l: if their product is not the live mask on some slot, or C is not zero on a slot marked
  dead, the second test fails.\<close>

theorem public_data_product_caught:
  fixes Uh Ch :: "'b \<Rightarrow> gf3329 poly" and uu cc :: "'i \<Rightarrow> 'b \<Rightarrow> gf3329"
  assumes fin: "finite H" and inj: "inj_on pt H" and big: "2 * CARD('u) - 2 < card H"
    and dU: "\<And>b. degree (Uh b) \<le> CARD('u) - 1" and dC: "\<And>b. degree (Ch b) \<le> CARD('u) - 1"
    and uu: "\<And>i b. i \<in> H \<Longrightarrow> uu i b = poly (Uh b) (pt i)" and cc: "\<And>i b. i \<in> H \<Longrightarrow> cc i b = poly (Ch b) (pt i)"
    and bad: "poly (Uh b0) (\<beta> w0) * poly (Ch b0) (\<beta> w0) \<noteq> (if w0 \<in> M b0 then 0 else 1)
              \<or> (w0 \<in> M b0 \<and> poly (Ch b0) (\<beta> w0) \<noteq> 0)"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k::finite \<Rightarrow> 'b + 'b \<Rightarrow> gf3329) set)))
           {g. \<forall>c. (\<lambda>i. p2 g M pt uu cc i c) \<in> slot0_on (2 * CARD('u) - 2) H pt}
         \<le> 1 / real (CARD(gf3329) ^ CARD('k))"
proof -
  let ?l = "CARD('u)"
  let ?k = "2 * ?l - 2"
  have l: "0 < ?l" by simp
  let ?E = "\<lambda>(r :: 'b + 'b) i. case r of Inl b \<Rightarrow> uu i b * cc i b - (1 - poly (deadp M b) (pt i))
                                       | Inr b \<Rightarrow> cc i b * poly (deadp M b) (pt i)"
  let ?R = "Uh b0 * Ch b0 - (1 - deadp M b0)"
  let ?R' = "Ch b0 * deadp M b0"
  have dR: "degree ?R \<le> ?k"
  proof -
    have "degree (Uh b0 * Ch b0) \<le> ?k"
      using degree_mult_le[of "Uh b0" "Ch b0"] dU[of b0] dC[of b0] l by linarith
    moreover have "degree (1 - deadp M b0) \<le> ?k"
      using degree_live_mask[of M b0] l by linarith
    ultimately show ?thesis by (rule degree_diff_le)
  qed
  have dR': "degree ?R' \<le> ?k"
    using degree_mult_le[of "Ch b0" "deadp M b0"] dC[of b0] degree_deadp[of M b0] l by linarith
  have off: "v \<notin> slot0_on ?k H pt"
    if ag: "\<And>i. i \<in> H \<Longrightarrow> v i = poly R (pt i)" and d: "degree R \<le> ?k" and nz: "poly R (\<beta> w0) \<noteq> 0"
    for v :: "'i \<Rightarrow> gf3329" and R
  proof
    assume "v \<in> slot0_on ?k H pt"
    then obtain p where p: "degree p \<le> ?k" "\<forall>w. poly p (\<beta> w) = 0" "\<forall>i\<in>H. v i = poly p (pt i)"
      by (auto simp add: slot0_on_def)
    have "p = R"
    proof (rule poly_eq_on[OF fin inj big p(1) d])
      fix i assume i: "i \<in> H"
      have "poly p (pt i) = v i" using p(3) i by simp
      also have "\<dots> = poly R (pt i)" by (rule ag[OF i])
      finally show "poly p (pt i) = poly R (pt i)" .
    qed
    then show False using p(2) nz by simp
  qed
  obtain r0 where r0: "?E r0 \<notin> slot0_on ?k H pt"
  proof (cases "poly (Uh b0) (\<beta> w0) * poly (Ch b0) (\<beta> w0) \<noteq> (if w0 \<in> M b0 then 0 else 1)")
    case True
    have "?E (Inl b0) \<notin> slot0_on ?k H pt"
      by (rule off[OF _ dR]) (use True in \<open>auto simp add: uu cc poly_deadp\<close>)
    then show ?thesis by (rule that)
  next
    case False
    then have b: "w0 \<in> M b0" "poly (Ch b0) (\<beta> w0) \<noteq> 0" using bad by auto
    have "?E (Inr b0) \<notin> slot0_on ?k H pt"
      by (rule off[OF _ dR']) (use b in \<open>auto simp add: cc poly_deadp\<close>)
    then show ?thesis by (rule that)
  qed
  have "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b + 'b \<Rightarrow> gf3329) set)))
          {g. \<forall>c. (\<lambda>i. (\<lambda>_ _. 0) i c + (\<Sum>r\<in>UNIV. g c r * ?E r i)) \<in> slot0_on ?k H pt}
        \<le> 1 / real (CARD(gf3329) ^ CARD('k))"
    by (rule subspace_test_sound[where E = ?E and ?b0.0 = r0, OF slot0_on_add slot0_on_scale r0])
  then show ?thesis by (simp add: p2_def)
qed

end

section \<open>An instance\<close>

text \<open>Two slots at 0 and -1 (\<open>slot_points 2\<close>), two bit positions, two spare rows. In the
  table below slot 0 of the first main row is dead and every other square is 1: the dead slot
  takes the first spare row, and the announcement is sufficient.\<close>

interpretation toy_refill: refill "\<lambda>u :: bool. if u then - 1 else 0" "[False, True]" "[False, True]"
  by unfold_locales (auto simp add: inj_on_def split: if_split_asm)

definition toy_Y :: "(bool + bool) \<times> bool \<Rightarrow> gf3329" where
  "toy_Y c = (if c = (Inl False, False) then 0 else 1)"

lemma one_gf_square: "(1 :: gf3329) \<in> gf_squares"
  using gf_squares_sq[of 1] by simp

lemma toy_refill_trace:
  "toy_refill.sufficient toy_Y"
  "toy_refill.asg toy_Y False False = Inr False"
  "toy_refill.asg toy_Y True False = Inl False"
  "toy_refill.asg toy_Y False True = Inl True"
proof -
  have p: "lpos [False] False = 0" using lpos_nth[of "[False]" 0] by simp
  show "toy_refill.sufficient toy_Y"
    by (simp add: toy_refill.sufficient_def toy_refill.dl_def toy_refill.lsp_def toy_refill.live_sq_def
        toy_Y_def one_gf_square)
  show "toy_refill.asg toy_Y False False = Inr False"
    by (simp add: toy_refill.asg_def toy_refill.spr_def toy_refill.dl_def toy_refill.lsp_def
        toy_refill.live_sq_def toy_Y_def one_gf_square p)
  show "toy_refill.asg toy_Y True False = Inl False" "toy_refill.asg toy_Y False True = Inl True"
    by (simp_all add: toy_refill.asg_def toy_Y_def)
qed

end
