theory Function_Release_Stock
  imports Function_Release_Rounds
begin

text \<open>
  The ideal preprocessing deals all rows before the batch, the relations between the rows of a
  table included (PROOF.md, 1.3): for every free row it takes the corrupted validators' shares
  from the adversary and draws a uniform row with these shares and the row's secret (\<open>fam\<close>); the
  other rows are computed from the free ones. The validators run on these rows (\<open>vrun\<close>). The run
  is the same as one in which every prepared secret is drawn when it is used (\<open>vrun_lrun\<close>), and
  the stock the code provides is enough (\<open>stock_suffices\<close>).
\<close>

section \<open>Rows, all dealt at once\<close>

text \<open>The free rows of a ticket: the entries of its digits' indicators and of their scaled
  tables but the entries 0, the scalars, the side, the quantity bits, the scaled side, the pad.\<close>

datatype mrow = MU nat nat nat | MA nat nat | MT nat nat nat | MB nat | MR nat nat | MZ nat | MP nat

context gadgets
begin

lemma finite_deg: "finite {F :: 'f poly. degree F \<le> f}"
proof -
  have "{F :: 'f poly. degree F \<le> f} \<subseteq> Poly ` {cs. set cs \<subseteq> UNIV \<and> length cs \<le> Suc f}"
  proof
    fix F :: "'f poly" assume "F \<in> {F. degree F \<le> f}"
    then have "length (coeffs F) \<le> Suc f" by (cases "F = 0") (simp_all add: length_coeffs_degree)
    then show "F \<in> Poly ` {cs. set cs \<subseteq> UNIV \<and> length cs \<le> Suc f}" by (intro image_eqI[of _ _ "coeffs F"]) simp_all
  qed
  then show ?thesis by (rule finite_subset) (intro finite_imageI finite_lists_length_le finite)
qed

lemma shs_fin: "finite (shs \<kappa> s)" by (rule finite_subset[OF _ finite_deg]) (auto simp add: shs_def)

text \<open>Whatever shares the adversary chooses, there is a row with them and any secret.\<close>

lemma shs_ne: "shs \<kappa> s \<noteq> {}"
proof -
  have g: "\<exists>F. degree F \<le> card D \<and> poly F 0 = s \<and> (\<forall>c\<in>D. poly F (pt c) = \<kappa> c)" if "finite D" "D \<subseteq> {..<n}" for D
    using that
  proof (induction D rule: finite_induct)
    case empty
    show ?case by (rule exI[of _ "[:s:]"]) simp
  next
    case (insert d D)
    then obtain F where F: "degree F \<le> card D" "poly F 0 = s" "\<forall>c\<in>D. poly F (pt c) = \<kappa> c" by auto
    let ?V = "\<Prod>c\<in>insert (0 :: 'f) (pt ` D). [:- c, 1:]"
    have dn: "pt d \<notin> insert 0 (pt ` D)"
    proof -
      have "pt d \<noteq> 0" using insert.prems pt_nz by simp
      moreover have "pt d \<noteq> pt c" if "c \<in> D" for c
      proof
        assume "pt d = pt c"
        then have "d = c" using insert.prems that by (intro inj_onD[OF pt_inj]) auto
        then show False using insert.hyps(2) that by simp
      qed
      ultimately show ?thesis by auto
    qed
    have fi: "finite (insert (0 :: 'f) (pt ` D))" using insert.hyps(1) by simp
    have V: "poly ?V (pt d) \<noteq> 0" unfolding poly_prod using dn fi by (auto simp add: prod_zero_iff)
    have V0: "poly ?V x = 0" if "x \<in> insert 0 (pt ` D)" for x
      unfolding poly_prod by (rule prod_zero[OF fi]) (rule bexI[OF _ that], simp)
    have dV: "degree ?V \<le> card (insert d D)"
    proof -
      have "degree ?V \<le> (\<Sum>c\<in>insert (0 :: 'f) (pt ` D). degree [:- c, 1:])" by (rule degree_prod_sum_le[OF fi, unfolded o_def])
      also have "\<dots> = card (insert (0 :: 'f) (pt ` D))" by simp
      also have "\<dots> \<le> Suc (card (pt ` D))" by (rule card_insert_le_m1) simp_all
      also have "\<dots> \<le> Suc (card D)" using card_image_le[OF insert.hyps(1)] by simp
      finally show ?thesis using insert.hyps by simp
    qed
    let ?u = "(\<kappa> d - poly F (pt d)) / poly ?V (pt d)"
    show ?case
    proof (rule exI[of _ "F + smult ?u ?V"], intro conjI ballI)
      show "degree (F + smult ?u ?V) \<le> card (insert d D)"
        by (rule degree_add_le) (use F(1) insert.hyps in simp, rule order_trans[OF degree_smult_le dV])
      show "poly (F + smult ?u ?V) 0 = s" by (simp only: poly_add poly_smult V0[of 0, OF insertI1] F(2) mult_zero_right add_0_right)
      show "poly (F + smult ?u ?V) (pt c) = \<kappa> c" if c: "c \<in> insert d D" for c
      proof (cases "c = d")
        case True
        then show ?thesis using V by simp
      next
        case False
        then have "c \<in> D" using c by simp
        then show ?thesis using V0[of "pt c"] F(3) by (simp only: poly_add poly_smult) simp
      qed
    qed
  qed
  from g[OF finC C(1)] C(2) show ?thesis by (fastforce simp add: shs_def)
qed

text \<open>A family of rows: on the names in N uniform rows with the secrets s and the corrupted
  shares \<open>\<kappa>\<close>, elsewhere 0.\<close>

definition fams :: "'n set \<Rightarrow> ('n \<Rightarrow> nat \<Rightarrow> 'f) \<Rightarrow> ('n \<Rightarrow> 'f) \<Rightarrow> ('n \<Rightarrow> 'f poly) set" where
  "fams N \<kappa> s = {F. \<forall>x. if x \<in> N then F x \<in> shs (\<kappa> x) (s x) else F x = 0}"

lemma fams_shift:
  assumes "\<And>x. x \<notin> N \<Longrightarrow> s x = 0"
  shows "spmf_of_set (fams N \<kappa> s) = map_spmf (\<lambda>K x. up (s x) (K x)) (spmf_of_set (fams N \<kappa> (\<lambda>_. 0)))"
proof -
  have b: "bij_betw (\<lambda>K x. up (s x) (K x)) (fams N \<kappa> (\<lambda>_. 0)) (fams N \<kappa> s)"
  proof (rule bij_betw_byWitness[where f' = "\<lambda>F x. F x - smult (s x) L0"])
    have a: "up (s x) K \<in> shs (\<kappa> x) (s x)" if "K \<in> shs (\<kappa> x) 0" for K x
      using bij_betw_apply[OF up_shs that] .
    show "(\<lambda>K x. up (s x) (K x)) ` fams N \<kappa> (\<lambda>_. 0) \<subseteq> fams N \<kappa> s"
      using a assms by (auto simp add: fams_def up_def split: if_splits)
    have c: "F - smult (s x) L0 \<in> shs (\<kappa> x) 0" if "F \<in> shs (\<kappa> x) (s x)" for F x
      using that L0_C by (auto simp add: shs_def intro!: degree_diff_le order_trans[OF degree_smult_le L0_deg])
    show "(\<lambda>F x. F x - smult (s x) L0) ` fams N \<kappa> s \<subseteq> fams N \<kappa> (\<lambda>_. 0)"
      using c assms by (auto simp add: fams_def split: if_splits)
  qed (simp_all add: up_def)
  then show ?thesis by (simp add: map_spmf_of_set_inj_on bij_betw_def)
qed

lemma fams_lossless:
  assumes "finite N"
  shows "lossless_spmf (spmf_of_set (fams N \<kappa> s))"
proof -
  have "finite {F :: 'a \<Rightarrow> 'f poly. \<forall>x. (x \<in> N \<longrightarrow> F x \<in> {F. degree F \<le> f}) \<and> (x \<notin> N \<longrightarrow> F x = 0)}"
    by (rule finite_set_of_finite_funs[OF assms finite_deg])
  then have "finite (fams N \<kappa> s)" by (rule finite_subset[rotated]) (auto simp add: fams_def shs_def)
  moreover have "(\<lambda>x. if x \<in> N then SOME F. F \<in> shs (\<kappa> x) (s x) else 0) \<in> fams N \<kappa> s"
    using shs_ne by (simp add: fams_def some_in_eq)
  ultimately show ?thesis by auto
qed

lemma fams_zr: "K \<in> fams N \<kappa> (\<lambda>_. 0) \<Longrightarrow> zr (K x)"
  by (cases "x \<in> N") (auto simp add: fams_def shs_def zr_def dest: spec[of _ x])
lemma fams_0: "K \<in> fams N \<kappa> s \<Longrightarrow> x \<notin> N \<Longrightarrow> K x = 0" by (auto simp add: fams_def dest: spec[of _ x])

section \<open>The validators' run\<close>

text \<open>\<open>Nt\<close> tables, \<open>Nq\<close> triples and \<open>Nc\<close> coins are dealt; F names their rows. A program that
  asks for more stops with an error.\<close>

primrec vrun :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f adv \<Rightarrow> (item \<Rightarrow> 'f poly) \<Rightarrow> ('f, 'f poly, 'x) pr \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f hist \<Rightarrow> 'x res \<times> 'f hist" where
  "vrun Nt Nq Nc adv F (Ret x) = (\<lambda>i q c h. (Fin x, h))"
| "vrun Nt Nq Nc adv F Fail = (\<lambda>i q c h. (Bad, h))"
| "vrun Nt Nq Nc adv F (Opn Fs k) = (\<lambda>i q c h. case fst (opn adv h Fs) of None \<Rightarrow> (Stall, snd (opn adv h Fs))
     | Some vs \<Rightarrow> vrun Nt Nq Nc adv F (k vs) i q c (snd (opn adv h Fs)))"
| "vrun Nt Nq Nc adv F (Tab k) = (\<lambda>i q c h. if i < Nt then vrun Nt Nq Nc adv F (k (dtab (cr 1) (\<lambda>h. F (TH i h)) (\<lambda>l. F (TL i l)))) (Suc i) q c h else (Bad, h))"
| "vrun Nt Nq Nc adv F (Tri k) = (\<lambda>i q c h. if q < Nq then vrun Nt Nq Nc adv F (k (F (IA q), F (IB q), F (IC q))) i (Suc q) c h else (Bad, h))"
| "vrun Nt Nq Nc adv F (Coin k) = (\<lambda>i q c h. if c < Nc then vrun Nt Nq Nc adv F (k (F (CO c))) i q (Suc c) h else (Bad, h))"
| "vrun Nt Nq Nc adv F (STab k) = (\<lambda>i q c h. (Bad, h))"
| "vrun Nt Nq Nc adv F (STri k) = (\<lambda>i q c h. (Bad, h))"
| "vrun Nt Nq Nc adv F (SCoin k) = (\<lambda>i q c h. (Bad, h))"
| "vrun Nt Nq Nc adv F (Rnd k) = (\<lambda>i q c h. (Bad, h))"

text \<open>The program uses only prepared items, at most t tables, q triples and c coins.\<close>

primrec need :: "('f, 'f poly, 'x) pr \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "need (Ret x) = (\<lambda>t q c. True)" | "need Fail = (\<lambda>t q c. True)"
| "need (Opn Fs k) = (\<lambda>t q c. \<forall>vs. need (k vs) t q c)"
| "need (Tab k) = (\<lambda>t q c. 0 < t \<and> (\<forall>x. need (k x) (t - 1) q c))"
| "need (Tri k) = (\<lambda>t q c. 0 < q \<and> (\<forall>x. need (k x) t (q - 1) c))"
| "need (Coin k) = (\<lambda>t q c. 0 < c \<and> (\<forall>x. need (k x) t q (c - 1)))"
| "need (STab k) = (\<lambda>t q c. False)" | "need (STri k) = (\<lambda>t q c. False)"
| "need (SCoin k) = (\<lambda>t q c. False)" | "need (Rnd k) = (\<lambda>t q c. False)"

fun itv :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> item \<Rightarrow> bool" where
  "itv Nt Nq Nc (TH i h) = (i < Nt \<and> 0 < h \<and> h < NH)" | "itv Nt Nq Nc (TL i l) = (i < Nt \<and> 0 < l \<and> l < LL)"
| "itv Nt Nq Nc (IA q) = (q < Nq)" | "itv Nt Nq Nc (IB q) = (q < Nq)" | "itv Nt Nq Nc (IC q) = (q < Nq)"
| "itv Nt Nq Nc (CO c) = (c < Nc)"

text \<open>The secrets of the items, from uniform r, (a, b) and coins.\<close>

fun isec :: "'f list \<Rightarrow> ('f \<times> 'f) list \<Rightarrow> 'f list \<Rightarrow> item \<Rightarrow> 'f" where
  "isec rs ab cs (TH i h) = indi (num (rs ! i) div LL = h)" | "isec rs ab cs (TL i l) = indi (num (rs ! i) mod LL = l)"
| "isec rs ab cs (IA q) = fst (ab ! q)" | "isec rs ab cs (IB q) = snd (ab ! q)" | "isec rs ab cs (IC q) = fst (ab ! q) * snd (ab ! q)"
| "isec rs ab cs (CO c) = cs ! c"

definition irow where
  "irow Nt Nq Nc K rs ab cs = (\<lambda>x. up (if itv Nt Nq Nc x then isec rs ab cs x else 0) (K x))"

lemma bind_lossless: "lossless_spmf p \<Longrightarrow> bind_spmf p (\<lambda>_. q) = q" by (simp add: bind_spmf_const lossless_weight_spmfD)

lemma lossless_iid [simp]: "lossless_spmf q \<Longrightarrow> lossless_spmf (iid m q)" by (induction m) simp_all

lemma irow_tab:
  assumes K0: "\<And>x. \<not> itv Nt Nq Nc x \<Longrightarrow> K x = 0" and i: "i < Nt" "rs ! i = r"
  shows "dtab (cr 1) (\<lambda>h. irow Nt Nq Nc K rs ab cs (TH i h)) (\<lambda>l. irow Nt Nq Nc K rs ab cs (TL i l)) = rtab K i r"
proof -
  have a: "irow Nt Nq Nc K rs ab cs (TH i h) = up (indi (num r div LL = h)) (K (TH i h))" if "h \<noteq> 0" for h
    using that hi_lt[of r] i by (auto simp add: irow_def indi_def)
  have b: "irow Nt Nq Nc K rs ab cs (TL i l) = up (indi (num r mod LL = l)) (K (TL i l))" if "l \<noteq> 0" for l
    using that mod_less_divisor[OF LL(1), of "num r"] i by (auto simp add: irow_def indi_def)
  have A: "map (\<lambda>h. smult (of_nat h) (irow Nt Nq Nc K rs ab cs (TH i h))) [1..<NH] = map (\<lambda>h. smult (of_nat h) (up (indi (num r div LL = h)) (K (TH i h)))) [1..<NH]"
    "map (\<lambda>h. irow Nt Nq Nc K rs ab cs (TH i h)) [1..<NH] = map (\<lambda>h. up (indi (num r div LL = h)) (K (TH i h))) [1..<NH]"
    "map (\<lambda>h. smult (of_nat h) (irow Nt Nq Nc K rs ab cs (TL i h))) [1..<LL] = map (\<lambda>h. smult (of_nat h) (up (indi (num r mod LL = h)) (K (TL i h)))) [1..<LL]"
    "map (\<lambda>h. irow Nt Nq Nc K rs ab cs (TL i h)) [1..<LL] = map (\<lambda>h. up (indi (num r mod LL = h)) (K (TL i h))) [1..<LL]"
    using a b by simp_all
  show ?thesis unfolding dtab_def rtab_def Let_def A by (auto simp add: fun_eq_iff a b)
qed

theorem vrun_lrun:
  fixes p :: "('f, 'f poly, 'x) pr"
  assumes K0: "\<And>x. \<not> itv Nt Nq Nc x \<Longrightarrow> K x = 0"
  shows "need p (Nt - length r0) (Nq - length a0) (Nc - length c0) \<Longrightarrow>
    bind_spmf (iid (Nt - length r0) U1) (\<lambda>rs. bind_spmf (iid (Nq - length a0) U2) (\<lambda>ab. bind_spmf (iid (Nc - length c0) U1) (\<lambda>cs.
      return_spmf (vrun Nt Nq Nc adv (irow Nt Nq Nc K (r0 @ rs) (a0 @ ab) (c0 @ cs)) p (length r0) (length a0) (length c0) h))))
    = lrun adv K p (length r0) (length a0) (length c0) h"
proof (induction p arbitrary: r0 a0 c0 h)
  case (Opn Fs k)
  show ?case
  proof (cases "fst (opn adv h Fs)")
    case None
    then show ?thesis by (simp add: bind_lossless)
  next
    case (Some vs)
    have "need (k vs) (Nt - length r0) (Nq - length a0) (Nc - length c0)" using Opn.prems by simp
    from Opn.IH[OF rangeI this] show ?thesis by (simp add: Some)
  qed
next
  case (Tab k)
  then have i: "length r0 < Nt" by simp
  then have S: "Nt - length r0 = Suc (Nt - length (r0 @ [r]))" for r :: 'f by simp
  have nd: "need (k x) (Nt - length (r0 @ [r])) (Nq - length a0) (Nc - length c0)" for x and r :: 'f using Tab.prems by (simp del: split_paired_All)
  have t: "vrun Nt Nq Nc adv (irow Nt Nq Nc K (r0 @ r # rs) (a0 @ ab) (c0 @ cs)) (Tab k) (length r0) (length a0) (length c0) h
      = vrun Nt Nq Nc adv (irow Nt Nq Nc K ((r0 @ [r]) @ rs) (a0 @ ab) (c0 @ cs)) (k (rtab K (length r0) r)) (length (r0 @ [r])) (length a0) (length c0) h" for r rs ab cs
    using i by (simp add: irow_tab[where rs = "r0 @ r # rs" and r = r, OF K0 i])
  show ?case unfolding lrun.simps S[of 0]
    by (simp only: iid.simps bind_spmf_assoc return_bind_spmf t length_append list.size add_Suc_right add_0_right)
       (rule bind_spmf_cong[OF refl], use Tab.IH[OF rangeI nd] in \<open>simp add: bind_map_spmf o_def\<close>)
next
  case (Tri k)
  then have i: "length a0 < Nq" by simp
  then have S: "Nq - length a0 = Suc (Nq - length (a0 @ [r]))" for r :: "'f \<times> 'f" by simp
  have nd: "need (k x) (Nt - length r0) (Nq - length (a0 @ [r])) (Nc - length c0)" for x and r :: "'f \<times> 'f" using Tri.prems by (simp del: split_paired_All)
  have t: "vrun Nt Nq Nc adv (irow Nt Nq Nc K (r0 @ rs) (a0 @ r # ab) (c0 @ cs)) (Tri k) (length r0) (length a0) (length c0) h
      = vrun Nt Nq Nc adv (irow Nt Nq Nc K (r0 @ rs) ((a0 @ [r]) @ ab) (c0 @ cs)) (k (rtri K (length a0) r)) (length r0) (length (a0 @ [r])) (length c0) h" for r rs ab cs
    using i by (simp add: irow_def rtri_def)
  have "bind_spmf (iid (Nt - length r0) U1) (\<lambda>rs. bind_spmf (iid (Nq - length a0) U2) (\<lambda>ab. bind_spmf (iid (Nc - length c0) U1) (\<lambda>cs.
      return_spmf (vrun Nt Nq Nc adv (irow Nt Nq Nc K (r0 @ rs) (a0 @ ab) (c0 @ cs)) (Tri k) (length r0) (length a0) (length c0) h))))
    = bind_spmf (iid (Nt - length r0) U1) (\<lambda>rs. bind_spmf U2 (\<lambda>r. bind_spmf (iid (Nq - length (a0 @ [r])) U2) (\<lambda>ab. bind_spmf (iid (Nc - length c0) U1) (\<lambda>cs.
      return_spmf (vrun Nt Nq Nc adv (irow Nt Nq Nc K (r0 @ rs) ((a0 @ [r]) @ ab) (c0 @ cs)) (k (rtri K (length a0) r)) (length r0) (length (a0 @ [r])) (length c0) h)))))"
    unfolding S[of "(0, 0)"] by (simp only: iid.simps bind_spmf_assoc return_bind_spmf t length_append list.size)
  also have "\<dots> = bind_spmf U2 (\<lambda>r. bind_spmf (iid (Nt - length r0) U1) (\<lambda>rs. bind_spmf (iid (Nq - length (a0 @ [r])) U2) (\<lambda>ab. bind_spmf (iid (Nc - length c0) U1) (\<lambda>cs.
      return_spmf (vrun Nt Nq Nc adv (irow Nt Nq Nc K (r0 @ rs) ((a0 @ [r]) @ ab) (c0 @ cs)) (k (rtri K (length a0) r)) (length r0) (length (a0 @ [r])) (length c0) h)))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf U2 (\<lambda>r. lrun adv K (k (rtri K (length a0) r)) (length r0) (length (a0 @ [r])) (length c0) h)"
    by (rule bind_spmf_cong[OF refl]) (rule Tri.IH[OF rangeI nd])
  finally show ?case by simp
next
  case (Coin k)
  then have i: "length c0 < Nc" by simp
  then have S: "Nc - length c0 = Suc (Nc - length (c0 @ [r]))" for r :: 'f by simp
  have nd: "need (k x) (Nt - length r0) (Nq - length a0) (Nc - length (c0 @ [r]))" for x and r :: 'f using Coin.prems by simp
  have t: "vrun Nt Nq Nc adv (irow Nt Nq Nc K (r0 @ rs) (a0 @ ab) (c0 @ r # cs)) (Coin k) (length r0) (length a0) (length c0) h
      = vrun Nt Nq Nc adv (irow Nt Nq Nc K (r0 @ rs) (a0 @ ab) ((c0 @ [r]) @ cs)) (k (up r (K (CO (length c0))))) (length r0) (length a0) (length (c0 @ [r])) h" for r rs ab cs
    using i by (simp add: irow_def)
  let ?G = "\<lambda>rs ab r. bind_spmf (iid (Nc - length (c0 @ [r])) U1) (\<lambda>cs.
      return_spmf (vrun Nt Nq Nc adv (irow Nt Nq Nc K (r0 @ rs) (a0 @ ab) ((c0 @ [r]) @ cs)) (k (up r (K (CO (length c0))))) (length r0) (length a0) (length (c0 @ [r])) h))"
  have "bind_spmf (iid (Nt - length r0) U1) (\<lambda>rs. bind_spmf (iid (Nq - length a0) U2) (\<lambda>ab. bind_spmf (iid (Nc - length c0) U1) (\<lambda>cs.
      return_spmf (vrun Nt Nq Nc adv (irow Nt Nq Nc K (r0 @ rs) (a0 @ ab) (c0 @ cs)) (Coin k) (length r0) (length a0) (length c0) h))))
    = bind_spmf (iid (Nt - length r0) U1) (\<lambda>rs. bind_spmf (iid (Nq - length a0) U2) (\<lambda>ab. bind_spmf U1 (?G rs ab)))"
    unfolding S[of 0] by (simp only: iid.simps bind_spmf_assoc return_bind_spmf t length_append list.size)
  also have "\<dots> = bind_spmf (iid (Nt - length r0) U1) (\<lambda>rs. bind_spmf U1 (\<lambda>r. bind_spmf (iid (Nq - length a0) U2) (\<lambda>ab. ?G rs ab r)))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf U1 (\<lambda>r. bind_spmf (iid (Nt - length r0) U1) (\<lambda>rs. bind_spmf (iid (Nq - length a0) U2) (\<lambda>ab. ?G rs ab r)))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf U1 (\<lambda>r. lrun adv K (k (up r (K (CO (length c0))))) (length r0) (length a0) (length (c0 @ [r])) h)"
    by (rule bind_spmf_cong[OF refl]) (rule Coin.IH[OF rangeI nd])
  finally show ?case by simp
qed (simp_all add: bind_lossless)

section \<open>The stock is enough\<close>

lemma need_mono: "need p t q c \<Longrightarrow> t \<le> t' \<Longrightarrow> q \<le> q' \<Longrightarrow> need p t' q' c"
proof (induction p arbitrary: t q c t' q')
  case (Tab k)
  have "need (k x) (t' - 1) q' c" for x by (rule Tab.IH[OF rangeI, of _ "t - 1" q]) (use Tab.prems in \<open>simp_all del: split_paired_All\<close>)
  then show ?case using Tab.prems by simp
next
  case (Tri k)
  have "need (k x) t' (q' - 1) c" for x by (rule Tri.IH[OF rangeI, of _ t "q - 1"]) (use Tri.prems in \<open>simp_all del: split_paired_All\<close>)
  then show ?case using Tri.prems by simp
next
  case (Opn Fs k)
  show ?case using Opn.IH[OF rangeI] Opn.prems by (simp, blast)
next
  case (Coin k)
  show ?case using Coin.IH[OF rangeI] Coin.prems by (simp, blast)
qed auto

lemma need_tabs: "m \<le> t \<Longrightarrow> (\<And>ts. length ts = m \<Longrightarrow> need (k ts) (t - m) q c) \<Longrightarrow> need (tabs m k) t q c"
  by (induction m arbitrary: t k) auto
lemma need_tris: "m \<le> q \<Longrightarrow> (\<And>ts. length ts = m \<Longrightarrow> need (k ts) t (q - m) c) \<Longrightarrow> need (tris m k) t q c"
  by (induction m arbitrary: q k) auto
lemma need_coins: "m \<le> c \<Longrightarrow> (\<And>ts. length ts = m \<Longrightarrow> need (k ts) t q (c - m)) \<Longrightarrow> need (coins m k) t q c"
  by (induction m arbitrary: c k) auto

lemma need_prods: "length xys \<le> q \<Longrightarrow> (\<And>rs vs. need (k rs vs) t (q - length xys) c) \<Longrightarrow> need (prods xys ext k) t q c"
  unfolding prods_def by (rule need_tris) simp_all

lemma length_wants: "length (wants bs) \<le> length bs"
proof (induction bs)
  case (Cons b bs)
  then show ?case by (cases b; cases "snd b") auto
qed simp

lemma need_gts:
  assumes "length xs \<le> t" "2 * length xs \<le> q" "\<And>rs. need (k rs) (t - length xs) (q - 2 * length xs) c"
  shows "need (gts b xs k) t q c"
  unfolding gts_def
proof (rule need_tabs[OF assms(1)], unfold need.simps, rule allI)
  fix ts :: "('f poly \<times> (nat \<Rightarrow> 'f poly) \<times> (nat \<Rightarrow> 'f poly)) list" and vs :: "'f list"
  assume l: "length ts = length xs"
  have w: "length (wants (bels cr b ts vs)) \<le> 2 * length xs"
    by (rule order_trans[OF length_wants]) (simp add: bels_def l)
  show "need (prods (wants (bels cr b ts vs)) [] (\<lambda>rs _. k (signs cr b vs (fill (bels cr b ts vs) rs)))) (t - length xs) q c"
    by (rule need_prods, use w assms(2) in linarith, rule need_mono[OF assms(3)]) (use w in simp_all)
qed

end

context rounds
begin

definition cnt :: "nat list \<Rightarrow> nat" where "cnt ss = (\<Sum>s\<leftarrow>ss. 2 ^ s - 1)"

text \<open>\<open>Config::comparisons\<close> and \<open>Config::triples\<close>: the search, the clamp of the 2 B residuals, two
  products for each table lookup, one for each order's side, and the certificate's.\<close>

definition comps :: "nat \<Rightarrow> nat" where "comps B = (\<Sum>w\<leftarrow>wz. cnt (stp w)) + ccmp (2 * B)"
definition trips :: "nat \<Rightarrow> nat" where "trips B = 2 * comps B + (B + cmul (2 * B)) + (if bit then B else 0)"

lemma need_steps:
  "cnt ss \<le> t \<Longrightarrow> 2 * cnt ss \<le> q \<Longrightarrow> (\<And>d. need (k d) (t - cnt ss) (q - 2 * cnt ss) c) \<Longrightarrow> need (rsteps b ex ss lo k) t q c"
proof (induction ss arbitrary: lo t q)
  case Nil
  then show ?case by (simp add: cnt_def)
next
  case (Cons s ss)
  have c: "cnt (s # ss) = 2 ^ s - 1 + cnt ss" by (simp add: cnt_def)
  have l: "length (map ex (tests s (2 ^ sum_list ss) lo)) = 2 ^ s - 1" by (simp add: tests_def)
  show ?case unfolding rsteps.simps
  proof (rule need_gts, unfold l need.simps)
    show "\<forall>vs. need (if serr vs then Fail else rsteps b ex ss (lo + above (map (\<lambda>x. x = 1) vs) * 2 ^ sum_list ss) k) (t - (2 ^ s - 1)) (q - 2 * (2 ^ s - 1)) c"
    proof
      fix vs :: "'f list"
      have "need (rsteps b ex ss (lo + above (map (\<lambda>x. x = 1) vs) * 2 ^ sum_list ss) k) (t - (2 ^ s - 1)) (q - 2 * (2 ^ s - 1)) c"
      proof (rule Cons.IH)
        show "need (k d) (t - (2 ^ s - 1) - cnt ss) (q - 2 * (2 ^ s - 1) - 2 * cnt ss) c" for d
          using Cons.prems(3)[of d] unfolding c by (simp only: diff_diff_left add_mult_distrib2)
      qed (use Cons.prems(1,2) c in linarith)+
      then show "need (if serr vs then Fail else rsteps b ex ss (lo + above (map (\<lambda>x. x = 1) vs) * 2 ^ sum_list ss) k) (t - (2 ^ s - 1)) (q - 2 * (2 ^ s - 1)) c" by simp
    qed
  qed (use Cons.prems(1,2) c in linarith)+
qed

lemma need_srch:
  "(\<Sum>w\<leftarrow>ws. cnt (stp w)) \<le> t \<Longrightarrow> 2 * (\<Sum>w\<leftarrow>ws. cnt (stp w)) \<le> q \<Longrightarrow>
   (\<And>p aa st su. need (k p aa st su) (t - (\<Sum>w\<leftarrow>ws. cnt (stp w))) (q - 2 * (\<Sum>w\<leftarrow>ws. cnt (stp w))) c) \<Longrightarrow>
   need (rsrch B pl ws j pre aa st su k) t q c"
proof (induction ws arbitrary: j pre aa st su t q)
  case Nil
  then show ?case by simp
next
  case (Cons w ws)
  let ?S = "\<Sum>w\<leftarrow>ws. cnt (stp w)"
  have S: "(\<Sum>w\<leftarrow>w # ws. cnt (stp w)) = cnt (stp w) + ?S" by simp
  have "need (rsteps (bd B) (rowf B pl w j x st (su' pl j x su)) (stp w) 0 (\<lambda>d.
       rsrch B pl ws (Suc j) (pre * 2 ^ w + d) (\<lambda>o1. gg pl j x o1 d) (st' pl w j x st d) (su' pl j x su) k)) t q c" for x
  proof (rule need_steps)
    show "need (rsrch B pl ws (Suc j) (pre * 2 ^ w + d) (\<lambda>o1. gg pl j x o1 d) (st' pl w j x st d) (su' pl j x su) k) (t - cnt (stp w)) (q - 2 * cnt (stp w)) c" for d
    proof (rule Cons.IH)
      show "need (k p aa st su) (t - cnt (stp w) - ?S) (q - 2 * cnt (stp w) - 2 * ?S) c" for p aa st su
        using Cons.prems(3)[of p aa st su] unfolding S by (simp only: diff_diff_left add_mult_distrib2)
    qed (use Cons.prems(1,2) S in linarith)+
  qed (use Cons.prems(1,2) S in linarith)+
  then show ?case by (simp add: rreach_def)
qed

lemma need_clamp:
  assumes "ccmp (2 * B) \<le> t" "2 * ccmp (2 * B) + (B + cmul (2 * B)) \<le> q"
    and k: "\<And>x. need (k x) (t - ccmp (2 * B)) (q - (2 * ccmp (2 * B) + (B + cmul (2 * B)))) c"
  shows "need (rclamp B sel aa st su k) t q c"
proof -
  let ?s = "csz (2 * B)" and ?c = "cct (2 * B)"
  have s: "0 < ?s" by (rule csz_pos)
  have a: "ccmp (2 * B) = ?c + (?s - 1)" using s by (simp add: ccmp_def)
  have b: "cmul (2 * B) = 2 * B + length (clst (2 * B))" by (simp add: cmul_def clst_len)
  have t: "t - ?c - (?s - 1) = t - ccmp (2 * B)" unfolding a by simp
  have q: "q - B - 2 * ?c - 2 * B - 2 * (?s - 1) - length (clst (2 * B)) = q - (2 * ccmp (2 * B) + (B + cmul (2 * B)))"
    unfolding a b by simp
  have q1: "2 * ?c + 2 * (?s - 1) + B + 2 * B + length (clst (2 * B)) \<le> q" using assms(2) unfolding a b by simp
  have t1: "?c + (?s - 1) \<le> t" using assms(1) unfolding a .
  show ?thesis unfolding rclamp_def
  proof (rule need_prods, unfold length_map length_upt diff_zero)
    show "B \<le> q" using assms(2) by linarith
    show "need (gts (bd B) (map (\<lambda>j. rrow B aa st su sl (j * ?s)) [0..<?c]) (\<lambda>us.
        prods (map (\<lambda>i. (erow (2 * B) us (i div ?s), rrow B aa st su sl i)) [0..<2 * B]) [] (\<lambda>pk _.
        gts (bd B) (map (brow (2 * B) pk) [1..<?s]) (\<lambda>vs.
        prods (map (cfac (2 * B) (rrow B aa st su sl) us pk vs) (clst (2 * B))) [] (\<lambda>ts _. k (frow B st pk ts)))))) t (q - B) c" for sl
    proof (rule need_gts, unfold length_map length_upt diff_zero)
      show "?c \<le> t" "2 * ?c \<le> q - B" using q1 t1 by linarith+
      show "need (prods (map (\<lambda>i. (erow (2 * B) us (i div ?s), rrow B aa st su sl i)) [0..<2 * B]) [] (\<lambda>pk _.
          gts (bd B) (map (brow (2 * B) pk) [1..<?s]) (\<lambda>vs.
          prods (map (cfac (2 * B) (rrow B aa st su sl) us pk vs) (clst (2 * B))) [] (\<lambda>ts _. k (frow B st pk ts))))) (t - ?c) (q - B - 2 * ?c) c" for us
      proof (rule need_prods, unfold length_map length_upt diff_zero)
        show "2 * B \<le> q - B - 2 * ?c" using q1 by linarith
        show "need (gts (bd B) (map (brow (2 * B) pk) [1..<?s]) (\<lambda>vs.
            prods (map (cfac (2 * B) (rrow B aa st su sl) us pk vs) (clst (2 * B))) [] (\<lambda>ts _. k (frow B st pk ts)))) (t - ?c) (q - B - 2 * ?c - 2 * B) c" for pk
        proof (rule need_gts, unfold length_map length_upt)
          show "?s - 1 \<le> t - ?c" "2 * (?s - 1) \<le> q - B - 2 * ?c - 2 * B" using q1 t1 by linarith+
          show "need (prods (map (cfac (2 * B) (rrow B aa st su sl) us pk vs) (clst (2 * B))) [] (\<lambda>ts _. k (frow B st pk ts)))
              (t - ?c - (?s - 1)) (q - B - 2 * ?c - 2 * B - 2 * (?s - 1)) c" for vs
          proof (rule need_prods, unfold length_map)
            show "length (clst (2 * B)) \<le> q - B - 2 * ?c - 2 * B - 2 * (?s - 1)" using q1 by linarith
            show "need (k (frow B st pk ts)) (t - ?c - (?s - 1)) (q - B - 2 * ?c - 2 * B - 2 * (?s - 1) - length (clst (2 * B))) c" for ts
              unfolding t q by (rule k)
          qed
        qed
      qed
    qed
  qed
qed

theorem stock_suffices:
  assumes B: "B \<le> Tn"
  shows "need (rclr B pl) (comps Tn) (trips Tn) nc"
  unfolding rclr_def
proof (rule need_srch)
  let ?S = "\<Sum>w\<leftarrow>wz. cnt (stp w)"
  have fin: "need (rfin B pl p v) t q c" for p v t q c by (simp add: rfin_def)
  have m: "ccmp (2 * B) \<le> ccmp (2 * Tn)" "cmul (2 * B) \<le> cmul (2 * Tn)" using B by (simp_all add: ccmp_mono cmul_mono)
  show "?S \<le> comps Tn" by (simp add: comps_def)
  show "2 * ?S \<le> trips Tn" by (simp add: trips_def comps_def)
  have t: "comps Tn - ?S = ccmp (2 * Tn)"
    "trips Tn - 2 * ?S = 2 * ccmp (2 * Tn) + (Tn + cmul (2 * Tn)) + (if bit then Tn else 0)"
    unfolding trips_def comps_def by simp_all
  show "need (rfill B pl p aa st su) (comps Tn - ?S) (trips Tn - 2 * ?S) nc" for p aa st su
    unfolding rfill_def t
  proof (rule need_clamp)
    show "ccmp (2 * B) \<le> ccmp (2 * Tn)" by (rule m)
    show "2 * ccmp (2 * B) + (B + cmul (2 * B)) \<le> 2 * ccmp (2 * Tn) + (Tn + cmul (2 * Tn)) + (if bit then Tn else 0)"
      using m B by linarith
    fix x
    let ?t = "ccmp (2 * Tn) - ccmp (2 * B)"
    let ?q = "2 * ccmp (2 * Tn) + (Tn + cmul (2 * Tn)) + (if bit then Tn else 0) - (2 * ccmp (2 * B) + (B + cmul (2 * B)))"
    show "need (if \<not> bit then rfin B pl p x else coins nc (\<lambda>co. prods (arg B st aa x) co (\<lambda>tm cv.
        Opn (map (\<lambda>l. acc B (wts cv l) x su tm) [0..<nl]) (\<lambda>ce. if \<forall>y\<in>set ce. y = 0 then rfin B pl p x else Fail)))) ?t ?q nc"
    proof (cases bit)
      case False
      then show ?thesis by (simp add: fin)
    next
      case True
      then have nn: "\<not> \<not> bit" by blast
      have b: "B \<le> ?q" using True m B by simp
      show ?thesis unfolding if_not_P[OF nn]
      proof (rule need_coins)
        show "need (prods (arg B st aa x) co (\<lambda>tm cv. Opn (map (\<lambda>l. acc B (wts cv l) x su tm) [0..<nl])
            (\<lambda>ce. if \<forall>y\<in>set ce. y = 0 then rfin B pl p x else Fail))) ?t ?q (nc - nc)" for co
        proof (rule need_prods)
          show "length (arg B st aa x) \<le> ?q" using b by (simp only: arg_def length_map length_upt diff_zero)
          show "need (Opn (map (\<lambda>l. acc B (wts cv l) x su tm) [0..<nl]) (\<lambda>ce. if \<forall>y\<in>set ce. y = 0 then rfin B pl p x else Fail)) t q c" for tm cv t q c
            unfolding need.simps
          proof
            show "need (if \<forall>y\<in>set vs. y = 0 then rfin B pl p x else Fail) t q c" for vs :: "'f list"
            proof (cases "\<forall>y\<in>set vs. y = 0")
              case True
              show ?thesis unfolding if_P[OF True] by (rule fin)
            next
              case False
              show ?thesis unfolding if_not_P[OF False] by simp
            qed
          qed
        qed
      qed simp
    qed
  qed
qed

end

end
