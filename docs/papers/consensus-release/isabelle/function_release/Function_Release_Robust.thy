theory Function_Release_Robust
  imports Function_Release_Clearing
begin

text \<open>
  Openings against validators that deviate (pqtr research/function-release-rs, lib.rs:
  \<open>open_round\<close>, \<open>close\<close>; field.rs: \<open>Code::decode\<close>). A row is a polynomial of degree at most f;
  validator j holds its value at \<open>pt j\<close>, the secret is its value at 0. In a round the honest
  validators post their shares of some rows. The adversary sees every honest post of the round
  before it chooses what the at most f corrupted validators post, and which honest posts have
  arrived when the round is read. An opening counts once 2f + 1 of the posts present agree with
  one polynomial of degree at most f.

  A program is what the validators run: it gets prepared items (a comparison table, a triple, a
  coin), computes on rows, and opens rows. It never sees a secret. The same type of program
  serves the simulator, which draws uniform values (\<open>Rnd\<close>) and gets of a prepared item only
  the part that does not depend on its secret (\<open>STab\<close>, \<open>STri\<close>, \<open>SCoin\<close>).

  The secret-free part of a row: \<open>L0\<close> is 1 at 0 and vanishes at the corrupted points. A row
  with secret s is K + s L0 for a sharing K of zero with the same corrupted shares, and a
  uniform sharing of s is a uniform sharing of zero plus s L0 (\<open>dealt_shift\<close>).
\<close>

type_synonym 'f amsg = "nat set \<times> (nat \<Rightarrow> nat \<Rightarrow> 'f option)"
type_synonym 'f hist = "('f list list \<times> 'f amsg) list"
type_synonym 'f adv = "'f hist \<Rightarrow> 'f list list \<Rightarrow> 'f amsg"

datatype 'x res = Fin 'x | Stall | Bad

text \<open>Rows are of type 'r. A table is the mask's row and the rows of its two digits; then a
  triple and a coin.\<close>

datatype ('f, 'r, 'x) pr = Ret 'x | Fail
  | Opn "'r list" "'f list \<Rightarrow> ('f, 'r, 'x) pr"
  | Tab "'r \<times> (nat \<Rightarrow> 'r) \<times> (nat \<Rightarrow> 'r) \<Rightarrow> ('f, 'r, 'x) pr"
  | Tri "'r \<times> 'r \<times> 'r \<Rightarrow> ('f, 'r, 'x) pr"
  | Coin "'r \<Rightarrow> ('f, 'r, 'x) pr"
  | STab "'r \<times> (nat \<Rightarrow> 'r) \<times> (nat \<Rightarrow> 'r) \<Rightarrow> ('f, 'r, 'x) pr"
  | STri "'r \<times> 'r \<times> 'r \<Rightarrow> ('f, 'r, 'x) pr"
  | SCoin "'r \<Rightarrow> ('f, 'r, 'x) pr"
  | Rnd "'f \<Rightarrow> ('f, 'r, 'x) pr"

lemma agree_eq:
  fixes F G :: "'f::field poly"
  assumes "inj_on pt S" "finite S" "f < card S" "degree F \<le> f" "degree G \<le> f"
    "\<And>j. j \<in> S \<Longrightarrow> poly F (pt j) = poly G (pt j)"
  shows "F = G"
proof (rule ccontr)
  assume ne: "F \<noteq> G"
  then have nz: "F - G \<noteq> 0" by simp
  have "pt ` S \<subseteq> {x. poly (F - G) x = 0}" using assms(6) by auto
  then have "card (pt ` S) \<le> card {x. poly (F - G) x = 0}" by (rule card_mono[OF poly_roots_finite[OF nz]])
  also have "\<dots> \<le> degree (F - G)" by (rule poly_roots_degree[OF nz])
  also have "\<dots> \<le> f" using assms(4,5) by (rule degree_diff_le)
  finally show False using assms(3) by (simp add: card_image[OF assms(1)])
qed

locale robust =
  fixes pt :: "nat \<Rightarrow> 'f::{field,finite}" and n f :: nat and C :: "nat set"
  assumes pt_inj: "inj_on pt {..<n}" and pt_nz: "j < n \<Longrightarrow> pt j \<noteq> 0"
    and nf: "3 * f + 1 \<le> n" and C: "C \<subseteq> {..<n}" "card C \<le> f"
begin

lemma finC: "finite C" using C(1) finite_subset by blast

section \<open>Decoding\<close>

definition agr :: "(nat \<Rightarrow> 'f option) \<Rightarrow> 'f poly \<Rightarrow> nat set" where
  "agr b G = {j. j < n \<and> b j = Some (poly G (pt j))}"

definition decp :: "(nat \<Rightarrow> 'f option) \<Rightarrow> 'f poly \<Rightarrow> bool" where
  "decp b G \<longleftrightarrow> degree G \<le> f \<and> 2 * f + 1 \<le> card (agr b G)"

definition dec :: "(nat \<Rightarrow> 'f option) \<Rightarrow> 'f option" where
  "dec b = (if \<exists>G. decp b G then Some (poly (SOME G. decp b G) 0) else None)"

text \<open>A board on which every honest post is the share of F, or missing.\<close>

definition honest :: "'f poly \<Rightarrow> (nat \<Rightarrow> 'f option) \<Rightarrow> bool" where
  "honest F b \<longleftrightarrow> (\<forall>j<n. j \<notin> C \<longrightarrow> b j = None \<or> b j = Some (poly F (pt j)))"

text \<open>PROOF.md, Lemma 3: at any time, whatever the corrupted validators posted and whichever
  honest posts are missing, only the row's own polynomial can be decoded.\<close>

theorem decoded_right:
  assumes F: "degree F \<le> f" and h: "honest F b" and G: "decp b G"
  shows "G = F"
proof -
  let ?S = "agr b G - C"
  have fin: "finite (agr b G)" by (simp add: agr_def)
  have "card (agr b G) \<le> card ?S + card C" using card_Un_le[of ?S C] card_mono[of "?S \<union> C" "agr b G"] fin finC by force
  then have c: "f < card ?S" using G C(2) by (simp add: decp_def)
  have sub: "?S \<subseteq> {..<n}" by (auto simp add: agr_def)
  show ?thesis
  proof (rule sym, rule agree_eq[OF inj_on_subset[OF pt_inj sub] _ c F])
    show "degree G \<le> f" using G by (simp add: decp_def)
    show "poly F (pt j) = poly G (pt j)" if "j \<in> ?S" for j
      using that h by (auto simp add: agr_def honest_def)
  qed (use fin in simp)
qed

lemma dec_cases:
  assumes F: "degree F \<le> f" and h: "honest F b"
  shows "dec b = (if 2 * f + 1 \<le> card (agr b F) then Some (poly F 0) else None)"
proof (cases "\<exists>G. decp b G")
  case True
  then have s: "decp b (SOME G. decp b G)" by (rule someI_ex)
  then have e: "(SOME G. decp b G) = F" by (rule decoded_right[OF F h])
  from s have "decp b F" by (simp only: e)
  then have "2 * f + 1 \<le> card (agr b F)" by (simp only: decp_def)
  then show ?thesis unfolding dec_def e if_P[OF True] by simp
next
  case False
  then have "\<not> decp b F" by blast
  then show ?thesis using False F by (simp add: dec_def decp_def)
qed

corollary dec_value: "degree F \<le> f \<Longrightarrow> honest F b \<Longrightarrow> dec b = Some v \<Longrightarrow> v = poly F 0"
  by (simp add: dec_cases split: if_splits)

text \<open>Once 2f + 1 honest posts are there, the opening decodes.\<close>

corollary dec_live:
  assumes F: "degree F \<le> f" and h: "honest F b" and H: "H \<subseteq> {..<n} - C" "2 * f + 1 \<le> card H" "\<And>j. j \<in> H \<Longrightarrow> b j \<noteq> None"
  shows "dec b = Some (poly F 0)"
proof -
  have "H \<subseteq> agr b F" using H(1,3) h by (fastforce simp add: agr_def honest_def)
  then have "card H \<le> card (agr b F)" by (rule card_mono[rotated]) (simp add: agr_def)
  then show ?thesis using H(2) by (simp add: dec_cases[OF F h])
qed

section \<open>The secret-free part of a row\<close>

definition L0 :: "'f poly" where "L0 = (\<Prod>c\<in>C. [:1, - inverse (pt c):])"

lemma L0_0 [simp]: "poly L0 0 = 1" by (simp add: L0_def poly_prod)

lemma L0_C: "c \<in> C \<Longrightarrow> poly L0 (pt c) = 0"
proof -
  assume c: "c \<in> C"
  then have "pt c \<noteq> 0" using C(1) pt_nz by auto
  then have "poly [:1, - inverse (pt c):] (pt c) = 0" by simp
  then show ?thesis unfolding L0_def poly_prod using c finC by (meson prod_zero_iff)
qed

lemma L0_deg: "degree L0 \<le> f"
proof -
  have "degree L0 \<le> (\<Sum>c\<in>C. degree [:1, - inverse (pt c):])" unfolding L0_def by (rule degree_prod_sum_le[OF finC, unfolded o_def])
  also have "\<dots> \<le> (\<Sum>c\<in>C. 1)" by (rule sum_mono) simp
  finally show ?thesis using C(2) by simp
qed

text \<open>\<open>up s K\<close>: the row with secret s whose secret-free part is K. \<open>zr K\<close>: K is a sharing of zero.\<close>

definition up :: "'f \<Rightarrow> 'f poly \<Rightarrow> 'f poly" where "up s K = K + smult s L0"
definition zr :: "'f poly \<Rightarrow> bool" where "zr K \<longleftrightarrow> degree K \<le> f \<and> poly K 0 = 0"
definition cr :: "'f \<Rightarrow> 'f poly" where "cr c = [:c:]"
definition cz :: "'f \<Rightarrow> 'f poly" where "cz c = [:c:] - smult c L0"

lemma up_0: "zr K \<Longrightarrow> poly (up s K) 0 = s" by (simp add: up_def zr_def)
lemma up_C: "c \<in> C \<Longrightarrow> poly (up s K) (pt c) = poly K (pt c)" by (simp add: up_def L0_C)
lemma up_deg: "zr K \<Longrightarrow> degree (up s K) \<le> f"
  unfolding up_def zr_def by (intro degree_add_le) (simp_all add: L0_deg)
lemma up_add: "up s K + up s' K' = up (s + s') (K + K')" by (simp add: up_def smult_add_left)
lemma up_diff: "up s K - up s' K' = up (s - s') (K - K')" by (simp add: up_def smult_diff_left)
lemma up_smult: "smult c (up s K) = up (c * s) (smult c K)" by (simp add: up_def smult_add_right)
lemma up_cr: "cr c = up c (cz c)" by (simp add: up_def cr_def cz_def)
lemma up_zero: "0 = up 0 0" by (simp add: up_def)
lemma up_sum: "(\<Sum>x\<leftarrow>xs. up (s x) (K x)) = up (\<Sum>x\<leftarrow>xs. s x) (\<Sum>x\<leftarrow>xs. K x)"
  by (induction xs) (simp_all add: up_add up_zero[symmetric])

lemma zr_0 [simp]: "zr 0" by (simp add: zr_def)
lemma zr_add: "zr K \<Longrightarrow> zr K' \<Longrightarrow> zr (K + K')" by (simp add: zr_def degree_add_le)
lemma zr_diff: "zr K \<Longrightarrow> zr K' \<Longrightarrow> zr (K - K')" by (simp add: zr_def degree_diff_le)
lemma zr_smult: "zr K \<Longrightarrow> zr (smult c K)" by (auto simp add: zr_def intro: order_trans[OF degree_smult_le])
lemma zr_cz: "zr (cz c)"
  unfolding zr_def cz_def by (auto intro!: degree_diff_le order_trans[OF degree_smult_le L0_deg])
lemma zr_sum: "(\<And>x. x \<in> set xs \<Longrightarrow> zr (K x)) \<Longrightarrow> zr (\<Sum>x\<leftarrow>xs. K x)"
  by (induction xs) (simp_all add: zr_add)

lemmas zrs = zr_0 zr_add zr_diff zr_smult zr_cz zr_sum

text \<open>What the ideal preprocessing deals for a secret s and corrupted shares \<open>\<kappa>\<close>: a uniform
  row among those with this secret and these shares.\<close>

definition shs :: "(nat \<Rightarrow> 'f) \<Rightarrow> 'f \<Rightarrow> 'f poly set" where
  "shs \<kappa> s = {F. degree F \<le> f \<and> poly F 0 = s \<and> (\<forall>c\<in>C. poly F (pt c) = \<kappa> c)}"

lemma up_shs: "bij_betw (up s) (shs \<kappa> 0) (shs \<kappa> s)"
proof (rule bij_betw_byWitness[where f' = "\<lambda>F. F - smult s L0"])
  show "up s ` shs \<kappa> 0 \<subseteq> shs \<kappa> s"
    using up_deg up_0 up_C by (fastforce simp add: shs_def zr_def)
  show "(\<lambda>F. F - smult s L0) ` shs \<kappa> s \<subseteq> shs \<kappa> 0"
    using L0_C by (auto simp add: shs_def intro!: degree_diff_le order_trans[OF degree_smult_le L0_deg])
qed (simp_all add: up_def)

lemma dealt_shift: "spmf_of_set (shs \<kappa> s) = map_spmf (up s) (spmf_of_set (shs \<kappa> 0))"
  using up_shs[of s \<kappa>] by (simp add: map_spmf_of_set_inj_on bij_betw_def)

section \<open>A round\<close>

definition board :: "'f amsg \<Rightarrow> nat \<Rightarrow> 'f poly \<Rightarrow> nat \<Rightarrow> 'f option" where
  "board m i F j = (if j < n then if j \<in> C then snd m i j else if j \<in> fst m then Some (poly F (pt j)) else None else None)"

definition posts :: "'f poly list \<Rightarrow> 'f list list" where
  "posts Fs = map (\<lambda>F. map (\<lambda>j. poly F (pt j)) [0..<n]) Fs"

definition opn :: "'f adv \<Rightarrow> 'f hist \<Rightarrow> 'f poly list \<Rightarrow> 'f list option \<times> 'f hist" where
  "opn adv h Fs = (let m = adv h (posts Fs); ds = map (\<lambda>i. dec (board m i (Fs ! i))) [0..<length Fs]
     in (if None \<in> set ds then None else Some (map the ds), h @ [(posts Fs, m)]))"

lemma honest_board: "honest F (board m i F)" by (simp add: honest_def board_def)

definition okr :: "'f adv \<Rightarrow> 'f hist \<Rightarrow> 'f poly list \<Rightarrow> bool" where
  "okr adv h Fs = (\<forall>i<length Fs. 2 * f + 1 \<le> card (agr (board (adv h (posts Fs)) i (Fs ! i)) (Fs ! i)))"

text \<open>Whatever the adversary posts and delays, a round that is read gives the secrets.\<close>

theorem opn_val:
  assumes "\<And>F. F \<in> set Fs \<Longrightarrow> degree F \<le> f"
  shows "opn adv h Fs = (if okr adv h Fs then Some (map (\<lambda>F. poly F 0) Fs) else None, h @ [(posts Fs, adv h (posts Fs))])"
proof -
  let ?m = "adv h (posts Fs)"
  have d: "dec (board ?m i (Fs ! i)) = (if 2 * f + 1 \<le> card (agr (board ?m i (Fs ! i)) (Fs ! i)) then Some (poly (Fs ! i) 0) else None)"
    if "i < length Fs" for i by (rule dec_cases[OF assms honest_board]) (use that in simp)
  have a: "map (\<lambda>i. dec (board ?m i (Fs ! i))) [0..<length Fs]
      = map (\<lambda>i. if 2 * f + 1 \<le> card (agr (board ?m i (Fs ! i)) (Fs ! i)) then Some (poly (Fs ! i) 0) else None) [0..<length Fs]"
    by (rule map_cong[OF refl]) (simp add: d)
  have b: "map (\<lambda>F. poly F 0) Fs = map (\<lambda>i. poly (Fs ! i) 0) [0..<length Fs]"
    by (rule nth_equalityI) simp_all
  show ?thesis
  proof (cases "okr adv h Fs")
    case True
    then have "map (\<lambda>i. dec (board ?m i (Fs ! i))) [0..<length Fs] = map (\<lambda>i. Some (poly (Fs ! i) 0)) [0..<length Fs]"
      unfolding a okr_def by (intro map_cong[OF refl]) simp
    then show ?thesis using True by (simp add: opn_def Let_def b image_iff o_def)
  next
    case False
    then have "None \<in> set (map (\<lambda>i. dec (board ?m i (Fs ! i))) [0..<length Fs])"
      unfolding a okr_def by (auto simp add: image_iff)
    then show ?thesis using False by (simp add: opn_def Let_def)
  qed
qed

text \<open>Enough honest posts in time.\<close>

definition timely :: "'f adv \<Rightarrow> bool" where
  "timely adv \<longleftrightarrow> (\<forall>h ps. 2 * f + 1 \<le> card (fst (adv h ps) \<inter> ({..<n} - C)))"

lemma timely_okr: "timely adv \<Longrightarrow> okr adv h Fs"
proof (unfold okr_def, intro allI impI)
  fix i assume t: "timely adv" and "i < length Fs"
  let ?m = "adv h (posts Fs)"
  have "fst ?m \<inter> ({..<n} - C) \<subseteq> agr (board ?m i (Fs ! i)) (Fs ! i)" by (auto simp add: agr_def board_def)
  then have "card (fst ?m \<inter> ({..<n} - C)) \<le> card (agr (board ?m i (Fs ! i)) (Fs ! i))"
    by (rule card_mono[rotated]) (simp add: agr_def)
  moreover have "2 * f + 1 \<le> card (fst ?m \<inter> ({..<n} - C))" using t unfolding timely_def by blast
  ultimately show "2 * f + 1 \<le> card (agr (board ?m i (Fs ! i)) (Fs ! i))" by linarith
qed

end

end
