theory Function_Release_Compare
  imports Function_Release_Gadgets
begin

text \<open>
  The comparison against validators that deviate: with inputs of size at most the bound, the
  validators' \<open>gts\<close> and the simulator's \<open>sgts\<close> have the same distribution, and what the validators
  hold after it is, for each input z, a row with secret 1 if z is positive and 0 if not
  (\<open>gts_sim\<close>).
\<close>

context gadgets
begin

lemma num_of_int: "int (num (of_int y)) = y mod int P"
proof -
  have P: "0 < P" using num_lt[of 0] by simp
  have "(of_int y :: 'f) = of_int (y div int P * int P + y mod int P)" by simp
  also have "\<dots> = of_int (y mod int P)" unfolding of_int_add of_int_mult by (simp add: P0)
  finally have e: "(of_int y :: 'f) = of_nat (nat (y mod int P))" using P by (simp add: of_nat_nat)
  have "num (of_int y) = nat (y mod int P)"
    by (rule num_inj) (use P in \<open>simp_all add: num_lt num_id e nat_less_iff\<close>)
  then show ?thesis using P by simp
qed

lemma thr_le: "thr b v i \<le> P" using num_lt[of "v - 1"] num_lt[of "v - of_int b"] by (simp add: thr_def)

lemma sign_bits:
  assumes z: "\<bar>z\<bar> \<le> b" and b: "1 \<le> b" "2 * b + 1 \<le> int P" and c: "c = of_int z + r"
  shows "indi (num r < thr b c 0) - indi (num r < thr b c 1) + indi (thr b c 0 \<le> thr b c 1) = indi (0 < z)"
proof -
  let ?R = "int (num r)"
  have r: "r = of_int ?R" by (simp add: num_id)
  have a: "c - 1 = of_int (z + ?R - 1)" "c - of_int b = of_int (z + ?R - b)"
    by (simp_all add: num_id c)
  have h: "int (thr b c 0) = (z + ?R - 1) mod int P + 1" and l: "int (thr b c 1) = (z + ?R - b) mod int P"
    by (simp_all only: thr_def a if_True of_nat_add num_of_int of_nat_1 simp_thms one_neq_zero if_False)
  have "(if ?R < int (thr b c 0) then 1 else 0) - (if ?R < int (thr b c 1) then 1 else 0)
       + (if int (thr b c 0) \<le> int (thr b c 1) then 1 else 0) = (if 0 < z then 1 else (0 :: int))"
    unfolding h l by (rule cyclic_sign) (use z b num_lt[of r] in simp_all)
  from arg_cong[OF this, of "of_int :: int \<Rightarrow> 'f"] show ?thesis unfolding indi_def by (simp split: if_splits)
qed

section \<open>One table lookup\<close>

text \<open>\<open>brel s b k\<close>: the pair b = (row, factors of a product still to be made) of the validators
  and the simulator's pair k stand for the same secret s.\<close>

inductive brel :: "'f \<Rightarrow> 'f poly \<times> ('f poly \<times> 'f poly) option \<Rightarrow> 'f poly \<times> ('f poly \<times> 'f poly) option \<Rightarrow> bool" where
  "zr B \<Longrightarrow> brel s (up s B, None) (B, None)"
| "zr B \<Longrightarrow> zr X \<Longrightarrow> zr Y \<Longrightarrow> s = b1 + x * y \<Longrightarrow> brel s (up b1 B, Some (up x X, up y Y)) (B, Some (X, Y))"

lemma indi_and: "indi a * indi b = indi (a \<and> b)" by (simp add: indi_def)

lemma bel_rel:
  assumes K: "wfK K" and a: "a \<le> P"
  shows "brel (indi (num r < a)) (bel cr (rtab K i r) a) (bel cz (ktab K i) a)"
proof -
  let ?R = "num r"
  consider "a = 0" | "a = P" "a \<noteq> 0" | "0 < a" "a < P" using a by linarith
  then show ?thesis
  proof cases
    case 1
    then show ?thesis using brel.intros(1)[OF zr_cz, of 0 0] by (simp add: bel_def up_cr[symmetric] indi_def)
  next
    case 2
    then show ?thesis using brel.intros(1)[OF zr_cz, of 1 1] num_lt[of r] by (simp add: bel_def up_cr[symmetric] indi_def)
  next
    case 3
    have "a < NH * LL" using 3 LL(2) by linarith
    then have ah: "a div LL < NH" by (rule less_mult_imp_div_less)
    let ?t = "ktab K i"
    let ?B = "\<Sum>h\<leftarrow>[0..<a div LL]. fst (snd ?t) h" and ?X = "fst (snd ?t) (a div LL)" and ?Y = "\<Sum>l\<leftarrow>[0..<a mod LL]. snd (snd ?t) l"
    have B: "(\<Sum>h\<leftarrow>[0..<a div LL]. fst (snd (rtab K i r)) h) = up (indi (?R div LL < a div LL)) ?B"
    proof -
      have e: "map (fst (snd (rtab K i r))) [0..<a div LL] = map (\<lambda>h. up (indi (?R div LL = h)) (fst (snd ?t) h)) [0..<a div LL]"
        by (rule map_cong[OF refl]) (use ah in \<open>simp add: rtab_up\<close>)
      show ?thesis unfolding e up_sum sum_indi[OF distinct_upt] by simp
    qed
    have Y: "(\<Sum>l\<leftarrow>[0..<a mod LL]. snd (snd (rtab K i r)) l) = up (indi (?R mod LL < a mod LL)) ?Y"
    proof -
      have e: "map (snd (snd (rtab K i r))) [0..<a mod LL] = map (\<lambda>h. up (indi (?R mod LL = h)) (snd (snd ?t) h)) [0..<a mod LL]"
        by (rule map_cong[OF refl], rule rtab_up(3)) (use mod_less_divisor[OF LL(1), of a] in auto)
      show ?thesis unfolding e up_sum sum_indi[OF distinct_upt] by simp
    qed
    have z: "zr ?B" "zr ?X" "zr ?Y" using ktab_zr[OF K] by (auto intro!: zr_sum)
    have lex: "?R < a \<longleftrightarrow> ?R div LL < a div LL \<or> (a div LL = ?R div LL \<and> ?R mod LL < a mod LL)"
      using lex_less[of "?R mod LL" LL "a mod LL" "?R div LL" "a div LL"] LL(1) by (simp add: div_mult_mod_eq)
    have k: "bel cz ?t a = (?B, if a mod LL = 0 then None else Some (?X, ?Y))"
      and r: "bel cr (rtab K i r) a = (up (indi (?R div LL < a div LL)) ?B, if a mod LL = 0 then None
        else Some (up (indi (?R div LL = a div LL)) ?X, up (indi (?R mod LL < a mod LL)) ?Y))"
      using 3 by (simp_all add: bel_def B Y rtab_up(2)[OF ah])
    show ?thesis
    proof (cases "a mod LL = 0")
      case True
      then have "?R < a \<longleftrightarrow> ?R div LL < a div LL" using lex by simp
      then show ?thesis unfolding k r if_P[OF True] by (simp only: brel.intros(1)[OF z(1)])
    next
      case False
      show ?thesis unfolding k r if_not_P[OF False]
        by (rule brel.intros(2)[OF z]) (auto simp add: lex indi_def)
    qed
  qed
qed

lemma fill_rel:
  assumes "list_all2 (\<lambda>s bk. brel s (fst bk) (snd bk)) ss bks"
  shows "\<exists>zs. wants (map fst bks) = map (\<lambda>z. (up (fst (fst z)) (snd (fst z)), up (fst (snd z)) (snd (snd z)))) zs
     \<and> wants (map snd bks) = map (\<lambda>z. (snd (fst z), snd (snd z))) zs
     \<and> (\<forall>z\<in>set zs. zr (snd (fst z)) \<and> zr (snd (snd z)))
     \<and> (\<forall>Rs. length Rs = length zs \<longrightarrow> (\<forall>R\<in>set Rs. zr R) \<longrightarrow>
          fill (map fst bks) (map2 up (map (\<lambda>z. fst (fst z) * fst (snd z)) zs) Rs) = map2 up ss (fill (map snd bks) Rs)
          \<and> length (fill (map snd bks) Rs) = length ss \<and> (\<forall>O1\<in>set (fill (map snd bks) Rs). zr O1))"
  using assms
proof (induction rule: list_all2_induct)
  case Nil
  show ?case by (rule exI[of _ "[]"]) simp
next
  case (Cons s ss bk bks)
  from Cons.IH obtain zs where zs: "wants (map fst bks) = map (\<lambda>z. (up (fst (fst z)) (snd (fst z)), up (fst (snd z)) (snd (snd z)))) zs"
    "wants (map snd bks) = map (\<lambda>z. (snd (fst z), snd (snd z))) zs"
    "\<forall>z\<in>set zs. zr (snd (fst z)) \<and> zr (snd (snd z))"
    "\<And>Rs. length Rs = length zs \<Longrightarrow> \<forall>R\<in>set Rs. zr R \<Longrightarrow>
          fill (map fst bks) (map2 up (map (\<lambda>z. fst (fst z) * fst (snd z)) zs) Rs) = map2 up ss (fill (map snd bks) Rs)
          \<and> length (fill (map snd bks) Rs) = length ss \<and> (\<forall>O1\<in>set (fill (map snd bks) Rs). zr O1)" by blast
  from Cons.hyps(1) show ?case
  proof cases
    case (1 B)
    then have bk: "bk = ((up s B, None), (B, None))" by (cases bk) simp
    show ?thesis by (rule exI[of _ zs]) (use zs 1 in \<open>simp add: bk\<close>)
  next
    case (2 B X Y b1 x y)
    then have bk: "bk = ((up b1 B, Some (up x X, up y Y)), (B, Some (X, Y)))" by (cases bk) simp
    show ?thesis
    proof (rule exI[of _ "((x, X), (y, Y)) # zs"], intro conjI allI impI)
      fix Rs :: "'f poly list" assume l: "length Rs = length (((x, X), (y, Y)) # zs)" and z: "\<forall>R\<in>set Rs. zr R"
      then obtain R Rt where R: "Rs = R # Rt" "length Rt = length zs" by (cases Rs) auto
      note ih = zs(4)[OF R(2)]
      show "fill (map fst (bk # bks)) (map2 up (map (\<lambda>z. fst (fst z) * fst (snd z)) (((x, X), (y, Y)) # zs)) Rs)
          = map2 up (s # ss) (fill (map snd (bk # bks)) Rs)"
        and "length (fill (map snd (bk # bks)) Rs) = length (s # ss)"
        and "\<forall>O1\<in>set (fill (map snd (bk # bks)) Rs). zr O1"
        using ih z 2 by (simp_all add: bk R(1) up_add zr_add)
    qed (use zs 2 in \<open>simp_all add: bk\<close>)
  qed
qed

section \<open>A round of comparisons\<close>

lemma bels_rel:
  assumes K: "wfK K"
  shows "length I = length rs \<Longrightarrow> length rs = length vs \<Longrightarrow>
    list_all2 (\<lambda>s bk. brel s (fst bk) (snd bk)) (flat (map2 (\<lambda>r v. (indi (num r < thr b v 0), indi (num r < thr b v 1))) rs vs))
      (zip (bels cr b (map2 (rtab K) I rs) vs) (bels cz b (map (ktab K) I) vs))"
  by (induction I rs vs rule: list_induct3) (simp_all add: bels_def bel_rel[OF K thr_le])

lemma signs_rel:
  assumes b: "1 \<le> b" "2 * b + 1 \<le> int P"
  shows "length zv = length rs \<Longrightarrow> length Os = 2 * length rs \<Longrightarrow> \<forall>z\<in>set zv. \<bar>z\<bar> \<le> b \<Longrightarrow> \<forall>O1\<in>set Os. zr O1 \<Longrightarrow>
    vs = map2 (\<lambda>z r. of_int z + r) zv rs \<Longrightarrow>
    signs cr b vs (map2 up (flat (map2 (\<lambda>r v. (indi (num r < thr b v 0), indi (num r < thr b v 1))) rs vs)) Os)
      = map2 up (map (\<lambda>z. indi (0 < z)) zv) (signs cz b vs Os)
    \<and> length (signs cz b vs Os) = length zv \<and> (\<forall>O1\<in>set (signs cz b vs Os). zr O1)"
proof (induction zv rs arbitrary: Os vs rule: list_induct2)
  case Nil
  then show ?case by (simp add: signs_def)
next
  case (Cons z zv r rs)
  obtain X Y Ot where O1: "Os = X # Y # Ot" "length Ot = 2 * length rs" using Cons.prems(1) by (cases Os; cases "tl Os") auto
  let ?v = "of_int z + r" and ?vt = "map2 (\<lambda>z r. of_int z + r) zv rs"
  have ih: "signs cr b ?vt (map2 up (flat (map2 (\<lambda>r v. (indi (num r < thr b v 0), indi (num r < thr b v 1))) rs ?vt)) Ot)
      = map2 up (map (\<lambda>z. indi (0 < z)) zv) (signs cz b ?vt Ot)
    \<and> length (signs cz b ?vt Ot) = length zv \<and> (\<forall>O1\<in>set (signs cz b ?vt Ot). zr O1)"
    by (rule Cons.IH) (use Cons.prems O1 in simp_all)
  have s: "signs c b (?v # ?vt) (A # A' # As) = (A - A' + c (indi (thr b ?v 0 \<le> thr b ?v 1))) # signs c b ?vt As" for c A A' As
    by (simp add: signs_def)
  have "up (indi (num r < thr b ?v 0)) X - up (indi (num r < thr b ?v 1)) Y + cr (indi (thr b ?v 0 \<le> thr b ?v 1))
      = up (indi (0 < z)) (X - Y + cz (indi (thr b ?v 0 \<le> thr b ?v 1)))"
    unfolding up_cr up_diff up_add by (subst sign_bits[OF _ b refl]) (use Cons.prems(2) in simp_all)
  moreover have "zr (X - Y + cz (indi (thr b ?v 0 \<le> thr b ?v 1)))" using Cons.prems(3) O1 by (auto intro!: zrs)
  ultimately show ?case using ih unfolding Cons.prems(4) O1(1) by (simp add: s)
qed

theorem gts_sim:
  fixes zv :: "int list" and Ks :: "'f poly list"
  assumes K: "wfK K" and b: "1 \<le> b" "2 * b + 1 \<le> int P" and zv: "\<And>z. z \<in> set zv \<Longrightarrow> \<bar>z\<bar> \<le> b"
    and l: "length Ks = length zv" and Ks: "\<And>X. X \<in> set Ks \<Longrightarrow> zr X"
    and k: "\<And>Rs q h. length Rs = length zv \<Longrightarrow> (\<And>R. R \<in> set Rs \<Longrightarrow> zr R) \<Longrightarrow>
       lrun adv K (k (map2 up (map (\<lambda>z. indi (0 < z)) zv) Rs)) (i + length zv) q c h = lrun adv K (k' Rs) (i + length zv) q c h"
  shows "lrun adv K (gts b (map2 up (map of_int zv) Ks) k) i q c h = lrun adv K (sgts b Ks k') i q c h"
proof -
  let ?m = "length zv" and ?I = "[i..<i + length zv]"
  define G where "G = (\<lambda>us. lrun adv K (Opn (map2 up us (map2 (\<lambda>x t. x + fst t) Ks (map (ktab K) ?I)))
     (\<lambda>vs. sprods (wants (bels cz b (map (ktab K) ?I) vs)) [] (\<lambda>rs _. k' (signs cz b vs (fill (bels cz b (map (ktab K) ?I) vs) rs))))) (i + ?m) q c h)"
  have r: "lrun adv K (sgts b Ks k') i q c h = bind_spmf (iid ?m U1) G"
    unfolding sgts_def lrun_stabs lrun_rnds l G_def ..
  have m: "length (map2 up (map of_int zv) Ks) = ?m" using l by simp
  have eq: "lrun adv K (Opn (map2 (\<lambda>x t. x + fst t) (map2 up (map of_int zv) Ks) (map2 (rtab K) ?I rs))
      (\<lambda>vs. prods (wants (bels cr b (map2 (rtab K) ?I rs) vs)) [] (\<lambda>rs' _. k (signs cr b vs (fill (bels cr b (map2 (rtab K) ?I rs) vs) rs'))))) (i + ?m) q c h
      = G (map2 (\<lambda>z r. of_int z + r) zv rs)" if "rs \<in> set_spmf (iid ?m U1)" for rs
  proof -
    have lr: "length rs = ?m" using that by (rule set_iid_length)
    let ?vs = "map2 (\<lambda>z r. of_int z + r) zv rs"
    let ?X = "map2 (\<lambda>x t. x + fst t) Ks (map (ktab K) ?I)"
    have e: "map2 (\<lambda>x t. x + fst t) (map2 up (map of_int zv) Ks) (map2 (rtab K) ?I rs) = map2 up ?vs ?X"
      by (rule nth_equalityI) (simp_all add: l lr rtab_up up_add)
    have lX: "length ?X = ?m" by (simp add: l)
    have zX: "\<forall>x\<in>set ?X. zr x"
    proof
      fix x assume "x \<in> set ?X"
      then obtain a t where "(a, t) \<in> set (zip Ks (map (ktab K) ?I))" "x = a + fst t" by auto
      moreover from this(1) have "a \<in> set Ks" "t \<in> set (map (ktab K) ?I)" by (auto dest: set_zip_leftD set_zip_rightD)
      ultimately show "zr x" using Ks ktab_zr(1)[OF K] by (auto intro!: zr_add)
    qed
    have gen: "map (\<lambda>F. poly F 0) (map2 up us Xs) = us \<and> (\<forall>F\<in>set (map2 up us Xs). degree F \<le> f)"
      if "length us = length Xs" "\<forall>x\<in>set Xs. zr x" for us Xs
      using that by (induction us Xs rule: list_induct2) (simp_all add: up_0 up_deg)
    have g: "map (\<lambda>F. poly F 0) (map2 up ?vs ?X) = ?vs \<and> (\<forall>F\<in>set (map2 up ?vs ?X). degree F \<le> f)"
      by (rule gen) (use lX zX lr in simp_all)
    let ?bs = "bels cr b (map2 (rtab K) ?I rs) ?vs" and ?ks = "bels cz b (map (ktab K) ?I) ?vs"
    let ?ss = "flat (map2 (\<lambda>r v. (indi (num r < thr b v 0), indi (num r < thr b v 1))) rs ?vs)"
    have lb: "length ?bs = length ?ks" by (simp add: bels_def lr)
    have rel: "list_all2 (\<lambda>s bk. brel s (fst bk) (snd bk)) ?ss (zip ?bs ?ks)"
      by (rule bels_rel[OF K]) (simp_all add: lr)
    from fill_rel[OF this] obtain zs where
      zs: "wants ?bs = map (\<lambda>z. (up (fst (fst z)) (snd (fst z)), up (fst (snd z)) (snd (snd z)))) zs"
        "wants ?ks = map (\<lambda>z. (snd (fst z), snd (snd z))) zs"
        "\<forall>z\<in>set zs. zr (snd (fst z)) \<and> zr (snd (snd z))"
        "\<And>Rs. length Rs = length zs \<Longrightarrow> \<forall>R\<in>set Rs. zr R \<Longrightarrow>
          fill ?bs (map2 up (map (\<lambda>z. fst (fst z) * fst (snd z)) zs) Rs) = map2 up ?ss (fill ?ks Rs)
          \<and> length (fill ?ks Rs) = length ?ss \<and> (\<forall>O1\<in>set (fill ?ks Rs). zr O1)"
      unfolding map_fst_zip[OF lb] map_snd_zip[OF lb] by blast
    have nx: "lrun adv K (prods (wants ?bs) [] (\<lambda>rs' _. k (signs cr b ?vs (fill ?bs rs')))) (i + ?m) q c h'
        = lrun adv K (sprods (wants ?ks) [] (\<lambda>rs' _. k' (signs cz b ?vs (fill ?ks rs')))) (i + ?m) q c h'" for h'
      unfolding zs(1,2)
    proof (rule prods_sim[where es = "[]", unfolded list.map, OF K])
      fix Rs :: "'f poly list" and h
      assume Rl: "length Rs = length zs" and Rz: "\<And>R. R \<in> set Rs \<Longrightarrow> zr R"
      then have F: "fill ?bs (map2 up (map (\<lambda>z. fst (fst z) * fst (snd z)) zs) Rs) = map2 up ?ss (fill ?ks Rs)"
        "length (fill ?ks Rs) = length ?ss" "\<forall>O1\<in>set (fill ?ks Rs). zr O1" using zs(4)[OF Rl] by blast+
      have "signs cr b ?vs (map2 up ?ss (fill ?ks Rs)) = map2 up (map (\<lambda>z. indi (0 < z)) zv) (signs cz b ?vs (fill ?ks Rs))
        \<and> length (signs cz b ?vs (fill ?ks Rs)) = length zv \<and> (\<forall>O1\<in>set (signs cz b ?vs (fill ?ks Rs)). zr O1)"
        by (rule signs_rel[OF b _ _ _ F(3) refl]) (use F(2) zv in \<open>simp_all add: lr\<close>)
      then show "lrun adv K (k (signs cr b ?vs (fill ?bs (map2 up (map (\<lambda>z. fst (fst z) * fst (snd z)) zs) Rs)))) (i + ?m) (q + length zs) c h
          = lrun adv K (k' (signs cz b ?vs (fill ?ks Rs))) (i + ?m) (q + length zs) c h"
        unfolding F(1) using k by simp
    qed (use zs(3) in simp_all)
    show ?thesis unfolding G_def
      by (rule lrun_Opn_cong[OF e]) (use g nx in \<open>simp_all only: e\<close>)
  qed
  have "lrun adv K (gts b (map2 up (map of_int zv) Ks) k) i q c h = bind_spmf (iid ?m U1) (\<lambda>rs. G (map2 (\<lambda>z r. of_int z + r) zv rs))"
    unfolding gts_def lrun_tabs m by (rule bind_spmf_cong[OF refl]) (rule eq)
  also have "\<dots> = bind_spmf (iid ?m U1) G" by (rule iid_each) (rule bij_plus)
  finally show ?thesis by (simp only: r)
qed

end

end
