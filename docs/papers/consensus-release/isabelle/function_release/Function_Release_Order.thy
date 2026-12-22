theory Function_Release_Order
  imports Function_Release_Clearing
begin

text \<open>
  Orders as the strings that owners publish (pqtr research/function-release-rs, mask.rs:
  \<open>Shape\<close>, \<open>Fields\<close>, \<open>minus\<close>, \<open>decode\<close>): the digits of the limit from the top, the bits of the
  quantity, the side. A ticket's mask is a uniform such string, the owner publishes its order
  minus the mask, and the validators hold the mask plus the published string. PROOF.md, Lemma 4:
  every string of the right form is one well-formed order, and every well-formed order is one
  string (\<open>blk_bij\<close>); for a fixed mask, strings and orders correspond one to one (\<open>cadd_bij\<close>);
  for a fixed order, the published string is uniform (\<open>csub_uniform\<close>).
\<close>

section \<open>Digits\<close>

fun lvl :: "nat list \<Rightarrow> nat list \<Rightarrow> nat" where
  "lvl (w # ws) (d # ds) = d * 2 ^ sum_list ws + lvl ws ds"
| "lvl _ _ = 0"

definition dg :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "dg ws L j = L div 2 ^ sum_list (drop (Suc j) ws) mod 2 ^ (ws ! j)"

lemma lvl_lt: "list_all2 (\<lambda>d w. d < 2 ^ w) ds ws \<Longrightarrow> lvl ws ds < 2 ^ sum_list ws"
proof (induction ds ws rule: list_all2_induct)
  case Nil
  then show ?case by simp
next
  case (Cons d ds w ws)
  have "(d + 1) * 2 ^ sum_list ws \<le> 2 ^ w * 2 ^ sum_list ws" using Cons.hyps(1) by (intro mult_le_mono1) simp
  then show ?case using Cons.IH by (simp add: power_add)
qed

lemma drop_sum: "j < length ws \<Longrightarrow> \<exists>c. sum_list ws = c + (ws ! j + sum_list (drop (Suc j) ws))"
proof -
  assume j: "j < length ws"
  have "sum_list ws = sum_list (take j ws) + sum_list (drop j ws)"
    by (simp only: sum_list_append[symmetric] append_take_drop_id)
  then show ?thesis unfolding Cons_nth_drop_Suc[OF j, symmetric] by auto
qed

lemma dg_low: "j < length ws \<Longrightarrow> dg ws (c * 2 ^ sum_list ws + r) j = dg ws r j"
proof -
  assume j: "j < length ws"
  obtain b where b: "sum_list ws = b + (ws ! j + sum_list (drop (Suc j) ws))" using drop_sum[OF j] by blast
  let ?S = "sum_list (drop (Suc j) ws)"
  have "(2 :: nat) ^ sum_list ws = 2 ^ b * (2 ^ (ws ! j) * 2 ^ ?S)" by (simp only: b power_add)
  then have "c * 2 ^ sum_list ws + r = r + (c * 2 ^ b * 2 ^ (ws ! j)) * 2 ^ ?S" by (simp only: mult.assoc add.commute)
  then have "(c * 2 ^ sum_list ws + r) div 2 ^ ?S = c * 2 ^ b * 2 ^ (ws ! j) + r div 2 ^ ?S"
    by (simp only: div_mult_self1[of "2 ^ ?S"] power_not_zero zero_neq_numeral not_False_eq_True)
  then show ?thesis by (simp add: dg_def)
qed

lemma dg_Cons: "dg (w # ws) L (Suc j) = dg ws L j" "dg (w # ws) L 0 = L div 2 ^ sum_list ws mod 2 ^ w"
  by (simp_all add: dg_def)

lemma dg_lvl: "list_all2 (\<lambda>d w. d < 2 ^ w) ds ws \<Longrightarrow> j < length ws \<Longrightarrow> dg ws (lvl ws ds) j = ds ! j"
proof (induction ds ws arbitrary: j rule: list_all2_induct)
  case Nil
  then show ?case by simp
next
  case (Cons d ds w ws)
  show ?case
  proof (cases j)
    case 0
    then show ?thesis using Cons.hyps(1) lvl_lt[OF Cons.hyps(2)] by (simp add: dg_Cons)
  next
    case (Suc i)
    then show ?thesis using Cons.prems Cons.IH[of i] by (simp add: dg_Cons dg_low)
  qed
qed

lemma lvl_dg: "L < 2 ^ sum_list ws \<Longrightarrow> lvl ws (map (dg ws L) [0..<length ws]) = L"
proof (induction ws arbitrary: L)
  case Nil
  then show ?case by simp
next
  case (Cons w ws)
  let ?M = "2 ^ sum_list ws"
  have m: "map (dg (w # ws) L) [0..<length (w # ws)] = (L div ?M mod 2 ^ w) # map (dg ws (L mod ?M)) [0..<length ws]"
  proof -
    have "map (dg (w # ws) L) [0..<length (w # ws)] = dg (w # ws) L 0 # map (\<lambda>j. dg (w # ws) L (Suc j)) [0..<length ws]"
      by (simp add: map_upt_Suc del: upt_Suc)
    moreover have "dg ws L j = dg ws (L mod ?M) j" if "j < length ws" for j
      using dg_low[OF that, of "L div ?M" "L mod ?M"] by (simp only: div_mult_mod_eq)
    ultimately show ?thesis by (simp add: dg_Cons)
  qed
  have "L < 2 ^ w * ?M" using Cons.prems by (simp add: power_add)
  then have "L div ?M < 2 ^ w" by (rule less_mult_imp_div_less)
  then show ?case unfolding m using Cons.IH[of "L mod ?M"] by (simp add: div_mult_mod_eq)
qed

lemma bits_lt: "(\<Sum>i\<leftarrow>[0..<m]. if f i then 2 ^ i else 0) < (2 :: nat) ^ m"
  by (induction m) auto

lemma top_bit:
  assumes "x < 2 ^ m"
  shows "odd ((x + (if b then 2 ^ m else 0)) div 2 ^ m :: nat) = b"
proof (cases b)
  case True
  have "(x + 2 ^ m) div 2 ^ m = 1" using assms by simp
  then show ?thesis by (simp add: True)
next
  case False
  have "x div 2 ^ m = 0" using assms by simp
  then show ?thesis by (simp only: False if_False add_0_right even_zero simp_thms)
qed

lemma low_bit:
  assumes "i < m"
  shows "odd ((x + (if b then 2 ^ m else 0)) div 2 ^ i :: nat) = odd (x div 2 ^ i)"
proof (cases b)
  case True
  define c where "c = m - Suc i"
  have c: "m = i + Suc c" using assms by (simp add: c_def)
  have "x + 2 ^ m = x + (2 * 2 ^ c) * 2 ^ i" by (simp only: c power_add power_Suc mult.commute)
  also have "\<dots> div 2 ^ i = 2 * 2 ^ c + x div 2 ^ i" by (rule div_mult_self1) simp
  finally have e: "(x + 2 ^ m) div 2 ^ i = 2 * 2 ^ c + x div 2 ^ i" .
  show ?thesis unfolding if_P[OF True] e by simp
next
  case False
  then show ?thesis by simp
qed

lemma bits_get: "i < m \<Longrightarrow> odd ((\<Sum>i\<leftarrow>[0..<m]. if f i then 2 ^ i else 0) div (2 :: nat) ^ i) = f i"
proof (induction m)
  case 0
  then show ?case by simp
next
  case (Suc m)
  have e: "(\<Sum>i\<leftarrow>[0..<Suc m]. if f i then 2 ^ i else 0) = (\<Sum>i\<leftarrow>[0..<m]. if f i then 2 ^ i else 0) + (if f m then (2 :: nat) ^ m else 0)"
    by (simp only: upt_Suc_append le0 map_append sum_list_append list.map sum_list.Cons sum_list.Nil add_0_right)
  show ?case
  proof (cases "i = m")
    case True
    show ?thesis unfolding True e by (rule top_bit[OF bits_lt])
  next
    case False
    then have i: "i < m" using Suc.prems by simp
    show ?thesis unfolding e low_bit[OF i] by (rule Suc.IH[OF i])
  qed
qed

lemma bits_sum: "q < 2 ^ m \<Longrightarrow> (\<Sum>i\<leftarrow>[0..<m]. if odd (q div 2 ^ i) then 2 ^ i else 0) = (q :: nat)"
proof -
  have "(\<Sum>i\<leftarrow>[0..<m]. if odd (q div 2 ^ i) then 2 ^ i else 0) = q mod 2 ^ m" for m
  proof (induction m)
    case 0
    then show ?case by simp
  next
    case (Suc m)
    have "q mod 2 ^ Suc m = 2 ^ m * (q div 2 ^ m mod 2) + q mod 2 ^ m"
      using mod_mult2_eq[of q "2 ^ m" 2] by (simp add: mult.commute)
    then show ?case using Suc by (simp add: odd_iff_mod_2_eq_one)
  qed
  then show "q < 2 ^ m \<Longrightarrow> ?thesis" by simp
qed

section \<open>Strings\<close>

type_synonym cord = "nat list \<times> bool list \<times> bool"

locale order_shape =
  fixes wz :: "nat list" and bts :: nat
begin

abbreviation "kk \<equiv> sum_list wz"

text \<open>The strings of the right form. The code refuses every other string (\<open>Fields::decode\<close>).\<close>

definition wfc :: "cord \<Rightarrow> bool" where
  "wfc c \<longleftrightarrow> list_all2 (\<lambda>d w. d < 2 ^ w) (fst c) wz \<and> length (fst (snd c)) = bts"

definition cadd :: "cord \<Rightarrow> cord \<Rightarrow> cord" where
  "cadd m d = (map (\<lambda>j. (fst m ! j + fst d ! j) mod 2 ^ (wz ! j)) [0..<length wz],
     map (\<lambda>i. fst (snd m) ! i \<noteq> fst (snd d) ! i) [0..<bts], snd (snd m) \<noteq> snd (snd d))"

definition csub :: "cord \<Rightarrow> cord \<Rightarrow> cord" where
  "csub c m = (map (\<lambda>j. (fst c ! j + 2 ^ (wz ! j) - fst m ! j) mod 2 ^ (wz ! j)) [0..<length wz],
     map (\<lambda>i. fst (snd c) ! i \<noteq> fst (snd m) ! i) [0..<bts], snd (snd c) \<noteq> snd (snd m))"

text \<open>The order a string writes: limit, quantity (1 if there are no quantity bits), side; and
  the string of an order.\<close>

definition blk :: "cord \<Rightarrow> block" where
  "blk c = (lvl wz (fst c), if bts = 0 then 1 else (\<Sum>i\<leftarrow>[0..<bts]. if fst (snd c) ! i then 2 ^ i else 0), snd (snd c))"

definition str :: "block \<Rightarrow> cord" where
  "str b = (map (dg wz (fst b)) [0..<length wz], map (\<lambda>i. odd (fst (snd b) div 2 ^ i)) [0..<bts], snd (snd b))"

definition wfb :: "block \<Rightarrow> bool" where
  "wfb b \<longleftrightarrow> fst b < 2 ^ kk \<and> (if bts = 0 then fst (snd b) = 1 else fst (snd b) < 2 ^ bts)"

lemma wfcD: "wfc c \<Longrightarrow> length (fst c) = length wz" "wfc c \<Longrightarrow> j < length wz \<Longrightarrow> fst c ! j < 2 ^ (wz ! j)"
  "wfc c \<Longrightarrow> length (fst (snd c)) = bts"
  by (auto simp add: wfc_def list_all2_conv_all_nth)

lemma wfcI: "length (fst c) = length wz \<Longrightarrow> (\<And>j. j < length wz \<Longrightarrow> fst c ! j < 2 ^ (wz ! j)) \<Longrightarrow> length (fst (snd c)) = bts \<Longrightarrow> wfc c"
  by (auto simp add: wfc_def list_all2_conv_all_nth)

lemma wfc_cadd [simp]: "wfc (cadd m d)" by (rule wfcI) (simp_all add: cadd_def)
lemma wfc_csub [simp]: "wfc (csub m d)" by (rule wfcI) (simp_all add: csub_def)
lemma wfc_str [simp]: "wfc (str b)" by (rule wfcI) (simp_all add: str_def dg_def)

lemma cord_eqI:
  assumes "wfc c" "wfc c'" "\<And>j. j < length wz \<Longrightarrow> fst c ! j = fst c' ! j"
    "\<And>i. i < bts \<Longrightarrow> fst (snd c) ! i = fst (snd c') ! i" "snd (snd c) = snd (snd c')"
  shows "c = c'"
proof (rule prod_eqI)
  show "fst c = fst c'" by (rule nth_equalityI) (use assms wfcD in auto)
  have "fst (snd c) = fst (snd c')" by (rule nth_equalityI) (use assms wfcD in auto)
  then show "snd c = snd c'" using assms(5) by (rule prod_eqI)
qed

lemma mod_neg: "x < W \<Longrightarrow> y < W \<Longrightarrow> (x + (W :: nat) - y) mod W = (if y \<le> x then x - y else x + W - y)"
  by (auto simp add: mod_if)

lemma mod_pos: "x < W \<Longrightarrow> y < W \<Longrightarrow> (x + y) mod (W :: nat) = (if x + y < W then x + y else x + y - W)"
  by (auto simp add: mod_if)

lemma cadd_csub:
  assumes c: "wfc c" "wfc m"
  shows "cadd m (csub c m) = c"
proof (rule cord_eqI[OF wfc_cadd c(1)])
  fix j assume j: "j < length wz"
  have "fst c ! j < 2 ^ (wz ! j)" "fst m ! j < 2 ^ (wz ! j)" using c j wfcD by blast+
  then show "fst (cadd m (csub c m)) ! j = fst c ! j"
    using j mod_neg[of "fst c ! j" "2 ^ (wz ! j)" "fst m ! j"] by (simp add: cadd_def csub_def mod_pos)
qed (auto simp add: cadd_def csub_def)

lemma csub_cadd:
  assumes c: "wfc d" "wfc m"
  shows "csub (cadd m d) m = d"
proof (rule cord_eqI[OF wfc_csub c(1)])
  fix j assume j: "j < length wz"
  have "fst d ! j < 2 ^ (wz ! j)" "fst m ! j < 2 ^ (wz ! j)" using c j wfcD by blast+
  then show "fst (csub (cadd m d) m) ! j = fst d ! j"
    using j mod_pos[of "fst m ! j" "2 ^ (wz ! j)" "fst d ! j"] by (simp add: cadd_def csub_def mod_neg)
qed (auto simp add: cadd_def csub_def)

lemma csub_csub:
  assumes c: "wfc c" "wfc m"
  shows "csub c (csub c m) = m"
proof (rule cord_eqI[OF wfc_csub c(2)])
  fix j assume j: "j < length wz"
  have "fst c ! j < 2 ^ (wz ! j)" "fst m ! j < 2 ^ (wz ! j)" using c j wfcD by blast+
  then show "fst (csub c (csub c m)) ! j = fst m ! j"
    using j mod_neg[of "fst c ! j" "2 ^ (wz ! j)" "fst m ! j"] by (auto simp add: csub_def mod_neg)
qed (auto simp add: csub_def)

lemma finite_wfc: "finite {c. wfc c}"
proof -
  have "{c. wfc c} \<subseteq> {ds. set ds \<subseteq> {..<2 ^ kk} \<and> length ds = length wz} \<times> {bs. set bs \<subseteq> UNIV \<and> length bs = bts} \<times> UNIV"
  proof
    fix c assume "c \<in> {c. wfc c}"
    then have c: "wfc c" by simp
    have "fst c ! j < 2 ^ kk" if j: "j < length wz" for j
    proof -
      have "wz ! j \<le> kk" using j by (intro member_le_sum_list) simp_all
      then have "(2 :: nat) ^ (wz ! j) \<le> 2 ^ kk" by simp
      then show ?thesis using wfcD(2)[OF c j] by linarith
    qed
    then have "set (fst c) \<subseteq> {..<2 ^ kk}" using wfcD(1)[OF c] by (auto simp add: set_conv_nth)
    then show "c \<in> {ds. set ds \<subseteq> {..<2 ^ kk} \<and> length ds = length wz} \<times> {bs. set bs \<subseteq> UNIV \<and> length bs = bts} \<times> UNIV"
      using wfcD(1,3)[OF c] by (cases c) auto
  qed
  then show ?thesis by (rule finite_subset) (intro finite_cartesian_product finite_lists_length_eq finite finite_lessThan)
qed

lemma wfc_ex: "wfc (str b)" by simp

section \<open>One string, one order\<close>

lemma blk_wf: "wfc c \<Longrightarrow> wfb (blk c)"
  using bits_lt[of "\<lambda>i. fst (snd c) ! i" bts] by (auto simp add: wfb_def blk_def wfc_def lvl_lt)

lemma str_blk:
  assumes c: "wfc c"
  shows "str (blk c) = c"
proof (rule cord_eqI[OF wfc_str c])
  show "fst (str (blk c)) ! j = fst c ! j" if "j < length wz" for j
    using that c by (simp add: str_def blk_def dg_lvl wfc_def)
  show "fst (snd (str (blk c))) ! i = fst (snd c) ! i" if i: "i < bts" for i
    using i bits_get[OF i, of "\<lambda>i. fst (snd c) ! i"] by (auto simp add: str_def blk_def)
qed (simp_all add: str_def blk_def)

lemma blk_str: "wfb b \<Longrightarrow> blk (str b) = b"
proof -
  assume b: "wfb b"
  have q: "(\<Sum>i\<leftarrow>[0..<bts]. if map (\<lambda>i. odd (fst (snd b) div 2 ^ i)) [0..<bts] ! i then 2 ^ i else 0)
      = (\<Sum>i\<leftarrow>[0..<bts]. if odd (fst (snd b) div 2 ^ i) then 2 ^ i else 0)"
    by (rule arg_cong[where f = sum_list], rule map_cong) auto
  have "fst (snd (blk (str b))) = fst (snd b)"
    unfolding blk_def str_def fst_conv snd_conv q using b by (auto simp add: wfb_def bits_sum)
  moreover have "fst (blk (str b)) = fst b" "snd (snd (blk (str b))) = snd (snd b)"
    using b by (simp_all add: blk_def str_def lvl_dg wfb_def)
  ultimately show ?thesis by (simp add: prod_eq_iff)
qed

text \<open>Every string of the right form is one well-formed order, and conversely.\<close>

theorem blk_bij: "bij_betw blk {c. wfc c} {b. wfb b}"
  by (rule bij_betw_byWitness[where f' = str]) (auto simp add: str_blk blk_str blk_wf)

text \<open>So whatever string is published for a ticket with mask m, the validators hold exactly one
  well-formed order, and every well-formed order has exactly one string.\<close>

theorem cadd_bij: "wfc m \<Longrightarrow> bij_betw (\<lambda>d. blk (cadd m d)) {d. wfc d} {b. wfb b}"
  by (rule bij_betw_byWitness[where f' = "\<lambda>b. csub (str b) m"])
     (auto simp add: str_blk blk_str blk_wf csub_cadd cadd_csub)

theorem csub_uniform: "wfc c \<Longrightarrow> map_spmf (csub c) (spmf_of_set {m. wfc m}) = spmf_of_set {d. wfc d}"
proof -
  assume c: "wfc c"
  have "bij_betw (csub c) {m. wfc m} {d. wfc d}"
    by (rule bij_betw_byWitness[where f' = "csub c"]) (auto simp add: csub_csub c)
  then show ?thesis by (simp add: map_spmf_of_set_inj_on bij_betw_def)
qed

text \<open>The digit of the order at place j, as the search reads it.\<close>

lemma dig_blk: "wfc c \<Longrightarrow> j < length wz \<Longrightarrow> dig (sum_list (drop (Suc j) wz)) (wz ! j) (blk c) = fst c ! j"
  using dg_lvl[of "fst c" wz j] by (simp add: dig_def blk_def dg_def wfc_def)

end

end
