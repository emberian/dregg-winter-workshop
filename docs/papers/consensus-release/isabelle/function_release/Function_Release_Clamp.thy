theory Function_Release_Clamp
  imports Function_Release
begin

text \<open>
  The fill computed inside the shared computation (pqtr research/function-release-rs, clear.rs
  \<open>clamp\<close>; PROOF.md Lemma 13): the tie rule's fill of a block is its units above the price plus
  max(R_o, 0) - max(R_{o+1}, 0), where R_o is what is left when its turn comes; and at the least
  price nothing is left after the last block.
\<close>

definition ahead :: "nat \<Rightarrow> block list \<Rightarrow> nat \<Rightarrow> nat" where
  "ahead p B i = (\<Sum>b\<leftarrow>take i B. if fst b = p then fst (snd b) else 0)"

lemma ahead_0 [simp]: "ahead p B 0 = 0"
  by (simp add: ahead_def)

lemma ahead_Cons_Suc [simp]:
  "ahead p (b # B) (Suc i) = (if fst b = p then fst (snd b) else 0) + ahead p B i"
  by (simp add: ahead_def)

lemma ahead_all: "ahead p B (length B) = at_price B p"
  by (simp add: ahead_def at_price_def)

lemma max_diff_nat: "0 \<le> a \<Longrightarrow> max (int (l - q) - a) 0 = max (int l - int q - a) 0"
  by (cases "q \<le> l") auto

theorem fills_telescoped:
  "i < length B \<Longrightarrow> int (fills p left B ! i)
     = (if p < fst (B ! i) then int (fst (snd (B ! i))) else 0)
       + max (int left - int (ahead p B i)) 0 - max (int left - int (ahead p B (Suc i))) 0"
proof (induction B arbitrary: left i)
  case Nil
  then show ?case by simp
next
  case (Cons b B)
  obtain L q s where b: "b = (L, q, s)" by (cases b) auto
  show ?case
  proof (cases i)
    case 0
    then show ?thesis using b by (auto simp add: max_def)
  next
    case (Suc j)
    then have j: "j < length B" using Cons.prems by simp
    show ?thesis
    proof (cases "p = L")
      case True
      have "int (fills p (left - q) B ! j) = (if p < fst (B ! j) then int (fst (snd (B ! j))) else 0)
          + max (int (left - q) - int (ahead p B j)) 0 - max (int (left - q) - int (ahead p B (Suc j))) 0"
        by (rule Cons.IH[OF j])
      then show ?thesis using b True Suc
        by (simp add: max_diff_nat algebra_simps)
    next
      case False
      have "int (fills p left B ! j) = (if p < fst (B ! j) then int (fst (snd (B ! j))) else 0)
          + max (int left - int (ahead p B j)) 0 - max (int left - int (ahead p B (Suc j))) 0"
        by (rule Cons.IH[OF j])
      then show ?thesis using b False Suc by auto
    qed
  qed
qed

text \<open>Lemma 13(b): at an equilibrium price the units left after the last block are at most 0,
  so the last maximum is 0 and need not be computed.\<close>

theorem nothing_left_at_equilibrium:
  assumes "equilibrium B p"
  shows "max (int (offered B - strict B p) - int (ahead p B (length B))) 0 = 0"
proof -
  have "strict B p \<le> offered B" "offered B \<le> weak B p"
    using assms by (simp_all add: equilibrium_iff_interval)
  moreover have "weak B p = strict B p + at_price B p"
    by (induction B) auto
  ultimately show ?thesis by (simp add: ahead_all)
qed

corollary fills_at_price:
  "i < length B \<Longrightarrow> int (fills (price B) (offered B - strict B (price B)) B ! i)
     = (if price B < fst (B ! i) then int (fst (snd (B ! i))) else 0)
       + max (int (offered B - strict B (price B)) - int (ahead (price B) B i)) 0
       - max (int (offered B - strict B (price B)) - int (ahead (price B) B (Suc i))) 0"
  by (rule fills_telescoped)


section \<open>The hidden search of a falling sequence (PROOF.md Lemma 14; turning.rs)\<close>

text \<open>
  For a sequence that does not increase, cut into blocks of s places: the heads' signs u, their
  differences e (which mark the one block where the signs turn), the marked block selected by
  products P, its entries summed by place and compared (v). Then u_{j+1} x_o + v_q P_o, with P_o
  itself at the first place of a block, is max(x_o, 0): no sign of the search is needed in the clear.
\<close>

locale falling =
  fixes x :: "nat \<Rightarrow> int" and m s :: nat
  assumes dec: "\<And>i j. i \<le> j \<Longrightarrow> j < m \<Longrightarrow> x j \<le> x i"
    and s_pos: "0 < s"
begin

definition c :: nat where "c = (m + s - 1) div s"
definition u :: "nat \<Rightarrow> int" where "u j = (if j < c \<and> 0 < x (j * s) then 1 else 0)"
definition e :: "nat \<Rightarrow> int" where "e j = u j - u (Suc j)"
definition P :: "nat \<Rightarrow> int" where "P k = e (k div s) * x k"
definition R :: "nat \<Rightarrow> int" where "R q = (\<Sum>j<c. if j * s + q < m then P (j * s + q) else 0)"
definition v :: "nat \<Rightarrow> int" where "v q = (if 0 < R q then 1 else 0)"

lemma c_iff: "j < c \<longleftrightarrow> j * s < m"
proof -
  have "j < c \<longleftrightarrow> Suc j \<le> (m + s - 1) div s" by (simp add: c_def Suc_le_eq)
  also have "\<dots> \<longleftrightarrow> Suc j * s \<le> m + s - 1" using s_pos by (simp add: less_eq_div_iff_mult_less_eq)
  also have "\<dots> \<longleftrightarrow> j * s < m" using s_pos by auto
  finally show ?thesis .
qed

lemma place_div: "q < s \<Longrightarrow> (j * s + q) div s = j"
  using s_pos by simp

lemma u_01: "u j = 0 \<or> u j = 1"
  by (simp add: u_def)

lemma u_mono:
  assumes jj: "j \<le> j'"
  shows "u j' \<le> u j"
proof (cases "u j' = 1")
  case True
  then have a: "j' < c" "0 < x (j' * s)" by (auto simp add: u_def split: if_splits)
  have b: "j * s \<le> j' * s" using jj by simp
  have "j' * s < m" using a(1) by (simp add: c_iff)
  then have "x (j' * s) \<le> x (j * s)" by (rule dec[OF b])
  moreover have "j * s < m" using b \<open>j' * s < m\<close> by linarith
  ultimately have "u j = 1" using a by (simp add: u_def c_iff)
  then show ?thesis using u_01[of j'] by auto
next
  case False
  then have "u j' = 0" using u_01[of j'] by auto
  then show ?thesis by (simp add: u_def)
qed

lemma e_one: "e j = 1 \<longleftrightarrow> u j = 1 \<and> u (Suc j) = 0"
  using u_01[of j] u_01[of "Suc j"] by (auto simp add: e_def)

lemma e_01: "e j = 0 \<or> e j = 1"
  using u_mono[of j "Suc j"] u_01[of j] u_01[of "Suc j"] by (auto simp add: e_def)

lemma e_unique:
  assumes "e j = 1" "e j' = 1"
  shows "j = j'"
proof (rule ccontr)
  assume "j \<noteq> j'"
  then consider "Suc j \<le> j'" | "Suc j' \<le> j" by linarith
  then show False
  proof cases
    case 1
    then have "u j' \<le> u (Suc j)" by (rule u_mono)
    then show False using assms by (simp add: e_one)
  next
    case 2
    then have "u j \<le> u (Suc j')" by (rule u_mono)
    then show False using assms by (simp add: e_one)
  qed
qed

lemma R_marked:
  assumes ej: "e j = 1" and q: "q < s" and k: "j * s + q < m"
  shows "R q = x (j * s + q)"
proof -
  have jc: "j < c" using ej by (auto simp add: e_one u_def split: if_splits)
  have z: "(if j' * s + q < m then P (j' * s + q) else 0) = 0" if "j' \<noteq> j" for j'
  proof -
    have "e j' = 0" using e_01[of j'] e_unique[OF ej] that by auto
    then show ?thesis by (simp add: P_def place_div[OF q])
  qed
  have t: "(if j' * s + q < m then P (j' * s + q) else 0) = (if j' = j then x (j * s + q) else 0)" for j'
    by (cases "j' = j") (simp add: P_def place_div[OF q] ej k, simp add: z)
  have "R q = (\<Sum>j'\<in>{..<c}. if j' = j then x (j * s + q) else 0)"
    unfolding R_def using t by simp
  also have "\<dots> = x (j * s + q)" using jc by simp
  finally show ?thesis .
qed

theorem clip:
  assumes k: "k < m"
  shows "u (Suc (k div s)) * x k + (if k mod s = 0 then P k else v (k mod s) * P k) = max (x k) 0"
proof -
  define j where "j = k div s"
  define q where "q = k mod s"
  have oq: "k = j * s + q" by (simp add: j_def q_def)
  have qs: "q < s" using s_pos by (simp add: q_def)
  have js: "j * s \<le> k" using oq by simp
  have jc: "j < c" using js k by (simp add: c_iff)
  have Pj: "P k = e j * x k" by (simp add: P_def j_def)
  consider (above) "u (Suc j) = 1" | (marked) "u (Suc j) = 0" "u j = 1" | (below) "u (Suc j) = 0" "u j = 0"
    using u_01[of j] u_01[of "Suc j"] by auto
  then show ?thesis
  proof cases
    case above
    then have "e j = 0" using u_mono[of j "Suc j"] u_01[of j] by (auto simp add: e_def)
    then have P0: "P k = 0" by (simp add: Pj)
    have a: "Suc j < c" "0 < x (Suc j * s)" using above by (auto simp add: u_def split: if_splits)
    have "k < Suc j * s" using oq qs by simp
    moreover have "Suc j * s < m" using a(1) by (simp add: c_iff)
    ultimately have "x (Suc j * s) \<le> x k" using dec[of k "Suc j * s"] by simp
    then have "0 < x k" using a(2) by linarith
    then show ?thesis using above P0 by (simp add: j_def)
  next
    case marked
    then have ej: "e j = 1" by (simp add: e_one)
    then have Px: "P k = x k" by (simp add: Pj)
    show ?thesis
    proof (cases "q = 0")
      case True
      have "0 < x (j * s)" using marked by (auto simp add: u_def split: if_splits)
      then have "0 < x k" using oq True by simp
      then show ?thesis using marked Px True by (simp add: j_def q_def)
    next
      case False
      have "R q = x k" using R_marked[OF ej qs] oq k by simp
      then show ?thesis using marked Px False by (simp add: j_def q_def v_def max_def)
    qed
  next
    case below
    then have "e j = 0" by (simp add: e_def)
    then have P0: "P k = 0" by (simp add: Pj)
    have "x k \<le> x (j * s)" using dec[OF js k] .
    moreover have "\<not> 0 < x (j * s)" using below jc by (auto simp add: u_def split: if_splits)
    ultimately have "x k \<le> 0" by linarith
    then show ?thesis using below P0 by (simp add: j_def max_def)
  qed
qed

end


text \<open>An instance: seven residuals 3, 2, ..., -3 in blocks of three. The fifth residual (index 4)
  is -1, in the second block, and the search gives max(-1, 0) = 0.\<close>

interpretation ex_falling: falling "\<lambda>i. 3 - int i" 7 3
  by unfold_locales auto

lemma ex_falling_clip:
  "ex_falling.u 2 * (-1) + ex_falling.v 1 * ex_falling.P 4 = 0"
  using ex_falling.clip[of 4] by (simp add: numeral_2_eq_2)


section \<open>Side-aware crossing priority maximizes traded volume (clear.rs \<open>clamp\<close>)\<close>

text \<open>
  In positive-dot buy-back notation, a seller at the clearing price bids to buy back its own
  units. Serving at-the-price buyers in forward slot order before serving at-the-price seller
  buy-backs in reverse slot order preserves equilibrium demand and unit conservation while
  executing \<open>min (B(p), A(p))\<close> real trades, the maximum of any equilibrium allocation.
\<close>

definition buy_demand :: "block list \<Rightarrow> nat \<Rightarrow> nat" where
  "buy_demand B p = (\<Sum>b\<leftarrow>B. if \<not> snd (snd b) \<and> p \<le> fst b then fst (snd b) else 0)"

definition sell_supply :: "block list \<Rightarrow> nat \<Rightarrow> nat" where
  "sell_supply B p = (\<Sum>b\<leftarrow>B. if snd (snd b) \<and> fst b \<le> p then fst (snd b) else 0)"

definition strict_buy :: "block list \<Rightarrow> nat \<Rightarrow> nat" where
  "strict_buy B p = (\<Sum>b\<leftarrow>B. if \<not> snd (snd b) \<and> p < fst b then fst (snd b) else 0)"

definition strict_sell :: "block list \<Rightarrow> nat \<Rightarrow> nat" where
  "strict_sell B p = (\<Sum>b\<leftarrow>B. if snd (snd b) \<and> p < fst b then fst (snd b) else 0)"

definition at_buy :: "block list \<Rightarrow> nat \<Rightarrow> nat" where
  "at_buy B p = (\<Sum>b\<leftarrow>B. if fst b = p \<and> \<not> snd (snd b) then fst (snd b) else 0)"

definition at_sell :: "block list \<Rightarrow> nat \<Rightarrow> nat" where
  "at_sell B p = (\<Sum>b\<leftarrow>B. if fst b = p \<and> snd (snd b) then fst (snd b) else 0)"

definition bought :: "block list \<Rightarrow> nat list \<Rightarrow> nat" where
  "bought B xs = (\<Sum>i<length B. if \<not> snd (snd (B ! i)) then xs ! i else 0)"

definition sold :: "block list \<Rightarrow> nat list \<Rightarrow> nat" where
  "sold B xs = (\<Sum>i<length B. if snd (snd (B ! i)) then fst (snd (B ! i)) - xs ! i else 0)"

fun buy_at_step :: "nat \<Rightarrow> nat \<Rightarrow> block list \<Rightarrow> nat list" where
  "buy_at_step p left [] = []"
| "buy_at_step p left (b # B) =
     (if fst b = p \<and> \<not> snd (snd b)
      then min left (fst (snd b)) # buy_at_step p (left - fst (snd b)) B
      else 0 # buy_at_step p left B)"

fun sell_at_step :: "nat \<Rightarrow> nat \<Rightarrow> block list \<Rightarrow> nat list" where
  "sell_at_step p rem [] = []"
| "sell_at_step p rem (b # B) =
     (if fst b = p \<and> snd (snd b)
      then min rem (fst (snd b)) # sell_at_step p (rem - fst (snd b)) B
      else 0 # sell_at_step p rem B)"

definition side_fills :: "nat \<Rightarrow> nat \<Rightarrow> block list \<Rightarrow> nat list" where
  "side_fills p left B =
     (let bf = buy_at_step p left B;
          sf = rev (sell_at_step p (left - at_buy B p) (rev B))
      in map (\<lambda>i. (if p < fst (B ! i) then fst (snd (B ! i)) else 0) + bf ! i + sf ! i)
             [0..<length B])"

lemma strict_split: "strict B p = strict_buy B p + strict_sell B p"
  by (induction B) (auto simp add: strict_buy_def strict_sell_def)

lemma offered_split: "offered B = strict_sell B p + sell_supply B p"
  by (induction B) (auto simp add: strict_sell_def sell_supply_def)

lemma buy_demand_split: "buy_demand B p = strict_buy B p + at_buy B p"
  by (induction B) (auto simp add: buy_demand_def strict_buy_def at_buy_def)

lemma at_price_split: "at_price B p = at_buy B p + at_sell B p"
  by (induction B) (auto simp add: at_buy_def at_sell_def)

lemma at_sell_append: "at_sell (B1 @ B2) p = at_sell B1 p + at_sell B2 p"
  by (simp add: at_sell_def)

lemma at_sell_rev [simp]: "at_sell (rev B) p = at_sell B p"
  by (induction B) (simp_all add: at_sell_def)

lemma length_buy_at_step [simp]: "length (buy_at_step p left B) = length B"
  by (induction B arbitrary: left) auto

lemma length_sell_at_step [simp]: "length (sell_at_step p rem B) = length B"
  by (induction B arbitrary: rem) auto

lemma buy_at_step_nth:
  "i < length B \<Longrightarrow>
     (if fst (B ! i) = p \<and> \<not> snd (snd (B ! i))
      then buy_at_step p left B ! i \<le> fst (snd (B ! i))
      else buy_at_step p left B ! i = 0)"
proof (induction B arbitrary: left i)
  case Nil
  then show ?case by simp
next
  case (Cons b B)
  then show ?case by (cases i) auto
qed

lemma sell_at_step_nth:
  "i < length B \<Longrightarrow>
     (if fst (B ! i) = p \<and> snd (snd (B ! i))
      then sell_at_step p rem B ! i \<le> fst (snd (B ! i))
      else sell_at_step p rem B ! i = 0)"
proof (induction B arbitrary: rem i)
  case Nil
  then show ?case by simp
next
  case (Cons b B)
  then show ?case by (cases i) auto
qed

lemma sum_buy_at_step: "sum_list (buy_at_step p left B) = min left (at_buy B p)"
proof (induction B arbitrary: left)
  case Nil
  then show ?case by (simp add: at_buy_def)
next
  case (Cons b B)
  show ?case
  proof (cases "fst b = p \<and> \<not> snd (snd b)")
    case True
    have "sum_list (buy_at_step p left (b # B)) = min left (fst (snd b)) + min (left - fst (snd b)) (at_buy B p)"
      using Cons.IH[of "left - fst (snd b)"] True by simp
    also have "\<dots> = min left (at_buy (b # B) p)"
      using True by (simp add: at_buy_def min_def; arith)
    finally show ?thesis .
  next
    case False
    then show ?thesis using Cons.IH[of left] by (auto simp add: at_buy_def)
  qed
qed

lemma sum_sell_at_step: "sum_list (sell_at_step p rem B) = min rem (at_sell B p)"
proof (induction B arbitrary: rem)
  case Nil
  then show ?case by (simp add: at_sell_def)
next
  case (Cons b B)
  show ?case
  proof (cases "fst b = p \<and> snd (snd b)")
    case True
    have "sum_list (sell_at_step p rem (b # B)) = min rem (fst (snd b)) + min (rem - fst (snd b)) (at_sell B p)"
      using Cons.IH[of "rem - fst (snd b)"] True by simp
    also have "\<dots> = min rem (at_sell (b # B) p)"
      using True by (simp add: at_sell_def min_def; arith)
    finally show ?thesis .
  next
    case False
    then show ?thesis using Cons.IH[of rem] by (auto simp add: at_sell_def)
  qed
qed

lemma side_fills_length [simp]: "length (side_fills p left B) = length B"
  by (simp add: side_fills_def Let_def)

lemma side_fills_demand:
  assumes i: "i < length B"
  shows "demands (B ! i) p (side_fills p left B ! i)"
proof -
  let ?rem = "left - at_buy B p"
  let ?j = "length B - Suc i"
  have j: "?j < length (rev B)" using i by simp
  have rj: "rev B ! ?j = B ! i" using i by (simp add: rev_nth)
  have sf_i: "rev (sell_at_step p ?rem (rev B)) ! i = sell_at_step p ?rem (rev B) ! ?j"
    using i by (simp add: rev_nth)
  from buy_at_step_nth[OF i, of p left] sell_at_step_nth[OF j, of p ?rem]
  show ?thesis
    using i rj sf_i by (auto simp add: side_fills_def Let_def demands_def split: if_splits)
qed

lemma sum_list_upt: "(\<Sum>i\<leftarrow>[0..<n]. f i) = (\<Sum>i<n. f i)"
  by (induction n) simp_all

lemma sum_side_fills:
  "sum_list (side_fills p left B) = strict B p + min left (at_price B p)"
proof -
  let ?bf = "buy_at_step p left B"
  let ?sf = "rev (sell_at_step p (left - at_buy B p) (rev B))"
  have s_st: "(\<Sum>i<length B. if p < fst (B ! i) then fst (snd (B ! i)) else 0) = strict B p"
    unfolding strict_def by (rule sym[OF sum_list_map_nth])
  have s_bf: "(\<Sum>i<length B. ?bf ! i) = min left (at_buy B p)"
    using sum_list_map_nth[of "\<lambda>x. x" ?bf] sum_buy_at_step[of p left B] by simp
  have s_sf: "(\<Sum>i<length B. ?sf ! i) = min (left - at_buy B p) (at_sell B p)"
    using sum_list_map_nth[of "\<lambda>x. x" ?sf] sum_sell_at_step[of p "left - at_buy B p" "rev B"] by simp
  have "sum_list (side_fills p left B)
      = (\<Sum>i<length B. (if p < fst (B ! i) then fst (snd (B ! i)) else 0))
        + (\<Sum>i<length B. ?bf ! i) + (\<Sum>i<length B. ?sf ! i)"
    by (simp add: side_fills_def Let_def sum_list_upt sum.distrib)
  also have "\<dots> = strict B p + (min left (at_buy B p) + min (left - at_buy B p) (at_sell B p))"
    by (simp add: s_st s_bf s_sf)
  also have "min left (at_buy B p) + min (left - at_buy B p) (at_sell B p) = min left (at_price B p)"
    unfolding at_price_split by (simp add: min_def; arith)
  finally show ?thesis .
qed

lemma equilibrium_trade_balance_and_bound:
  assumes len: "length ys = length B"
    and dem: "\<forall>i<length B. demands (B ! i) p (ys ! i)"
    and con: "sum_list ys = offered B"
  shows "sold B ys = bought B ys"
    and "bought B ys \<le> min (buy_demand B p) (sell_supply B p)"
proof -
  have le_q: "ys ! i \<le> fst (snd (B ! i))" if "i < length B" for i
    using dem that by (auto simp add: demands_def split: if_splits)
  have ys_sum: "sum_list ys = (\<Sum>i<length B. ys ! i)"
    using len sum_list_map_nth[of "\<lambda>x. x" ys] by simp
  have off_sum: "offered B = (\<Sum>i<length B. if snd (snd (B ! i)) then fst (snd (B ! i)) else 0)"
    unfolding offered_def by (rule sum_list_map_nth)
  have split_ys: "(\<Sum>i<length B. ys ! i)
      = bought B ys + (\<Sum>i<length B. if snd (snd (B ! i)) then ys ! i else 0)"
    unfolding bought_def by (subst sum.distrib[symmetric]) (intro sum.cong refl, auto)
  have split_off: "offered B
      = sold B ys + (\<Sum>i<length B. if snd (snd (B ! i)) then ys ! i else 0)"
    unfolding off_sum sold_def
    by (subst sum.distrib[symmetric]) (intro sum.cong refl, use le_q in auto)
  show bal: "sold B ys = bought B ys"
    using con ys_sum split_ys split_off by linarith
  have b_le: "bought B ys \<le> buy_demand B p"
  proof -
    have bd: "buy_demand B p = (\<Sum>i<length B. if \<not> snd (snd (B ! i)) \<and> p \<le> fst (B ! i) then fst (snd (B ! i)) else 0)"
      unfolding buy_demand_def by (rule sum_list_map_nth)
    show ?thesis
      unfolding bought_def bd
      by (rule sum_mono) (use dem in \<open>auto simp add: demands_def split: if_splits\<close>)
  qed
  have s_le: "sold B ys \<le> sell_supply B p"
  proof -
    have ss: "sell_supply B p = (\<Sum>i<length B. if snd (snd (B ! i)) \<and> fst (B ! i) \<le> p then fst (snd (B ! i)) else 0)"
      unfolding sell_supply_def by (rule sum_list_map_nth)
    show ?thesis
      unfolding sold_def ss
      by (rule sum_mono) (use dem in \<open>auto simp add: demands_def split: if_splits\<close>)
  qed
  show "bought B ys \<le> min (buy_demand B p) (sell_supply B p)"
    using bal b_le s_le by simp
qed

theorem side_aware_maximizes_crossing_trade:
  assumes eq: "equilibrium B p"
  defines "xs \<equiv> side_fills p (offered B - strict B p) B"
  shows "length xs = length B"
    and "\<And>i. i < length B \<Longrightarrow> demands (B ! i) p (xs ! i)"
    and "sum_list xs = offered B"
    and "bought B xs = min (buy_demand B p) (sell_supply B p)"
    and "sold B xs = min (buy_demand B p) (sell_supply B p)"
    and "\<And>ys. length ys = length B \<Longrightarrow> (\<forall>i<length B. demands (B ! i) p (ys ! i))
           \<Longrightarrow> sum_list ys = offered B \<Longrightarrow> bought B ys \<le> bought B xs"
proof -
  let ?left = "offered B - strict B p"
  let ?bf = "buy_at_step p ?left B"
  let ?sf = "rev (sell_at_step p (?left - at_buy B p) (rev B))"
  have cl: "strict B p \<le> offered B" and wk: "offered B \<le> weak B p"
    using eq by (simp_all add: equilibrium_iff_interval)
  show len: "length xs = length B"
    by (simp add: xs_def)
  show dem: "demands (B ! i) p (xs ! i)" if "i < length B" for i
    unfolding xs_def by (rule side_fills_demand[OF that])
  have "?left \<le> at_price B p"
    using wk weak_strict[of B p] by linarith
  then show con: "sum_list xs = offered B"
    using cl by (simp add: xs_def sum_side_fills)
  have sf_buy0: "?sf ! i = 0" if i: "i < length B" and nb: "\<not> snd (snd (B ! i))" for i
  proof -
    let ?j = "length B - Suc i"
    have j: "?j < length (rev B)" using i by simp
    have "rev B ! ?j = B ! i" using i by (simp add: rev_nth)
    then show ?thesis
      using i nb sell_at_step_nth[OF j, of p "?left - at_buy B p"] by (simp add: rev_nth)
  qed
  have bf_sell0: "?bf ! i = 0" if i: "i < length B" and sb: "snd (snd (B ! i))" for i
    using buy_at_step_nth[OF i, of p ?left] sb by simp
  have term_eq: "(if \<not> snd (snd (B ! i)) then xs ! i else 0)
      = (if \<not> snd (snd (B ! i)) \<and> p < fst (B ! i) then fst (snd (B ! i)) else 0) + ?bf ! i"
    if i: "i < length B" for i
    using i sf_buy0[OF i] bf_sell0[OF i] by (auto simp add: xs_def side_fills_def Let_def)
  have s_sb: "(\<Sum>i<length B. if \<not> snd (snd (B ! i)) \<and> p < fst (B ! i) then fst (snd (B ! i)) else 0)
      = strict_buy B p"
    unfolding strict_buy_def by (rule sym[OF sum_list_map_nth])
  have s_bf: "(\<Sum>i<length B. ?bf ! i) = min ?left (at_buy B p)"
    using sum_list_map_nth[of "\<lambda>x. x" ?bf] sum_buy_at_step[of p ?left B] by simp
  have sb_le_ss: "strict_buy B p \<le> sell_supply B p"
    and left_eq: "?left = sell_supply B p - strict_buy B p"
    using cl strict_split[of B p] offered_split[of B p] by linarith+
  show b_eq: "bought B xs = min (buy_demand B p) (sell_supply B p)"
  proof -
    have "bought B xs = (\<Sum>i<length B. (if \<not> snd (snd (B ! i)) \<and> p < fst (B ! i) then fst (snd (B ! i)) else 0) + ?bf ! i)"
      unfolding bought_def by (intro sum.cong refl) (use term_eq in simp)
    also have "\<dots> = strict_buy B p + min ?left (at_buy B p)"
      by (simp add: sum.distrib s_sb s_bf)
    also have "\<dots> = min (buy_demand B p) (sell_supply B p)"
      using sb_le_ss left_eq buy_demand_split[of B p] by (simp add: min_def; arith)
    finally show ?thesis .
  qed
  have bal: "sold B xs = bought B xs"
    by (rule equilibrium_trade_balance_and_bound(1)[OF len, of p]) (simp_all add: dem con)
  then show "sold B xs = min (buy_demand B p) (sell_supply B p)"
    by (simp add: b_eq)
  show "bought B ys \<le> bought B xs"
    if "length ys = length B" "\<forall>i<length B. demands (B ! i) p (ys ! i)" "sum_list ys = offered B"
    for ys
    using equilibrium_trade_balance_and_bound(2)[OF that] b_eq by simp
qed

corollary side_aware_at_clearing_price:
  fixes B :: "block list"
  defines "p \<equiv> price B"
  defines "xs \<equiv> side_fills (price B) (offered B - strict B (price B)) B"
  shows "sum_list xs = offered B"
    and "bought B xs = min (buy_demand B p) (sell_supply B p)"
    and "sold B xs = min (buy_demand B p) (sell_supply B p)"
  using side_aware_maximizes_crossing_trade[OF price_equilibrium[of B, THEN conjunct1]]
  by (simp_all add: p_def xs_def)

lemma side_aware_tie_trades:
  shows "side_fills c 1 [(c, 1, True), (c, 1, False)] = [0, 1]"
    and "bought [(c, 1, True), (c, 1, False)] (side_fills c 1 [(c, 1, True), (c, 1, False)]) = 1"
    and "side_fills c 1 [(c, 1, False), (c, 1, True)] = [1, 0]"
    and "bought [(c, 1, False), (c, 1, True)] (side_fills c 1 [(c, 1, False), (c, 1, True)]) = 1"
  by (simp_all add: side_fills_def Let_def at_buy_def bought_def lessThan_Suc numeral_2_eq_2)

end
