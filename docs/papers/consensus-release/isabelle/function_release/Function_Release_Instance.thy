theory Function_Release_Instance
  imports Function_Release_Clearing Threshold_MLKEM_Release.GF3329
begin

text \<open>
  The locales of \<open>Function_Release\<close> at a concrete shape, so that their assumptions are seen to
  hold somewhere: GF(3329), four members at the points 1..4, threshold 2 (one corrupted member),
  four price levels, and books of at most 1664 units. The coordinates of an order are the four
  levels and the supply.
\<close>

lemma rep_of_nat_gf: "rep_gf (of_nat k) = int k mod 3329"
proof (induction k)
  case 0
  show ?case by (simp add: zero_gf3329.rep_eq)
next
  case (Suc k)
  show ?case by (simp add: plus_gf3329.rep_eq one_gf3329.rep_eq Suc mod_simps)
qed

lemma rep_of_int_gf: "rep_gf (of_int z) = z mod 3329"
proof (cases "0 \<le> z")
  case True
  then obtain n where "z = int n" by (rule nonneg_int_cases)
  then show ?thesis by (simp add: rep_of_nat_gf)
next
  case False
  then obtain n where "z = - int n" by (metis int_cases2 of_nat_0_le_iff)
  then show ?thesis by (simp add: uminus_gf3329.rep_eq rep_of_nat_gf mod_simps)
qed

lemma of_int_gf_inj: "inj_on (of_int :: int \<Rightarrow> gf3329) {- 1664..1664}"
proof (rule inj_onI)
  fix x y :: int
  assume x: "x \<in> {- 1664..1664}" and y: "y \<in> {- 1664..1664}" and e: "(of_int x :: gf3329) = of_int y"
  have "x mod 3329 = y mod 3329" using arg_cong[OF e, of rep_gf] by (simp add: rep_of_int_gf)
  then have "(x + 1664) mod 3329 = (y + 1664) mod 3329" by (rule mod_add_cong) (rule refl)
  moreover have "(x + 1664) mod 3329 = x + 1664" by (rule mod_pos_pos_trivial) (use x in auto)
  moreover have "(y + 1664) mod 3329 = y + 1664" by (rule mod_pos_pos_trivial) (use y in auto)
  ultimately show "x = y" by linarith
qed

lemma four_levels: "{..<(2::nat) ^ 2} = {0, 1, 2, 3}"
  by auto

interpretation ex_block: block_release "\<lambda>i. abs_gf (int i + 1)" 4 2
  "\<lambda>l. Some (odd l, odd (l div 2))" "None :: (bool \<times> bool) option" 2 1664
proof unfold_locales
  show "abs_gf (int j + 1) \<noteq> 0" if "j < 4" for j
    using that by (simp add: zero_gf3329.abs_eq abs_gf_inject)
  show "inj_on (\<lambda>l. Some (odd l, odd (l div 2))) {..<(2::nat) ^ 2}"
    unfolding four_levels by (simp add: inj_on_def)
  show "(None :: (bool \<times> bool) option) \<notin> (\<lambda>l. Some (odd l, odd (l div 2))) ` {..<(2::nat) ^ 2}"
    by auto
  show "inj_on (of_int :: int \<Rightarrow> gf3329) {- 1664..1664}" by (rule of_int_gf_inj)
qed

text \<open>The search as coded on a book of two orders there: a bid of one unit at level 1 and an
  ask of one unit at level 2. Whatever the digit size g and the fan of the steps, it returns
  the price 1, at which nothing trades.\<close>

lemma ex_search:
  "snd (wsearch (\<lambda>p. posi 1664 (ex_block.S.ex (ex_block.orders [(1, 1, False), (2, 1, True)]) p))
     (\<lambda>w. csplit w fan) (csplit 2 g) 0) = 1"
  using ex_block.coded_search_forms[of "[(1, 1, False), (2, 1, True)]" fan g] no_trade_example(1)[of 1 2]
  by simp

section \<open>The clearing\<close>

text \<open>Two orders, four levels in two digits of one bit, the comparison masks in digits of 6 and 6
  bits (53 high digits), quantities below 2^bts with bts at most 3. The rows are numbered.\<close>

fun cod :: "row \<Rightarrow> nat" where
  "cod (RM p) = p * 130"
| "cod (RH p h) = p * 130 + (1 + h)"
| "cod (RLo p l) = p * 130 + (54 + l)"
| "cod (TA p i) = p * 130 + (118 + i)"
| "cod (TB p i) = p * 130 + (120 + i)"
| "cod (TC p i) = p * 130 + (122 + i)"
| "cod (RE o1 j h) = 600 + (o1 * 40 + (j * 2 + h))"
| "cod (RA o1 j) = 600 + (o1 * 40 + (4 + j))"
| "cod (RT o1 j h) = 600 + (o1 * 40 + (6 + j * 2 + h))"
| "cod (RS o1) = 600 + (o1 * 40 + 10)"
| "cod (RQ o1 i) = 600 + (o1 * 40 + (11 + i))"
| "cod (RL o1) = 600 + (o1 * 40 + 14)"
| "cod (RPad o1) = 600 + (o1 * 40 + 15)"
| "cod (FA o1) = 600 + (o1 * 40 + 16)"
| "cod (FB o1) = 600 + (o1 * 40 + 17)"
| "cod (FC o1) = 600 + (o1 * 40 + 18)"

definition dec :: "nat \<Rightarrow> row" where
  "dec m = (if m < 600 then (let p = m div 130; l = m mod 130 in
      if l = 0 then RM p else if l < 54 then RH p (l - 1) else if l < 118 then RLo p (l - 54)
      else if l < 120 then TA p (l - 118) else if l < 122 then TB p (l - 120) else TC p (l - 122))
    else (let o1 = (m - 600) div 40; l = (m - 600) mod 40 in
      if l < 4 then RE o1 (l div 2) (l mod 2) else if l < 6 then RA o1 (l - 4)
      else if l < 10 then RT o1 ((l - 6) div 2) ((l - 6) mod 2) else if l = 10 then RS o1
      else if l < 14 then RQ o1 (l - 11) else if l = 14 then RL o1 else if l = 15 then RPad o1
      else if l = 16 then FA o1 else if l = 17 then FB o1 else FC o1))"

lemma dec_level:
  assumes "p < 4" "l < 130"
  shows "dec (p * 130 + l) = (if l = 0 then RM p else if l < 54 then RH p (l - 1) else if l < 118 then RLo p (l - 54)
      else if l < 120 then TA p (l - 118) else if l < 122 then TB p (l - 120) else TC p (l - 122))"
proof -
  have "(p * 130 + l) div 130 = p" "(p * 130 + l) mod 130 = l" "p * 130 + l < 600" using assms by simp_all
  then show ?thesis by (simp only: dec_def Let_def if_True)
qed

lemma dec_order:
  assumes "l < 40"
  shows "dec (600 + (o1 * 40 + l)) = (if l < 4 then RE o1 (l div 2) (l mod 2) else if l < 6 then RA o1 (l - 4)
      else if l < 10 then RT o1 ((l - 6) div 2) ((l - 6) mod 2) else if l = 10 then RS o1
      else if l < 14 then RQ o1 (l - 11) else if l = 14 then RL o1 else if l = 15 then RPad o1
      else if l = 16 then FA o1 else if l = 17 then FB o1 else FC o1)"
proof -
  have "(600 + (o1 * 40 + l) - 600) div 40 = o1" "(600 + (o1 * 40 + l) - 600) mod 40 = l"
    "(600 + (o1 * 40 + l) < 600) = False" using assms by simp_all
  then show ?thesis by (simp only: dec_def Let_def if_False)
qed

lemma dec_cod:
  assumes r: "isrow 2 [1, 1] bts 53 64 r" and b: "bts \<le> 3"
  shows "dec (cod r) = r"
proof (cases r)
  case (RE o1 j h)
  then have "j = 0 \<or> j = 1" "h = 0 \<or> h = 1" using r by (auto simp add: less_Suc_eq)
  then show ?thesis using dec_order[of "j * 2 + h" o1] RE by auto
next
  case (RT o1 j h)
  then have "j = 0 \<or> j = 1" "h = 0 \<or> h = 1" using r by (auto simp add: less_Suc_eq)
  then show ?thesis using dec_order[of "6 + j * 2 + h" o1] RT by auto
next
  case (RA o1 j)
  then show ?thesis using r dec_order[of "4 + j" o1] by simp
next
  case (RQ o1 i)
  then show ?thesis using r b dec_order[of "11 + i" o1] by simp
next
  case (RM p)
  then show ?thesis using r dec_level[of p 0] by simp
next
  case (RH p h)
  then show ?thesis using r dec_level[of p "1 + h"] by simp
next
  case (RLo p l)
  then show ?thesis using r dec_level[of p "54 + l"] by simp
next
  case (TA p i)
  then show ?thesis using r dec_level[of p "118 + i"] by simp
next
  case (TB p i)
  then show ?thesis using r dec_level[of p "120 + i"] by simp
next
  case (TC p i)
  then show ?thesis using r dec_level[of p "122 + i"] by simp
next
  case (RS o1)
  then show ?thesis using dec_order[of 10 o1] by simp
next
  case (RL o1)
  then show ?thesis using dec_order[of 14 o1] by simp
next
  case (RPad o1)
  then show ?thesis using dec_order[of 15 o1] by simp
next
  case (FA o1)
  then show ?thesis using dec_order[of 16 o1] by simp
next
  case (FB o1)
  then show ?thesis using dec_order[of 17 o1] by simp
next
  case (FC o1)
  then show ?thesis using dec_order[of 18 o1] by simp
qed

lemma cod_lt:
  assumes "isrow 2 [1, 1] bts 53 64 r" "bts \<le> 3"
  shows "cod r < 3329"
  using assms by (cases r) (auto simp add: less_Suc_eq)

lemma ex_clearing:
  assumes "bts \<le> 3"
  shows "clearing (\<lambda>i. abs_gf (int i + 1)) 4 (\<lambda>x. nat (rep_gf x)) 3329 64 53 1664 [1, 1] (\<lambda>w. [w]) bts 2
    (\<lambda>r. abs_gf (int (cod r)))"
proof unfold_locales
  have rp: "0 \<le> rep_gf x" "rep_gf x < 3329" for x using rep_gf[of x] by auto
  show "nat (rep_gf x) < 3329" for x using rp[of x] by linarith
  show "of_nat (nat (rep_gf x)) = x" for x :: gf3329
  proof -
    have "rep_gf (of_nat (nat (rep_gf x))) = rep_gf x" using rp[of x] by (simp add: rep_of_nat_gf rep_of_int_gf)
    then show ?thesis by (simp only: rep_gf_inject)
  qed
  show "a = b" if "a < 3329" "b < 3329" "(of_nat a :: gf3329) = of_nat b" for a b
    using arg_cong[OF that(3), of rep_gf] that(1,2) by (simp add: rep_of_nat_gf)
  show "(of_nat 3329 :: gf3329) = 0"
  proof -
    have "rep_gf (of_nat 3329) = rep_gf 0" by (simp only: rep_of_nat_gf zero_gf3329.rep_eq) simp
    then show ?thesis by (simp only: rep_gf_inject)
  qed
  show "inj_on (\<lambda>r. abs_gf (int (cod r))) {r. isrow 2 [1, 1] bts 53 64 r}"
  proof (rule inj_onI)
    fix r s assume r: "r \<in> {r. isrow 2 [1, 1] bts 53 64 r}" and s: "s \<in> {r. isrow 2 [1, 1] bts 53 64 r}"
      and e: "abs_gf (int (cod r)) = abs_gf (int (cod s))"
    have "cod r = cod s" using e cod_lt[OF _ assms, of r] cod_lt[OF _ assms, of s] r s by (simp add: abs_gf_inject)
    then have "dec (cod r) = dec (cod s)" by simp
    then show "r = s" using dec_cod[OF _ assms, of r] dec_cod[OF _ assms, of s] r s by simp
  qed
qed (use rep_gf in auto)

interpretation ex_units: clearing "\<lambda>i. abs_gf (int i + 1)" 4 2 "\<lambda>x. nat (rep_gf x)" 3329 64 53 1664
  "[1, 1]" "\<lambda>w. [w]" 0 True 2 "\<lambda>r. abs_gf (int (cod r))"
  by (rule ex_clearing) simp

interpretation ex_blocks: clearing "\<lambda>i. abs_gf (int i + 1)" 4 2 "\<lambda>x. nat (rep_gf x)" 3329 64 53 1664
  "[1, 1]" "\<lambda>w. [w]" 3 False 2 "\<lambda>r. abs_gf (int (cod r))"
  by (rule ex_clearing) simp

text \<open>The introduction's two kinds of batch, here at price 1: a bid below the ask, where nothing
  trades, and a bid at the ask, where the unit trades. Any one member's view of the whole
  clearing is the same for both.\<close>

lemma ex_same_view:
  assumes "c < 4"
  shows "bind_spmf (ex_units.world [(1, 1, False), (2, 1, True)])
           (\<lambda>s. map_spmf (ex_block.lview [c] (\<lambda>vs. ex_units.conv (nxt (ex_units.clr {}) vs)) K s) (ex_block.lcoins 1))
       = bind_spmf (ex_units.world [(1, 1, False), (1, 1, True)])
           (\<lambda>s. map_spmf (ex_block.lview [c] (\<lambda>vs. ex_units.conv (nxt (ex_units.clr {}) vs)) K s) (ex_block.lcoins 1))"
proof (rule ex_units.clearing_view)
  show "ex_units.good [(1, 1, False), (2, 1, True)]" "ex_units.good [(1, 1, False), (1, 1, True)]"
    unfolding ex_units.good_def by simp_all
  show "price [(1, 1, False), (1, 1, True)] = price [(1, 1, False), (2, 1, True)]"
    using no_trade_example(1)[of 1 2] tie_order_example(1)[of 1] by simp
qed (use assms in simp_all)

end
