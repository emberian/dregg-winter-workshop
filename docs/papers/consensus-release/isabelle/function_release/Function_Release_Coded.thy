theory Function_Release_Coded
  imports Function_Release
begin

text \<open>
  The price search as the Rust port runs it (pqtr research/function-release-rs, clear.rs,
  \<open>search\<close> and \<open>reach\<close>): the level is written in digits from the top, and inside a digit of w
  bits the search takes steps; a step of s bits splits the remaining digit values 2^s ways and
  opens one sign at the last value of every part but the last. Bisection is s = 1, the 4-way
  search s = 2, the 16-way search s = 4.

  Part 1: one step, one digit, all digits. On a threshold predicate the search returns the
  threshold, the signs it opens are ones up to the part that holds the threshold and zeros after
  it, and the whole run is a function of the threshold. Part 2: the rows the validators hold in
  each digit (units that reached the digit, units already above the price, the digit's
  indicator) are, in the clear, what the excess at the tested level needs, so the tested
  predicate is "this level is below the price". Part 3 joins them with the price of a book.
\<close>

section \<open>One step\<close>

text \<open>\<open>sz\<close> is the size of a part after the split, \<open>lo\<close> the first value still possible.\<close>

definition tests :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "tests s sz lo = map (\<lambda>b. lo + b * sz - 1) [1..<2 ^ s]"

definition above :: "bool list \<Rightarrow> nat" where
  "above signs = length (takeWhile id signs)"

definition kstep :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool list \<times> nat" where
  "kstep Q s sz lo = (let signs = map Q (tests s sz lo) in (signs, lo + above signs * sz))"

text \<open>The code stops with an error when a zero sign is followed by a one.\<close>

definition sign_error :: "bool list \<Rightarrow> bool" where
  "sign_error signs \<longleftrightarrow> True \<in> set (dropWhile id signs)"

lemma split_upt:
  assumes "a < m"
  shows "[1..<m] = [1..<Suc a] @ [Suc a..<m]"
proof -
  have "[1..<Suc a + (m - Suc a)] = [1..<Suc a] @ [Suc a..<Suc a + (m - Suc a)]"
    by (rule upt_add_eq_append) simp
  then show ?thesis using assms by simp
qed

lemma takeWhile_tail: "takeWhile (\<lambda>b. b \<le> a) [Suc a..<m] = []"
  by (cases "Suc a < m") (simp_all add: upt_conv_Cons)

lemma dropWhile_tail: "dropWhile (\<lambda>b. b \<le> a) [Suc a..<m] = [Suc a..<m]"
  by (cases "Suc a < m") (simp_all add: upt_conv_Cons)

lemma takeWhile_le_upt:
  assumes "a < m"
  shows "takeWhile (\<lambda>b. b \<le> a) [1..<m] = [1..<Suc a]"
proof -
  have "takeWhile (\<lambda>b. b \<le> a) ([1..<Suc a] @ [Suc a..<m]) = [1..<Suc a] @ takeWhile (\<lambda>b. b \<le> a) [Suc a..<m]"
    by (rule takeWhile_append2) auto
  then show ?thesis by (simp only: split_upt[OF assms, symmetric] takeWhile_tail append_Nil2)
qed

lemma dropWhile_le_upt:
  assumes "a < m"
  shows "dropWhile (\<lambda>b. b \<le> a) [1..<m] = [Suc a..<m]"
proof -
  have "dropWhile (\<lambda>b. b \<le> a) ([1..<Suc a] @ [Suc a..<m]) = dropWhile (\<lambda>b. b \<le> a) [Suc a..<m]"
    by (rule dropWhile_append2) auto
  then show ?thesis by (simp only: split_upt[OF assms, symmetric] dropWhile_tail)
qed

lemma above_threshold:
  assumes "a < m"
  shows "above (map (\<lambda>b. b \<le> a) [1..<m]) = a"
proof -
  have "takeWhile id (map (\<lambda>b. b \<le> a) [1..<m]) = map (\<lambda>b. b \<le> a) (takeWhile (\<lambda>b. b \<le> a) [1..<m])"
    by (simp add: takeWhile_map o_def)
  then show ?thesis by (simp add: above_def takeWhile_le_upt[OF assms, unfolded One_nat_def])
qed

lemma no_sign_error_threshold:
  assumes "a < m"
  shows "\<not> sign_error (map (\<lambda>b. b \<le> a) [1..<m])"
proof -
  have "dropWhile id (map (\<lambda>b. b \<le> a) [1..<m]) = map (\<lambda>b. b \<le> a) (dropWhile (\<lambda>b. b \<le> a) [1..<m])"
    by (simp add: dropWhile_map o_def)
  then show ?thesis by (auto simp add: sign_error_def dropWhile_le_upt[OF assms, unfolded One_nat_def])
qed

text \<open>A step on a threshold predicate: the signs are ones for the a parts that end below the
  threshold and zeros after them, and the search moves a parts up.\<close>

lemma kstep_threshold:
  assumes Q: "\<And>b. 1 \<le> b \<Longrightarrow> b < 2 ^ s \<Longrightarrow> Q (lo + b * sz - 1) \<longleftrightarrow> b \<le> a"
    and a: "a < 2 ^ s"
  shows "kstep Q s sz lo = (map (\<lambda>b. b \<le> a) [1..<2 ^ s], lo + a * sz)"
proof -
  have "map Q (tests s sz lo) = map (\<lambda>b. b \<le> a) [1..<2 ^ s]"
    unfolding tests_def map_map o_def by (rule map_cong[OF refl]) (rule Q, auto)
  then show ?thesis by (simp only: kstep_def Let_def above_threshold[OF a])
qed

section \<open>One digit\<close>

text \<open>The steps of a digit: \<open>ss\<close> lists their bits, and the digit has \<open>sum_list ss\<close> bits. Before
  a step of s bits the part size is divided by 2^s.\<close>

fun dsearch :: "(nat \<Rightarrow> bool) \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list list \<times> nat" where
  "dsearch Q [] lo = ([], lo)"
| "dsearch Q (s # ss) lo =
     (let r = kstep Q s (2 ^ sum_list ss) lo; r' = dsearch Q ss (snd r)
      in (fst r # fst r', snd r'))"

theorem dsearch_threshold:
  assumes Q: "\<And>h. Q h \<longleftrightarrow> h < d"
  shows "lo \<le> d \<Longrightarrow> d < lo + 2 ^ sum_list ss \<Longrightarrow>
    snd (dsearch Q ss lo) = d \<and> (\<forall>signs \<in> set (fst (dsearch Q ss lo)). \<not> sign_error signs)"
proof (induction ss arbitrary: lo)
  case Nil
  then show ?case by simp
next
  case (Cons s ss)
  define M where "M = (2::nat) ^ sum_list ss"
  define a where "a = (d - lo) div M"
  have M: "0 < M" by (simp add: M_def)
  have "d < lo + 2 ^ s * M" using Cons.prems(2) by (simp add: M_def power_add)
  then have w: "d - lo < 2 ^ s * M" using Cons.prems(1) by linarith
  have a: "a < 2 ^ s" unfolding a_def using w by (rule less_mult_imp_div_less)
  have t: "Q (lo + b * M - 1) \<longleftrightarrow> b \<le> a" if b: "1 \<le> b" for b
  proof -
    have "0 < b * M" using b M by simp
    then have "lo + b * M - 1 < d \<longleftrightarrow> b * M \<le> d - lo" using Cons.prems(1) by linarith
    also have "\<dots> \<longleftrightarrow> b \<le> a" unfolding a_def by (rule less_eq_div_iff_mult_less_eq[OF M, symmetric])
    finally show ?thesis by (simp add: Q)
  qed
  have ks: "kstep Q s M lo = (map (\<lambda>b. b \<le> a) [1..<2 ^ s], lo + a * M)"
  proof (rule kstep_threshold[OF _ a])
    fix b :: nat assume "1 \<le> b" "b < 2 ^ s"
    then show "Q (lo + b * M - 1) \<longleftrightarrow> b \<le> a" using t by simp
  qed
  have am: "a * M \<le> d - lo" unfolding a_def by simp
  have lo': "lo + a * M \<le> d" using am Cons.prems(1) by linarith
  have "d - lo < M + a * M" unfolding a_def by (rule dividend_less_div_times[OF M])
  then have hi': "d < lo + a * M + 2 ^ sum_list ss" using Cons.prems(1) by (simp add: M_def)
  from Cons.IH[OF lo' hi'] have ih: "snd (dsearch Q ss (lo + a * M)) = d"
    "\<forall>signs \<in> set (fst (dsearch Q ss (lo + a * M))). \<not> sign_error signs" by simp_all
  show ?case
    using ih no_sign_error_threshold[OF a] by (simp add: Let_def M_def[symmetric] ks)
qed

section \<open>All digits\<close>

text \<open>\<open>ws\<close> lists the bits of the digits from the top and \<open>stp w\<close> the steps of a digit of w bits.
  \<open>pre\<close> is the number that the digits found so far write. While the digit of w bits is searched
  with R bits below it, the level tested for the digit value h is the last level whose digits
  so far are \<open>pre\<close> and h: (pre 2^w + h + 1) 2^R - 1.\<close>

definition level :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "level R w pre h = (pre * 2 ^ w + h + 1) * 2 ^ R - 1"

fun wsearch :: "(nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> nat list) \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool list list list \<times> nat" where
  "wsearch P stp [] pre = ([], pre)"
| "wsearch P stp (w # ws) pre =
     (let r = dsearch (\<lambda>h. P (level (sum_list ws) w pre h)) (stp w) 0;
          r' = wsearch P stp ws (pre * 2 ^ w + snd r)
      in (fst r # fst r', snd r'))"

lemma level_less:
  "level R w pre h < L \<longleftrightarrow> pre * 2 ^ w + h < L div 2 ^ R"
proof -
  have p: "(0::nat) < 2 ^ R" by simp
  have "1 \<le> (pre * 2 ^ w + h + 1) * (2::nat) ^ R" by (simp add: Suc_leI)
  then have "level R w pre h < L \<longleftrightarrow> (pre * 2 ^ w + h + 1) * 2 ^ R \<le> L"
    unfolding level_def by linarith
  also have "\<dots> \<longleftrightarrow> pre * 2 ^ w + h + 1 \<le> L div 2 ^ R"
    by (rule less_eq_div_iff_mult_less_eq[OF p, symmetric])
  also have "\<dots> \<longleftrightarrow> pre * 2 ^ w + h < L div 2 ^ R" by linarith
  finally show ?thesis .
qed

text \<open>One digit of the search on a threshold predicate: with the digits above right, it finds
  the threshold's next digit.\<close>

lemma digit_found:
  assumes P: "\<And>p. P p \<longleftrightarrow> p < s" and st: "sum_list ss = w"
    and pre: "pre = s div 2 ^ (R + w)"
  shows "snd (dsearch (\<lambda>h. P (level R w pre h)) ss 0) = s div 2 ^ R mod 2 ^ w"
    and "\<forall>signs \<in> set (fst (dsearch (\<lambda>h. P (level R w pre h)) ss 0)). \<not> sign_error signs"
    and "pre * 2 ^ w + s div 2 ^ R mod 2 ^ w = s div 2 ^ R"
proof -
  define A where "A = s div 2 ^ R"
  define d where "d = A mod 2 ^ w"
  have pre': "pre = A div 2 ^ w" unfolding pre A_def by (simp add: power_add div_mult2_eq)
  have A: "A = pre * 2 ^ w + d" unfolding pre' d_def by (rule div_mult_mod_eq[symmetric])
  have Q: "P (level R w pre h) \<longleftrightarrow> h < d" for h
  proof -
    have "P (level R w pre h) \<longleftrightarrow> pre * 2 ^ w + h < A" by (simp add: P level_less A_def)
    also have "\<dots> \<longleftrightarrow> pre * 2 ^ w + h < pre * 2 ^ w + d" by (simp only: A[symmetric])
    finally show ?thesis by simp
  qed
  have "snd (dsearch (\<lambda>h. P (level R w pre h)) ss 0) = d
    \<and> (\<forall>signs \<in> set (fst (dsearch (\<lambda>h. P (level R w pre h)) ss 0)). \<not> sign_error signs)"
    by (rule dsearch_threshold[where d = d]) (use Q st in \<open>simp_all add: d_def\<close>)
  then show "snd (dsearch (\<lambda>h. P (level R w pre h)) ss 0) = s div 2 ^ R mod 2 ^ w"
    and "\<forall>signs \<in> set (fst (dsearch (\<lambda>h. P (level R w pre h)) ss 0)). \<not> sign_error signs"
    by (simp_all add: d_def A_def)
  show "pre * 2 ^ w + s div 2 ^ R mod 2 ^ w = s div 2 ^ R" using A by (simp add: d_def A_def)
qed

theorem wsearch_threshold:
  assumes P: "\<And>p. P p \<longleftrightarrow> p < s"
  shows "(\<And>w. w \<in> set ws \<Longrightarrow> sum_list (stp w) = w) \<Longrightarrow> pre = s div 2 ^ sum_list ws \<Longrightarrow>
    snd (wsearch P stp ws pre) = s
    \<and> (\<forall>run \<in> set (fst (wsearch P stp ws pre)). \<forall>signs \<in> set run. \<not> sign_error signs)"
proof (induction ws arbitrary: pre)
  case Nil
  then show ?case by simp
next
  case (Cons w ws)
  define R where "R = sum_list ws"
  define d where "d = s div 2 ^ R mod 2 ^ w"
  have st: "sum_list (stp w) = w" using Cons.prems(1) by simp
  have pre: "pre = s div 2 ^ (R + w)" using Cons.prems(2) by (simp add: R_def add.commute)
  note dg = digit_found[of P s "stp w" w pre R, OF P st pre, folded d_def]
  have ds: "snd (dsearch (\<lambda>h. P (level R w pre h)) (stp w) 0) = d
    \<and> (\<forall>signs \<in> set (fst (dsearch (\<lambda>h. P (level R w pre h)) (stp w) 0)). \<not> sign_error signs)"
    using dg by blast
  have nx: "pre * 2 ^ w + d = s div 2 ^ sum_list ws" using dg(3) by (simp add: R_def)
  have stp': "\<And>v. v \<in> set ws \<Longrightarrow> sum_list (stp v) = v" using Cons.prems(1) by simp
  from Cons.IH[OF stp' nx]
  have ih: "snd (wsearch P stp ws (pre * 2 ^ w + d)) = s"
    "\<forall>run \<in> set (fst (wsearch P stp ws (pre * 2 ^ w + d))). \<forall>signs \<in> set run. \<not> sign_error signs"
    by simp_all
  show ?case using ds ih by (simp add: Let_def R_def[symmetric])
qed

text \<open>The run is a function of the threshold.\<close>

lemma wsearch_threshold_run:
  assumes "\<And>p. P p \<longleftrightarrow> p < s"
  shows "wsearch P stp ws pre = wsearch (\<lambda>p. p < s) stp ws pre"
proof -
  have "P = (\<lambda>p. p < s)" by (rule ext) (rule assms)
  then show ?thesis by simp
qed

text \<open>The code's \<open>split\<close>: chunks of at most c that sum to the whole. It gives the digits of
  the level (by the digit size) and the steps of a digit (by the fan).\<close>

definition csplit :: "nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "csplit left c = replicate (left div c) c @ (if left mod c = 0 then [] else [left mod c])"

lemma sum_list_csplit: "sum_list (csplit left c) = left"
proof -
  have "left div c * c + left mod c = left" by simp
  then show ?thesis by (auto simp add: csplit_def sum_list_replicate)
qed

section \<open>What the validators hold in each digit\<close>

text \<open>In the clear, for the digits found so far writing \<open>pre\<close> above e bits: the units of a block
  whose digits so far are the price's (\<open>uat\<close>: the code's row \<open>at\<close>), and its units if its
  digits so far are above the price's (\<open>ust\<close>: the code's row \<open>strict\<close>).\<close>

definition uat :: "nat \<Rightarrow> nat \<Rightarrow> block \<Rightarrow> nat" where
  "uat e pre b = (if fst b div 2 ^ e = pre then fst (snd b) else 0)"

definition ust :: "nat \<Rightarrow> nat \<Rightarrow> block \<Rightarrow> nat" where
  "ust e pre b = (if pre < fst b div 2 ^ e then fst (snd b) else 0)"

definition dig :: "nat \<Rightarrow> nat \<Rightarrow> block \<Rightarrow> nat" where
  "dig R w b = fst b div 2 ^ R mod 2 ^ w"

lemma lex_less:
  fixes M :: nat
  assumes "h < M" "y < M"
  shows "pre * M + h < x * M + y \<longleftrightarrow> pre < x \<or> (x = pre \<and> h < y)"
proof (cases "pre < x")
  case True
  then have "Suc pre \<le> x" by simp
  then have "Suc pre * M \<le> x * M" by (rule mult_le_mono1)
  then show ?thesis using True assms by simp
next
  case False
  show ?thesis
  proof (cases "x = pre")
    case True
    then show ?thesis by simp
  next
    case ne: False
    then have "Suc x \<le> pre" using False by simp
    then have "Suc x * M \<le> pre * M" by (rule mult_le_mono1)
    then show ?thesis using False ne assms by simp
  qed
qed

lemma lex_eq:
  fixes M :: nat
  assumes "h < M" "y < M"
  shows "x * M + y = pre * M + h \<longleftrightarrow> x = pre \<and> y = h"
proof
  assume e: "x * M + y = pre * M + h"
  have "\<not> pre * M + h < x * M + y" "\<not> x * M + y < pre * M + h" using e by simp_all
  then have "\<not> (pre < x \<or> (x = pre \<and> h < y))" "\<not> (x < pre \<or> (pre = x \<and> y < h))"
    using lex_less[OF assms, where pre = pre and x = x] lex_less[OF assms(2,1), where pre = x and x = pre] by simp_all
  then show "x = pre \<and> y = h" by auto
qed simp

lemma div_digits: "L div 2 ^ R = L div 2 ^ (R + w) * 2 ^ w + L div 2 ^ R mod (2::nat) ^ w"
  unfolding power_add div_mult2_eq by (rule div_mult_mod_eq[symmetric])

text \<open>The row of digit value h, as the code builds it: the units already above the price, plus
  the units that reached this digit and whose digit is above h. It is the strict demand at the
  tested level.\<close>

theorem coded_row:
  assumes "h < 2 ^ w"
  shows "strict B (level R w pre h)
       = (\<Sum>b\<leftarrow>B. ust (R + w) pre b + (if h < dig R w b then uat (R + w) pre b else 0))"
proof -
  have "(if level R w pre h < fst b then fst (snd b) else 0)
      = ust (R + w) pre b + (if h < dig R w b then uat (R + w) pre b else 0)" for b :: block
  proof -
    have y: "fst b div 2 ^ R mod 2 ^ w < (2::nat) ^ w" by simp
    have "level R w pre h < fst b \<longleftrightarrow> pre * 2 ^ w + h < fst b div 2 ^ (R + w) * 2 ^ w + fst b div 2 ^ R mod 2 ^ w"
      by (simp only: level_less div_digits[of "fst b" R w, symmetric])
    also have "\<dots> \<longleftrightarrow> pre < fst b div 2 ^ (R + w) \<or> (fst b div 2 ^ (R + w) = pre \<and> h < fst b div 2 ^ R mod 2 ^ w)"
      by (rule lex_less[OF assms y])
    finally show ?thesis by (auto simp add: ust_def uat_def dig_def)
  qed
  then show ?thesis by (simp add: strict_def)
qed

text \<open>After the digit is found to be d, the two rows for the next digit are what the code makes
  of them: \<open>at\<close> becomes the entry d of the digit's row, and \<open>strict\<close> gains the entries above d.\<close>

theorem coded_at_next:
  assumes "d < 2 ^ w"
  shows "uat R (pre * 2 ^ w + d) b = (if dig R w b = d then uat (R + w) pre b else 0)"
proof -
  have y: "fst b div 2 ^ R mod 2 ^ w < (2::nat) ^ w" by simp
  have "fst b div 2 ^ R = pre * 2 ^ w + d \<longleftrightarrow> fst b div 2 ^ (R + w) = pre \<and> fst b div 2 ^ R mod 2 ^ w = d"
    using lex_eq[OF assms y, where x = "fst b div 2 ^ (R + w)" and pre = pre] by (simp only: div_digits[of "fst b" R w, symmetric])
  then show ?thesis by (auto simp add: uat_def dig_def)
qed

theorem coded_strict_next:
  assumes "d < 2 ^ w"
  shows "ust R (pre * 2 ^ w + d) b = ust (R + w) pre b + (if d < dig R w b then uat (R + w) pre b else 0)"
proof -
  have y: "fst b div 2 ^ R mod 2 ^ w < (2::nat) ^ w" by simp
  have "pre * 2 ^ w + d < fst b div 2 ^ R \<longleftrightarrow> pre < fst b div 2 ^ (R + w) \<or> (fst b div 2 ^ (R + w) = pre \<and> d < fst b div 2 ^ R mod 2 ^ w)"
    using lex_less[OF assms y, where x = "fst b div 2 ^ (R + w)" and pre = pre] by (simp only: div_digits[of "fst b" R w, symmetric])
  then show ?thesis by (auto simp add: ust_def uat_def dig_def)
qed

text \<open>Before the first digit every unit has reached it and none is above; after the last digit
  the rows are the units at the price and the units above it, which is what the fills use.\<close>

lemma coded_first: "fst b < 2 ^ k \<Longrightarrow> uat k 0 b = fst (snd b) \<and> ust k 0 b = 0"
  by (simp add: uat_def ust_def)

lemma coded_last:
  "(\<Sum>b\<leftarrow>B. uat 0 p b) = at_price B p" "(\<Sum>b\<leftarrow>B. ust 0 p b) = strict B p"
  by (simp_all add: uat_def ust_def at_price_def strict_def)

section \<open>The search as coded finds the price\<close>

context block_release
begin

text \<open>The digits \<open>ws\<close> cover the k bits of the level. Whatever the digit sizes and the steps
  inside a digit, the search returns the price, never meets signs that no price explains, and
  its run is the run on "the level is below the price".\<close>

theorem coded_search_finds_price:
  assumes B: "\<forall>b\<in>set B. fst b < 2 ^ k" "int (units_total B) \<le> bound"
    and ws: "sum_list ws = k" and stp: "\<And>w. w \<in> set ws \<Longrightarrow> sum_list (stp w) = w"
  shows "snd (wsearch (\<lambda>p. posi bound (S.ex (orders B) p)) stp ws 0) = price B"
    and "\<forall>run \<in> set (fst (wsearch (\<lambda>p. posi bound (S.ex (orders B) p)) stp ws 0)). \<forall>signs \<in> set run. \<not> sign_error signs"
    and "wsearch (\<lambda>p. posi bound (S.ex (orders B) p)) stp ws 0 = wsearch (\<lambda>p. p < price B) stp ws 0"
proof -
  have thr: "posi bound (S.ex (orders B) p) \<longleftrightarrow> p < price B" for p by (rule sign_is_threshold[OF B])
  have "price B < 2 ^ k" by (rule price_lt) (use B(1) in auto)
  then have pre: "0 = price B div 2 ^ sum_list ws" by (simp add: ws)
  from wsearch_threshold[where P = "\<lambda>p. posi bound (S.ex (orders B) p)" and s = "price B" and ws = ws
      and stp = stp and pre = 0, OF thr stp pre]
  show "snd (wsearch (\<lambda>p. posi bound (S.ex (orders B) p)) stp ws 0) = price B"
    and "\<forall>run \<in> set (fst (wsearch (\<lambda>p. posi bound (S.ex (orders B) p)) stp ws 0)). \<forall>signs \<in> set run. \<not> sign_error signs"
    by simp_all
  show "wsearch (\<lambda>p. posi bound (S.ex (orders B) p)) stp ws 0 = wsearch (\<lambda>p. p < price B) stp ws 0"
    by (rule wsearch_threshold_run) (rule thr)
qed

text \<open>The three forms of the code: digits of g bits and steps of \<open>fan\<close> bits (1 is bisection, 2
  the 4-way search, 4 the 16-way search).\<close>

corollary coded_search_forms:
  assumes B: "\<forall>b\<in>set B. fst b < 2 ^ k" "int (units_total B) \<le> bound"
  shows "snd (wsearch (\<lambda>p. posi bound (S.ex (orders B) p)) (\<lambda>w. csplit w fan) (csplit k g) 0) = price B"
  by (rule coded_search_finds_price(1)[OF B]) (simp_all add: sum_list_csplit)

end

end
