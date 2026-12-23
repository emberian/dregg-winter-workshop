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

end
