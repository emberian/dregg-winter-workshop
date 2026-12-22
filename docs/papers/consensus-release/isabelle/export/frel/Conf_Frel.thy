theory Conf_Frel
  imports
    "HOL-Library.Code_Target_Numeral"
    "Function_Release.Function_Release_Openings"
begin

text \<open>
  The clearing price, the fills of the cheap mode's tie rule and the bisection of
  @{theory Function_Release.Function_Release}, and the openings of the clearing as coded of
  \<open>Function_Release_Openings\<close> (any digit size and any fan), for the tests against the Rust
  port (research/function-release-rs).
\<close>

section \<open>The price, computed\<close>

text \<open>The price is defined as a least number. No block bids above the highest limit, so the
  least price is found among the levels up to it.\<close>

lemma Least_hd_filter:
  assumes "P (m :: nat)"
  shows "(LEAST p. P p) = hd (filter P [0..<Suc m])"
proof -
  define l where "l = (LEAST p. P p)"
  have Pl: "P l" unfolding l_def using assms by (rule LeastI)
  have lm: "l \<le> m" unfolding l_def using assms by (rule Least_le)
  have below: "\<not> P q" if "q < l" for q using that not_less_Least unfolding l_def by blast
  have "[0..<l + (Suc m - l)] = [0..<l] @ [l..<l + (Suc m - l)]" by (rule upt_add_eq_append) simp
  then have "[0..<Suc m] = [0..<l] @ [l..<Suc m]" using lm by simp
  moreover have "[l..<Suc m] = l # [Suc l..<Suc m]" by (rule upt_conv_Cons) (use lm in simp)
  ultimately have "[0..<Suc m] = [0..<l] @ l # [Suc l..<Suc m]" by simp
  moreover have "filter P [0..<l] = []" using below by (simp add: filter_empty_conv)
  ultimately have "filter P [0..<Suc m] = l # filter P [Suc l..<Suc m]" using Pl by simp
  then show ?thesis by (simp add: l_def)
qed

definition top_limit :: "block list \<Rightarrow> nat" where
  "top_limit B = fold max (map fst B) 0"

lemma fold_max_ge: "(a :: nat) \<le> fold max xs a"
proof (induction xs arbitrary: a)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have "max x a \<le> fold max xs (max x a)" by (rule Cons)
  then show ?case by simp
qed

lemma fold_max_mem: "(x :: nat) \<in> set xs \<Longrightarrow> x \<le> fold max xs a"
proof (induction xs arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons y ys)
  show ?case
  proof (cases "x = y")
    case True
    have "max y a \<le> fold max ys (max y a)" by (rule fold_max_ge)
    then show ?thesis using True by simp
  next
    case False
    then have "x \<in> set ys" using Cons.prems by simp
    then have "x \<le> fold max ys (max y a)" by (rule Cons.IH)
    then show ?thesis by simp
  qed
qed

lemma top_limit_ge: "b \<in> set B \<Longrightarrow> fst b \<le> top_limit B"
  unfolding top_limit_def by (rule fold_max_mem) simp

lemma price_code [code]:
  "price B = hd (filter (\<lambda>p. strict B p \<le> offered B) [0..<Suc (top_limit B)])"
proof -
  have "strict B (top_limit B) = 0" by (rule strict_beyond) (simp add: top_limit_ge)
  then have "strict B (top_limit B) \<le> offered B" by simp
  then show ?thesis unfolding price_def by (rule Least_hd_filter)
qed

section \<open>Entry points\<close>

text \<open>A block on the wire: limit, quantity, 1 if it sells.\<close>

definition block_in :: "integer \<times> integer \<times> bool \<Rightarrow> block" where
  "block_in b = (nat_of_integer (fst b), nat_of_integer (fst (snd b)), snd (snd b))"

definition conf_price :: "(integer \<times> integer \<times> bool) list \<Rightarrow> integer" where
  "conf_price B = integer_of_nat (price (map block_in B))"

definition conf_excess :: "(integer \<times> integer \<times> bool) list \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_excess B p = integer_of_int (excess (map block_in B) (nat_of_integer p))"

text \<open>The fills at the price p with \<open>left\<close> units for the blocks at the price.\<close>
definition conf_fills :: "integer \<Rightarrow> integer \<Rightarrow> (integer \<times> integer \<times> bool) list \<Rightarrow> integer list" where
  "conf_fills p left B = map integer_of_nat (fills (nat_of_integer p) (nat_of_integer left) (map block_in B))"

text \<open>The fills of the book at its price: what is left for the blocks at the price is the supply
  less the strict demand (theorem \<open>price_equilibrium\<close> is about exactly this call).\<close>
definition conf_clear :: "(integer \<times> integer \<times> bool) list \<Rightarrow> integer \<times> integer list" where
  "conf_clear B = (let C = map block_in B; p = price C in
     (integer_of_nat p, map integer_of_nat (fills p (offered C - strict C p) C)))"

text \<open>The bisection over k bits of price levels on the sign of the excess: the levels tested
  with the signs found, and the result.\<close>
definition conf_bisect :: "integer \<Rightarrow> (integer \<times> integer \<times> bool) list \<Rightarrow> (integer \<times> bool) list \<times> integer" where
  "conf_bisect k B = (let C = map block_in B;
       r = bisect (\<lambda>p. 0 < excess C p) (nat_of_integer k) 0 (2 ^ nat_of_integer k - 1) in
     (map (\<lambda>(m, s). (integer_of_nat m, s)) (fst r), integer_of_nat (snd r)))"

text \<open>The openings of a whole clearing in the clamp mode (theorem \<open>simout_opens\<close>: the list whose
  values \<open>clearing_view\<close> is about). Input: the field's size, the size of the low digit of a
  comparison mask, the bound of the comparisons, the bits of the price, of a digit and of a
  step, whether orders are unit orders, the opened masked excesses in the order of the levels
  tested, and the book. An entry is (tag, first index, second index or sign).\<close>

definition entry_out :: "row + nat \<times> bool \<Rightarrow> integer \<times> integer \<times> integer" where
  "entry_out e = (case e of
       Inr ps \<Rightarrow> (4, integer_of_nat (fst ps), if snd ps then 1 else 0)
     | Inl r \<Rightarrow> (case r of RA o1 j \<Rightarrow> (0, integer_of_nat o1, integer_of_nat j)
         | RM p \<Rightarrow> (1, integer_of_nat p, 0)
         | TA p i \<Rightarrow> (2, integer_of_nat p, integer_of_nat i)
         | TB p i \<Rightarrow> (3, integer_of_nat p, integer_of_nat i)
         | FA o1 \<Rightarrow> (5, integer_of_nat o1, 0) | FB o1 \<Rightarrow> (6, integer_of_nat o1, 0)
         | RPad o1 \<Rightarrow> (7, integer_of_nat o1, 0) | _ \<Rightarrow> (8, 0, 0)))"

definition tested :: "(row + nat \<times> bool) list \<Rightarrow> nat list" where
  "tested es = concat (map (\<lambda>e. case e of Inr ps \<Rightarrow> [fst ps] | Inl _ \<Rightarrow> []) es)"

definition conf_opens :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> bool \<Rightarrow> integer list
    \<Rightarrow> (integer \<times> integer \<times> bool) list \<Rightarrow> (integer \<times> integer \<times> integer) list" where
  "conf_opens P LL b k g fan unit cs B = (let C = map block_in B;
       run = (\<lambda>cn. opens (nat_of_integer P) (nat_of_integer LL) (int_of_integer b)
          (csplit (nat_of_integer k) (nat_of_integer g)) (\<lambda>w. csplit w (nat_of_integer fan)) unit (length C) cn (price C));
       tab = map_of (zip (tested (run (\<lambda>_. 0))) (map nat_of_integer cs))
     in map entry_out (run (\<lambda>p. case tab p of None \<Rightarrow> 0 | Some c \<Rightarrow> c)))"

export_code conf_price conf_excess conf_fills conf_clear conf_bisect conf_opens
  in SML module_name Conf_Frel file_prefix conf_frel

end
