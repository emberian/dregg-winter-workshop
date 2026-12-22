theory Function_Release
  imports Consensus_Release_A.Linear_Release
begin

text \<open>
  Function release of a clearing price (pqtr research/function-release: frel.py, PROOF.md).

  Orders are blocks of positive dots: q units at one limit L, and q units of supply if the
  order sells. The validators hold degree-(t-1) Shamir shares of every order and find the price
  by bisection on the sign of the excess (strict demand minus supply). Each step opens the
  excess at the midpoint plus a fresh shared mask, and then the sign.

  Part 1 is about the bisection over a threshold predicate. Part 2 is the one-good market:
  the price the search looks for is the least equilibrium price, at least one order sits at it
  when it is positive, and the tie rule of the cheap fill mode gives an equilibrium allocation.
  Part 3 is information-theoretic: the joint distribution of the corrupted members' shares of
  every order and every mask, every member's post of every masked opening, and the opened
  signs depends on the orders only through the sequence of signs. Part 4 joins them: for books
  of blocks the signs are a function of the price, so the view of the search depends only on
  the price.

  The comparison gadget that turns a masked opening into a sign (L25's C3 tables) is not
  modelled here: the opened sign is taken as given. PROOF.md, Lemma 5, shows its own openings
  are uniform and independent of its input.
\<close>

section \<open>Bisection over a threshold predicate\<close>

fun bisect :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> bool) list \<times> nat" where
  "bisect P 0 lo hi = ([], lo)"
| "bisect P (Suc k) lo hi =
     (let mid = (lo + hi) div 2;
          r = (if P mid then bisect P k (Suc mid) hi else bisect P k lo mid)
      in ((mid, P mid) # fst r, snd r))"

lemma length_bisect [simp]: "length (fst (bisect P k lo hi)) = k"
  by (induction k arbitrary: lo hi) (simp_all add: Let_def split: if_split)

theorem bisect_threshold:
  assumes P: "\<And>p. P p \<longleftrightarrow> p < s" and "lo \<le> s" "s \<le> hi" "hi - lo < 2 ^ k"
  shows "snd (bisect P k lo hi) = s"
  using assms(2-4)
proof (induction k arbitrary: lo hi)
  case 0
  then show ?case by simp
next
  case (Suc k)
  define mid where "mid = (lo + hi) div 2"
  define K where "K = (2::nat) ^ k"
  have w: "hi - lo < 2 * K" using Suc.prems(3) by (simp add: K_def)
  have m: "2 * mid \<le> lo + hi" "lo + hi \<le> 2 * mid + 1" unfolding mid_def by presburger+
  show ?case
  proof (cases "mid < s")
    case True
    have "hi - Suc mid < K" using w m True Suc.prems by linarith
    then have "snd (bisect P k (Suc mid) hi) = s"
      using Suc.IH[of "Suc mid" hi] True Suc.prems by (simp add: K_def)
    moreover have "P mid" using True P by simp
    ultimately show ?thesis by (simp add: Let_def mid_def[symmetric])
  next
    case False
    have "mid - lo < K" using w m Suc.prems by linarith
    then have "snd (bisect P k lo mid) = s"
      using Suc.IH[of lo mid] False Suc.prems by (simp add: K_def)
    moreover have "\<not> P mid" using False P by simp
    ultimately show ?thesis by (simp add: Let_def mid_def[symmetric])
  qed
qed

text \<open>A threshold predicate is determined by its threshold, so the whole run is.\<close>

lemma bisect_threshold_run:
  assumes "\<And>p. P p \<longleftrightarrow> p < s"
  shows "bisect P k lo hi = bisect (\<lambda>p. p < s) k lo hi"
proof -
  have "P = (\<lambda>p. p < s)" by (rule ext) (rule assms)
  then show ?thesis by simp
qed

section \<open>Books of blocks in one good\<close>

text \<open>A block is (limit, quantity, sells). It bids for its quantity at its limit; a selling
  block also brings its quantity as supply, so its bid is the buy-back of its own units.\<close>

type_synonym block = "nat \<times> nat \<times> bool"

definition strict :: "block list \<Rightarrow> nat \<Rightarrow> nat" where
  "strict B p = (\<Sum>b\<leftarrow>B. if p < fst b then fst (snd b) else 0)"

definition weak :: "block list \<Rightarrow> nat \<Rightarrow> nat" where
  "weak B p = (\<Sum>b\<leftarrow>B. if p \<le> fst b then fst (snd b) else 0)"

definition at_price :: "block list \<Rightarrow> nat \<Rightarrow> nat" where
  "at_price B p = (\<Sum>b\<leftarrow>B. if fst b = p then fst (snd b) else 0)"

definition offered :: "block list \<Rightarrow> nat" where
  "offered B = (\<Sum>b\<leftarrow>B. if snd (snd b) then fst (snd b) else 0)"

definition units_total :: "block list \<Rightarrow> nat" where
  "units_total B = (\<Sum>b\<leftarrow>B. fst (snd b))"

definition excess :: "block list \<Rightarrow> nat \<Rightarrow> int" where
  "excess B p = int (strict B p) - int (offered B)"

definition price :: "block list \<Rightarrow> nat" where
  "price B = (LEAST p. strict B p \<le> offered B)"

lemma strict_simps [simp]:
  "strict [] p = 0" "strict (b # B) p = (if p < fst b then fst (snd b) else 0) + strict B p"
  by (simp_all add: strict_def)

lemma weak_simps [simp]:
  "weak [] p = 0" "weak (b # B) p = (if p \<le> fst b then fst (snd b) else 0) + weak B p"
  by (simp_all add: weak_def)

lemma at_price_simps [simp]:
  "at_price [] p = 0" "at_price (b # B) p = (if fst b = p then fst (snd b) else 0) + at_price B p"
  by (simp_all add: at_price_def)

lemma supply_simps [simp]:
  "offered [] = 0" "offered (b # B) = (if snd (snd b) then fst (snd b) else 0) + offered B"
  by (simp_all add: offered_def)

lemma units_total_simps [simp]:
  "units_total [] = 0" "units_total (b # B) = fst (snd b) + units_total B"
  by (simp_all add: units_total_def)

lemma sum_list_map_nth: "(\<Sum>x\<leftarrow>xs. f x) = (\<Sum>i<length xs. f (xs ! i))"
  by (induction xs) (simp_all add: sum.lessThan_Suc_shift del: sum.lessThan_Suc)

text \<open>Demand of one block at price p: all of it above its limit, any part at its limit,
  nothing below. An equilibrium price is one with fills in every block's demand that add up
  to the supply (\<open>offered\<close>).\<close>

definition demands :: "block \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "demands b p x \<longleftrightarrow> (if p < fst b then x = fst (snd b) else if p = fst b then x \<le> fst (snd b) else x = 0)"

definition equilibrium :: "block list \<Rightarrow> nat \<Rightarrow> bool" where
  "equilibrium B p \<longleftrightarrow> (\<exists>xs. length xs = length B \<and> (\<forall>i<length B. demands (B ! i) p (xs ! i))
     \<and> sum_list xs = offered B)"

lemma strict_antimono: "p \<le> p' \<Longrightarrow> strict B p' \<le> strict B p"
  by (induction B) auto

lemma weak_strict: "weak B p = strict B p + at_price B p"
  by (induction B) auto

lemma weak_Suc: "weak B (Suc p) = strict B p"
  by (induction B) auto

lemma strict_le_total: "strict B p \<le> units_total B"
  by (induction B) auto

lemma supply_le_total: "offered B \<le> units_total B"
  by (induction B) auto

lemma supply_le_weak0: "offered B \<le> weak B 0"
  by (induction B) auto

lemma strict_beyond: "\<forall>b\<in>set B. fst b \<le> p \<Longrightarrow> strict B p = 0"
  by (induction B) auto

lemma price_exists: "\<exists>p. strict B p \<le> offered B"
proof
  have "fst b \<le> (\<Sum>b\<leftarrow>B. fst b)" if "b \<in> set B" for b
    using that by (induction B) auto
  then have "\<forall>b\<in>set B. fst b \<le> (\<Sum>b\<leftarrow>B. fst b)" by blast
  then show "strict B (\<Sum>b\<leftarrow>B. fst b) \<le> offered B" using strict_beyond by simp
qed

lemma price_clears: "strict B (price B) \<le> offered B"
  unfolding price_def using price_exists by (rule LeastI_ex)

lemma price_least: "strict B p \<le> offered B \<Longrightarrow> price B \<le> p"
  unfolding price_def by (rule Least_le)

lemma price_below: "p < price B \<Longrightarrow> offered B < strict B p"
  using price_least[of B p] by linarith

text \<open>The sign of the excess is a threshold predicate whose threshold is the price.\<close>

theorem sign_threshold: "0 < excess B p \<longleftrightarrow> p < price B"
proof
  assume "0 < excess B p"
  then have ns: "\<not> strict B p \<le> offered B" by (simp add: excess_def)
  show "p < price B"
  proof (rule ccontr)
    assume "\<not> p < price B"
    then have "strict B p \<le> strict B (price B)" using strict_antimono[of "price B" p B] by simp
    then show False using ns price_clears[of B] by linarith
  qed
next
  assume a: "p < price B"
  show "0 < excess B p" using price_below[OF a] by (simp add: excess_def)
qed

lemma price_lt:
  assumes "\<forall>b\<in>set B. fst b < N" "0 < N"
  shows "price B < N"
proof -
  have "strict B (N - 1) = 0" by (rule strict_beyond) (use assms in auto)
  then have "price B \<le> N - 1" using price_least[of B "N - 1"] by simp
  then show ?thesis using assms(2) by linarith
qed

subsection \<open>The price is the least equilibrium price\<close>

lemma equilibrium_interval:
  assumes "equilibrium B p"
  shows "strict B p \<le> offered B \<and> offered B \<le> weak B p"
proof -
  obtain xs where xs: "length xs = length B" "\<forall>i<length B. demands (B ! i) p (xs ! i)" "sum_list xs = offered B"
    using assms by (auto simp add: equilibrium_def)
  have lo: "(if p < fst (B ! i) then fst (snd (B ! i)) else 0) \<le> xs ! i" if "i < length B" for i
    using xs(2) that by (auto simp add: demands_def split: if_splits)
  have hi: "xs ! i \<le> (if p \<le> fst (B ! i) then fst (snd (B ! i)) else 0)" if "i < length B" for i
    using xs(2) that by (auto simp add: demands_def split: if_splits)
  have s: "sum_list xs = (\<Sum>i<length B. xs ! i)"
    using xs(1) sum_list_map_nth[of "\<lambda>x. x" xs] by simp
  have st: "strict B p = (\<Sum>i<length B. if p < fst (B ! i) then fst (snd (B ! i)) else 0)"
    unfolding strict_def by (rule sum_list_map_nth)
  have wk: "weak B p = (\<Sum>i<length B. if p \<le> fst (B ! i) then fst (snd (B ! i)) else 0)"
    unfolding weak_def by (rule sum_list_map_nth)
  have "strict B p \<le> sum_list xs" unfolding st s by (rule sum_mono) (simp add: lo)
  moreover have "sum_list xs \<le> weak B p" unfolding wk s by (rule sum_mono) (simp add: hi)
  ultimately show ?thesis using xs(3) by simp
qed

text \<open>The tie rule of the cheap fill mode: blocks above the price are filled, blocks at the
  price are filled in batch (ticket) order while the units left last; \<open>left\<close> starts as the
  supply minus the strict demand. A block at the price is filled min(max(turn, 0), q), where its
  turn is \<open>left\<close> minus the units at the price ahead of it; with truncated subtraction that is
  the recursion below.\<close>

fun fills :: "nat \<Rightarrow> nat \<Rightarrow> block list \<Rightarrow> nat list" where
  "fills p left [] = []"
| "fills p left (b # B) =
     (if p < fst b then fst (snd b) # fills p left B
      else if p = fst b then min left (fst (snd b)) # fills p (left - fst (snd b)) B
      else 0 # fills p left B)"

lemma length_fills [simp]: "length (fills p left B) = length B"
  by (induction B arbitrary: left) auto

lemma fills_demand: "i < length B \<Longrightarrow> demands (B ! i) p (fills p left B ! i)"
proof (induction B arbitrary: left i)
  case Nil
  then show ?case by simp
next
  case (Cons b B)
  then show ?case by (cases i) (auto simp add: demands_def)
qed

lemma sum_fills: "sum_list (fills p left B) = strict B p + min left (at_price B p)"
proof (induction B arbitrary: left)
  case Nil
  then show ?case by simp
next
  case (Cons b B)
  obtain L u s where b: "b = (L, u, s)" by (cases b) auto
  show ?case
  proof (cases "p < L")
    case True
    then show ?thesis using Cons.IH[of left] by (simp add: b)
  next
    case nlt: False
    show ?thesis
    proof (cases "p = L")
      case True
      have "sum_list (fills p left (b # B)) = min left u + (strict B p + min (left - u) (at_price B p))"
        using Cons.IH[of "left - u"] True by (simp add: b)
      also have "\<dots> = strict (b # B) p + min left (at_price (b # B) p)"
        using True by (simp add: b min_def; arith)
      finally show ?thesis .
    next
      case False
      then show ?thesis using Cons.IH[of left] nlt by (simp add: b)
    qed
  qed
qed

text \<open>Any price in the interval is an equilibrium price: the tie rule's fills are in every
  block's demand and add up to the supply.\<close>

lemma interval_equilibrium:
  assumes cl: "strict B p \<le> offered B" and wk: "offered B \<le> weak B p"
  shows "equilibrium B p" and "sum_list (fills p (offered B - strict B p) B) = offered B"
proof -
  have "offered B - strict B p \<le> at_price B p" using wk weak_strict[of B p] by linarith
  then have mn: "min (offered B - strict B p) (at_price B p) = offered B - strict B p" by (rule min_absorb1)
  show s: "sum_list (fills p (offered B - strict B p) B) = offered B"
    using cl by (simp add: sum_fills mn)
  show "equilibrium B p"
    unfolding equilibrium_def by (rule exI[of _ "fills p (offered B - strict B p) B"]) (simp add: fills_demand s)
qed

theorem equilibrium_iff_interval:
  "equilibrium B p \<longleftrightarrow> strict B p \<le> offered B \<and> offered B \<le> weak B p"
proof
  assume "equilibrium B p"
  then show "strict B p \<le> offered B \<and> offered B \<le> weak B p" by (rule equilibrium_interval)
next
  assume "strict B p \<le> offered B \<and> offered B \<le> weak B p"
  then show "equilibrium B p" using interval_equilibrium(1) by blast
qed

theorem price_equilibrium:
  "equilibrium B (price B) \<and> sum_list (fills (price B) (offered B - strict B (price B)) B) = offered B"
proof -
  let ?p = "price B"
  have cl: "strict B ?p \<le> offered B" by (rule price_clears)
  have wk: "offered B \<le> weak B ?p"
  proof (cases ?p)
    case 0
    then show ?thesis using supply_le_weak0[of B] by simp
  next
    case (Suc p)
    then have "offered B < strict B p" using price_below[of p B] by simp
    then show ?thesis using Suc by (simp add: weak_Suc)
  qed
  from interval_equilibrium[OF cl wk] show ?thesis by simp
qed

theorem price_least_equilibrium:
  "equilibrium B (price B) \<and> (\<forall>p. equilibrium B p \<longrightarrow> price B \<le> p)"
  using price_equilibrium[of B] equilibrium_interval[of B] price_least[of B] by blast

text \<open>Some order sits at the price: above the floor, the units bid exactly at the price are
  positive.\<close>

lemma at_price_zero: "\<forall>b\<in>set B. fst b = x \<longrightarrow> fst (snd b) = 0 \<Longrightarrow> at_price B x = 0"
  by (induction B) auto

theorem order_at_price:
  assumes "0 < price B"
  shows "0 < at_price B (price B)" and "\<exists>b\<in>set B. fst b = price B \<and> 0 < fst (snd b)"
proof -
  obtain p where p: "price B = Suc p" using assms by (cases "price B") auto
  have "offered B < strict B p" using price_below[of p B] p by simp
  moreover have "strict B p = strict B (price B) + at_price B (price B)"
    using p weak_Suc[of B p] weak_strict[of B "price B"] by simp
  ultimately show a: "0 < at_price B (price B)" using price_clears[of B] by linarith
  show "\<exists>b\<in>set B. fst b = price B \<and> 0 < fst (snd b)"
  proof (rule ccontr)
    assume na: "\<not> (\<exists>b\<in>set B. fst b = price B \<and> 0 < fst (snd b))"
    have "at_price B (price B) = 0" using na by (auto intro!: at_price_zero)
    then show False using a by simp
  qed
qed

text \<open>A price is published even when nothing trades: one buyer below one seller.\<close>

lemma no_trade_example:
  assumes "bl < sl"
  shows "price [(bl, 1, False), (sl, 1, True)] = bl"
    and "fills bl (offered [(bl, 1, False), (sl, 1, True)] - strict [(bl, 1, False), (sl, 1, True)] bl)
           [(bl, 1, False), (sl, 1, True)] = [0, 1]"
proof -
  let ?B = "[(bl, 1, False), (sl, 1, True)] :: block list"
  have "strict ?B bl \<le> offered ?B" using assms by simp
  then have le: "price ?B \<le> bl" by (rule price_least)
  have below: "\<not> strict ?B p \<le> offered ?B" if "p < bl" for p
    using assms that by simp
  have "\<not> price ?B < bl" using below price_clears[of ?B] by blast
  then show "price ?B = bl" using le by simp
  show "fills bl (offered ?B - strict ?B bl) ?B = [0, 1]"
    using assms by simp
qed

text \<open>If no buyer bids above any seller's ask, the price is the highest bid of a buyer, although
  nothing need trade. Blocks of zero units do not count.\<close>

lemma offered_le_strict:
  assumes "\<forall>b\<in>set B. snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> p < fst b"
  shows "offered B \<le> strict B p"
  using assms by (induction B) auto

lemma offered_less_strict:
  assumes "\<forall>b\<in>set B. snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> p < fst b"
    and "\<exists>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<and> p < fst b"
  shows "offered B < strict B p"
  using assms
proof (induction B)
  case Nil
  then show ?case by simp
next
  case (Cons b B)
  have le: "offered B \<le> strict B p" using Cons.prems(1) by (intro offered_le_strict) simp
  show ?case
  proof (cases "\<not> snd (snd b) \<and> 0 < fst (snd b) \<and> p < fst b")
    case True
    then show ?thesis using le by simp
  next
    case False
    from Cons.prems(2) obtain c
      where c: "c \<in> set (b # B)" "\<not> snd (snd c)" "0 < fst (snd c)" "p < fst c" by blast
    have "c \<in> set B" using c False by auto
    then have ex: "\<exists>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<and> p < fst b" using c by blast
    have all: "\<forall>b\<in>set B. snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> p < fst b" using Cons.prems(1) by simp
    have "offered B < strict B p" by (rule Cons.IH[OF all ex])
    then show ?thesis using Cons.prems(1) by auto
  qed
qed

lemma strict_le_offered:
  assumes "\<forall>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> fst b \<le> p"
  shows "strict B p \<le> offered B"
  using assms by (induction B) auto

theorem price_is_highest_bid:
  assumes asks: "\<forall>b\<in>set B. snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> h \<le> fst b"
    and bids: "\<forall>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> fst b \<le> h"
    and top: "\<exists>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<and> fst b = h"
  shows "price B = h"
proof (rule antisym)
  show "price B \<le> h" by (rule price_least) (rule strict_le_offered[OF bids])
  show "h \<le> price B"
  proof (rule ccontr)
    assume "\<not> h \<le> price B"
    then have lt: "price B < h" by simp
    have "\<forall>b\<in>set B. snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> price B < fst b"
      using asks lt by (meson less_le_trans)
    moreover have "\<exists>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<and> price B < fst b" using top lt by blast
    ultimately have "offered B < strict B (price B)" by (rule offered_less_strict)
    then show False using price_clears[of B] by simp
  qed
qed

text \<open>When every bid is at most p and every ask is above p, the strict demand at p is the
  supply, nothing is left for the blocks at p, and the fills return every seller its own units
  and give every buyer nothing: no unit changes hands.\<close>

lemma separated_no_trade:
  assumes asks: "\<forall>b\<in>set B. snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> p < fst b"
    and bids: "\<forall>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> fst b \<le> p"
  shows "strict B p = offered B"
    and "fills p (offered B - strict B p) B = map (\<lambda>b. if snd (snd b) then fst (snd b) else 0) B"
proof -
  show eq: "strict B p = offered B"
    using offered_le_strict[OF asks] strict_le_offered[OF bids] by linarith
  have "fills p 0 B = map (\<lambda>b. if snd (snd b) then fst (snd b) else 0) B"
    using asks bids
  proof (induction B)
    case Nil
    then show ?case by simp
  next
    case (Cons b B)
    have ih: "fills p 0 B = map (\<lambda>b. if snd (snd b) then fst (snd b) else 0) B"
      using Cons.IH Cons.prems by simp
    have hd: "(if p < fst b then fst (snd b) else 0) = (if snd (snd b) then fst (snd b) else 0)"
      using Cons.prems by auto
    have "fills p 0 (b # B) = (if p < fst b then fst (snd b) else 0) # fills p 0 B" by simp
    then show ?case using ih hd by simp
  qed
  then show "fills p (offered B - strict B p) B = map (\<lambda>b. if snd (snd b) then fst (snd b) else 0) B"
    by (simp add: eq)
qed

theorem no_trade_when_separated:
  assumes asks: "\<forall>b\<in>set B. snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> h < fst b"
    and bids: "\<forall>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> fst b \<le> h"
    and top: "\<exists>b\<in>set B. \<not> snd (snd b) \<and> 0 < fst (snd b) \<and> fst b = h"
  shows "price B = h"
    and "fills (price B) (offered B - strict B (price B)) B
       = map (\<lambda>b. if snd (snd b) then fst (snd b) else 0) B"
proof -
  have asks': "\<forall>b\<in>set B. snd (snd b) \<and> 0 < fst (snd b) \<longrightarrow> h \<le> fst b"
    using asks by (blast intro: less_imp_le)
  show p: "price B = h" by (rule price_is_highest_bid[OF asks' bids top])
  show "fills (price B) (offered B - strict B (price B)) B
      = map (\<lambda>b. if snd (snd b) then fst (snd b) else 0) B"
    unfolding p by (rule separated_no_trade(2)[OF asks bids])
qed

lemma price_no_buyer:
  assumes "\<forall>b\<in>set B. \<not> snd (snd b) \<longrightarrow> fst (snd b) = 0"
  shows "price B = 0"
proof -
  have "strict B 0 \<le> offered B" using assms by (intro strict_le_offered) auto
  then show ?thesis using price_least[of B 0] by simp
qed

text \<open>Volume is not a function of the price: a buyer and a seller at the same limit clear at
  that limit; the unit trades if the buyer's ticket comes first and stays with the seller
  (its buy-back) if the seller's does.\<close>

lemma tie_order_example:
  shows "price [(c, 1, False), (c, 1, True)] = c" and "price [(c, 1, True), (c, 1, False)] = c"
    and "offered [(c, 1, False), (c, 1, True)] - strict [(c, 1, False), (c, 1, True)] c = 1"
    and "fills c 1 [(c, 1, False), (c, 1, True)] = [1, 0]"
    and "fills c 1 [(c, 1, True), (c, 1, False)] = [1, 0]"
proof -
  have "price B = c" if hB: "B = [(c, 1, False), (c, 1, True)] \<or> B = [(c, 1, True), (c, 1, False)]" for B
  proof -
    have "strict B c \<le> offered B" using hB by auto
    then have le: "price B \<le> c" by (rule price_least)
    have "\<not> strict B p \<le> offered B" if "p < c" for p using that hB by auto
    then have "\<not> price B < c" using price_clears[of B] by blast
    then show ?thesis using le by simp
  qed
  then show "price [(c, 1, False), (c, 1, True)] = c" and "price [(c, 1, True), (c, 1, False)] = c" by blast+
qed simp_all

section \<open>The view of the search\<close>

text \<open>
  The members hold degree-(t-1) Shamir shares of every order (one random coefficient list per
  order, a vector over the coordinates 'm) and of one fresh mask per search step. The excess
  at level p is a linear form \<open>lin p\<close> on an order's coordinates, summed over the orders.
  Step s of the search at level p opens the excess plus the step's mask: every member j posts
  its share \<open>post\<close> of that sum; then the sign \<open>pos\<close> of the excess is opened. The next level is
  chosen from the signs by bisection.

  The view of a coalition C (fewer than t members) is: its shares of every order, every
  member's post of every masked opening, its shares of every mask, and the signs. The theorem
  below: this view's distribution depends on the orders only through the run of the bisection,
  that is through the opened signs.
\<close>

text \<open>Member j's share of a vector x shared with coefficient vectors cs, and the move of a
  sharing that the theorems of this section and of \<open>Function_Release_View\<close> use.\<close>

context linear_release
begin

definition oshare :: "('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> 'f" where
  "oshare x cs j = shamir_eval x cs (pt j)"

text \<open>Moving the coefficients of an order's sharing by e times those of q changes its secret
  by e (q is 1 at zero) and member j's share by e times q at its point. As a map on uniform
  coefficient lists it is a bijection.\<close>

definition move :: "'f poly \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "move q e cs = map (\<lambda>j. \<lambda>m. (cs ! j) m + e m * coeff q (Suc j)) [0..<length cs]"

lemma move_shift: "move q e (snd \<omega>) = snd (shift q (\<lambda>m. - e m) \<omega>)"
  by (simp add: move_def shift_def)

lemma move_uniform:
  "map_spmf (move q e) (iid d (spmf_of_set UNIV)) = (iid d (spmf_of_set UNIV) :: ('m::finite \<Rightarrow> 'f) list spmf)"
proof -
  let ?R = "order_rand d :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) spmf"
  have l: "lossless_spmf (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set))" by simp
  have m: "map_spmf snd ?R = iid d (spmf_of_set UNIV)"
    using l by (simp add: order_rand_def lossless_weight_spmfD)
  have "map_spmf (move q e) (map_spmf snd ?R) = map_spmf (\<lambda>\<omega>. snd (shift q (\<lambda>m. - e m) \<omega>)) ?R"
    by (simp add: spmf.map_comp o_def move_shift)
  also have "\<dots> = map_spmf snd (map_spmf (shift q (\<lambda>m. - e m)) ?R)"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf snd ?R" by (simp only: shift_order_rand)
  finally show ?thesis by (simp only: m)
qed

lemma oshare_move:
  assumes "degree q \<le> length cs" "coeff q 0 = 1"
  shows "oshare (\<lambda>m. x m + e m) (move q e cs) j = (\<lambda>m. oshare x cs j m + e m * poly q (pt j))"
proof -
  have "shamir_eval (\<lambda>m. x m - (- e m) * coeff q 0) (map (\<lambda>k. \<lambda>m. (cs ! k) m - (- e m) * coeff q (Suc k)) [0..<length cs]) (pt j)
      = (\<lambda>m. shamir_eval x cs (pt j) m - (- e m) * poly q (pt j))"
    by (rule shamir_eval_shift[OF assms(1)])
  then show ?thesis using assms(2) by (simp add: oshare_def move_def)
qed

end

locale search_release = linear_release pt n t
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and n :: nat and t :: nat +
  fixes a :: "nat \<Rightarrow> 'm::finite \<Rightarrow> 'f"
    and pos :: "'f \<Rightarrow> bool"
    and k :: nat and lo :: nat and hi :: nat
begin

definition lin :: "nat \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'f" where
  "lin p x = (\<Sum>m\<in>UNIV. a p m * x m)"

definition ex :: "('m \<Rightarrow> 'f) list \<Rightarrow> nat \<Rightarrow> 'f" where
  "ex xs p = (\<Sum>i<length xs. lin p (xs ! i))"

definition run :: "('m \<Rightarrow> 'f) list \<Rightarrow> (nat \<times> bool) list" where
  "run xs = fst (bisect (\<lambda>p. pos (ex xs p)) k lo hi)"

definition mshare :: "(unit \<Rightarrow> 'f) \<times> (unit \<Rightarrow> 'f) list \<Rightarrow> nat \<Rightarrow> 'f" where
  "mshare \<omega> j = shamir_eval (fst \<omega>) (snd \<omega>) (pt j) ()"

definition post :: "('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list list \<Rightarrow> (unit \<Rightarrow> 'f) \<times> (unit \<Rightarrow> 'f) list
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f" where
  "post xs css \<omega> p j = (\<Sum>i<length xs. lin p (oshare (xs ! i) (css ! i) j)) + mshare \<omega> j"

definition sview :: "nat list \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list list
    \<Rightarrow> ((unit \<Rightarrow> 'f) \<times> (unit \<Rightarrow> 'f) list) list
    \<Rightarrow> ('m \<Rightarrow> 'f) list list \<times> ('f list \<times> 'f list \<times> bool) list" where
  "sview C xs css \<omega>s = (map (\<lambda>i. map (oshare (xs ! i) (css ! i)) C) [0..<length xs],
     map (\<lambda>s. (map (post xs css (\<omega>s ! s) (fst (run xs ! s))) [0..<n], map (mshare (\<omega>s ! s)) C,
               snd (run xs ! s))) [0..<k])"

text \<open>The coins: d uniform coefficient vectors per order, and per step a uniform mask with
  its d coefficients.\<close>

definition coins :: "nat \<Rightarrow> (('m \<Rightarrow> 'f) list list \<times> ((unit \<Rightarrow> 'f) \<times> (unit \<Rightarrow> 'f) list) list) spmf" where
  "coins B = pair_spmf (iid B (iid (t - 1) (spmf_of_set UNIV))) (iid k (order_rand (t - 1)))"

lemma lin_add_smult: "lin p (\<lambda>m. x m + y m * c) = lin p x + c * lin p y"
  by (simp add: lin_def sum.distrib sum_distrib_left algebra_simps)

lemma lin_diff: "lin p (\<lambda>m. x m - y m) = lin p x - lin p y"
  by (simp add: lin_def sum_subtractf algebra_simps)

lemma mshare_shift:
  assumes "degree q \<le> length (snd \<omega>)"
  shows "mshare (shift q e \<omega>) j = mshare \<omega> j - e () * poly q (pt j)"
proof -
  have "shamir_eval (\<lambda>m. fst \<omega> m - e m * coeff q 0) (map (\<lambda>k. \<lambda>m. (snd \<omega> ! k) m - e m * coeff q (Suc k)) [0..<length (snd \<omega>)]) (pt j)
      = (\<lambda>m. shamir_eval (fst \<omega>) (snd \<omega>) (pt j) m - e m * poly q (pt j))"
    by (rule shamir_eval_shift[OF assms])
  then show ?thesis by (simp add: mshare_def shift_def)
qed

theorem search_view_depends_only_on_run:
  fixes xs xs' :: "('m \<Rightarrow> 'f) list"
  assumes C: "set C \<subseteq> {..<n}" "length C < t"
    and len: "length xs' = length xs"
    and same: "run xs' = run xs"
  shows "map_spmf (\<lambda>(css, \<omega>s). sview C xs css \<omega>s) (coins (length xs))
       = map_spmf (\<lambda>(css, \<omega>s). sview C xs' css \<omega>s) (coins (length xs'))"
proof -
  let ?B = "length xs" and ?d = "t - 1"
  let ?U = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  let ?p = "order_rand ?d :: ((unit \<Rightarrow> 'f) \<times> (unit \<Rightarrow> 'f) list) spmf"
  have nz: "0 \<notin> set (map pt C)"
  proof
    assume "0 \<in> set (map pt C)"
    then obtain c where c: "c \<in> set C" "pt c = 0" by auto
    then show False using C(1) pt_nz[of c] by auto
  qed
  from vanishing_poly[OF nz] obtain q :: "'f poly"
    where q0: "degree q \<le> length C" "poly q 0 = 1" "\<forall>z\<in>set (map pt C). poly q z = 0" by auto
  have q: "degree q \<le> ?d" "coeff q 0 = 1" "\<And>c. c \<in> set C \<Longrightarrow> poly q (pt c) = 0"
    using q0 C(2) by (auto simp add: poly_0_coeff_0)
  define \<delta> where "\<delta> = (\<lambda>i m. (xs' ! i) m - (xs ! i) m)"
  define mid where "mid = (\<lambda>s. fst (run xs ! s))"
  define \<epsilon> where "\<epsilon> = (\<lambda>s (u :: unit). ex xs' (mid s) - ex xs (mid s))"
  define T1 where "T1 = (\<lambda>css :: ('m \<Rightarrow> 'f) list list. map (\<lambda>(e, cs). move q e cs) (zip (map \<delta> [0..<?B]) css))"
  define T2 where "T2 = (\<lambda>\<omega>s :: ((unit \<Rightarrow> 'f) \<times> (unit \<Rightarrow> 'f) list) list.
     map (\<lambda>(e, \<omega>). shift q e \<omega>) (zip (map \<epsilon> [0..<k]) \<omega>s))"
  have inv1: "map_spmf T1 (iid ?B (iid ?d ?U)) = iid ?B (iid ?d ?U)"
    using iid_map_each[where F = "move q" and p = "iid ?d ?U" and \<delta>s = "map \<delta> [0..<?B]", OF move_uniform]
    by (simp add: T1_def)
  have inv2: "map_spmf T2 (iid k ?p) = iid k ?p"
    using iid_map_each[where F = "shift q" and p = ?p and \<delta>s = "map \<epsilon> [0..<k]", OF shift_order_rand]
    by (simp add: T2_def)
  have inv: "map_spmf (map_prod T1 T2) (coins ?B) = coins ?B"
    unfolding coins_def pair_map_spmf[symmetric] inv1 inv2 by (rule refl)
  have key: "sview C xs' (T1 css) (T2 \<omega>s) = sview C xs css \<omega>s"
    if c: "(css, \<omega>s) \<in> set_spmf (coins ?B)" for css \<omega>s
  proof -
    have css: "css \<in> set_spmf (iid ?B (iid ?d ?U))" and ws: "\<omega>s \<in> set_spmf (iid k ?p)"
      using c by (auto simp add: coins_def)
    have lc: "length css = ?B" using css by (rule set_iid_length)
    have lw: "length \<omega>s = k" using ws by (rule set_iid_length)
    have dc: "length (css ! i) = ?d" if "i < ?B" for i
    proof -
      have "css ! i \<in> set css" using that lc by simp
      then have "css ! i \<in> set_spmf (iid ?d ?U)" by (rule set_iid_mem[OF css])
      then show ?thesis by (rule set_iid_length)
    qed
    have dw: "length (snd (\<omega>s ! s)) = ?d" if "s < k" for s
    proof -
      have "\<omega>s ! s \<in> set \<omega>s" using that lw by simp
      then have "\<omega>s ! s \<in> set_spmf ?p" by (rule set_iid_mem[OF ws])
      then show ?thesis by (rule set_order_rand)
    qed
    have dq: "degree q \<le> length (snd (\<omega>s ! s))" if "s < k" for s
      using q(1) dw[OF that] by simp
    have T1n: "T1 css ! i = move q (\<delta> i) (css ! i)" if "i < ?B" for i
      using that lc by (simp add: T1_def)
    have T1l: "length (T1 css) = ?B" using lc by (simp add: T1_def)
    have T2n: "T2 \<omega>s ! s = shift q (\<epsilon> s) (\<omega>s ! s)" if "s < k" for s
      using that lw by (simp add: T2_def)
    have xs'_eq: "xs' ! i = (\<lambda>m. (xs ! i) m + \<delta> i m)" for i
      by (simp add: \<delta>_def fun_eq_iff)
    have osh: "oshare (xs' ! i) (T1 css ! i) j = (\<lambda>m. oshare (xs ! i) (css ! i) j m + \<delta> i m * poly q (pt j))"
      if "i < ?B" for i j
    proof -
      have "degree q \<le> length (css ! i)" using q(1) dc[OF that] by simp
      from oshare_move[OF this q(2), of "xs ! i" "\<delta> i" j] show ?thesis
        by (simp only: T1n[OF that] xs'_eq[of i])
    qed
    have a: "map (\<lambda>i. map (oshare (xs' ! i) (T1 css ! i)) C) [0..<length xs']
           = map (\<lambda>i. map (oshare (xs ! i) (css ! i)) C) [0..<?B]"
      unfolding len
      by (rule map_cong[OF refl], rule map_cong[OF refl]) (simp add: osh q(3))
    have dsum: "(\<Sum>i<?B. lin p (\<delta> i)) = ex xs' p - ex xs p" for p
      by (simp add: ex_def len \<delta>_def lin_diff sum_subtractf)
    have pst: "post xs' (T1 css) (T2 \<omega>s ! s) (mid s) j = post xs css (\<omega>s ! s) (mid s) j"
      if s: "s < k" for s j
    proof -
      have ms: "mshare (T2 \<omega>s ! s) j = mshare (\<omega>s ! s) j - \<epsilon> s () * poly q (pt j)"
        by (simp add: T2n[OF s] mshare_shift[OF dq[OF s]])
      have "post xs' (T1 css) (T2 \<omega>s ! s) (mid s) j
          = (\<Sum>i<?B. lin (mid s) (oshare (xs ! i) (css ! i) j) + poly q (pt j) * lin (mid s) (\<delta> i))
            + (mshare (\<omega>s ! s) j - \<epsilon> s () * poly q (pt j))"
        unfolding post_def len ms
        by (rule arg_cong2[where f = "(+)"], rule sum.cong[OF refl]) (simp_all add: osh lin_add_smult)
      also have "\<dots> = post xs css (\<omega>s ! s) (mid s) j
          + poly q (pt j) * ((\<Sum>i<?B. lin (mid s) (\<delta> i)) - (ex xs' (mid s) - ex xs (mid s)))"
        by (simp add: post_def sum.distrib sum_distrib_left \<epsilon>_def algebra_simps)
      also have "\<dots> = post xs css (\<omega>s ! s) (mid s) j" by (simp add: dsum)
      finally show ?thesis .
    qed
    have pstf: "post xs' (T1 css) (T2 \<omega>s ! s) (mid s) = post xs css (\<omega>s ! s) (mid s)" if s: "s < k" for s
      by (rule ext) (rule pst[OF s])
    have msh: "map (mshare (T2 \<omega>s ! s)) C = map (mshare (\<omega>s ! s)) C" if s: "s < k" for s
      by (rule map_cong[OF refl]) (simp add: T2n[OF s] mshare_shift[OF dq[OF s]] q(3))
    have b: "map (\<lambda>s. (map (post xs' (T1 css) (T2 \<omega>s ! s) (fst (run xs' ! s))) [0..<n],
                       map (mshare (T2 \<omega>s ! s)) C, snd (run xs' ! s))) [0..<k]
           = map (\<lambda>s. (map (post xs css (\<omega>s ! s) (fst (run xs ! s))) [0..<n],
                       map (mshare (\<omega>s ! s)) C, snd (run xs ! s))) [0..<k]"
      by (rule map_cong[OF refl]) (simp add: same pstf[unfolded mid_def] msh)
    show ?thesis unfolding sview_def a b by (rule refl)
  qed
  have "map_spmf (\<lambda>(css, \<omega>s). sview C xs' css \<omega>s) (coins (length xs'))
      = map_spmf (\<lambda>(css, \<omega>s). sview C xs' css \<omega>s) (map_spmf (map_prod T1 T2) (coins ?B))"
    by (simp only: inv len)
  also have "\<dots> = map_spmf (\<lambda>(css, \<omega>s). sview C xs' (T1 css) (T2 \<omega>s)) (coins ?B)"
    by (simp add: spmf.map_comp o_def split_def)
  also have "\<dots> = map_spmf (\<lambda>(css, \<omega>s). sview C xs css \<omega>s) (coins ?B)"
    by (rule map_spmf_cong[OF refl]) (auto simp add: key)
  finally show ?thesis by (rule sym)
qed

end

section \<open>The view of the search depends only on the price\<close>

text \<open>
  An order's coordinates: one per price level (\<open>lev l\<close> for l < N) and one for its supply
  (\<open>sc\<close>). A block (L, q, sells) is q at \<open>lev L\<close>, and q at \<open>sc\<close> if it sells. The excess at p
  counts the levels above p with weight 1 and the supply with weight -1. The comparison
  answers "the excess, read as an integer in [-bound, bound], is positive"; this needs the
  characteristic to exceed 2 bound, stated as \<open>of_int\<close> being injective on [-bound, bound].
\<close>

definition acoef :: "(nat \<Rightarrow> 'm) \<Rightarrow> 'm \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> 'f::field" where
  "acoef lev sc N p m = (if m = sc then -1 else if \<exists>l. p < l \<and> l < N \<and> m = lev l then 1 else 0)"

definition enc :: "(nat \<Rightarrow> 'm) \<Rightarrow> 'm \<Rightarrow> block \<Rightarrow> 'm \<Rightarrow> 'f::field" where
  "enc lev sc b = (\<lambda>m. (if m = lev (fst b) then of_nat (fst (snd b)) else 0)
                     + (if snd (snd b) \<and> m = sc then of_nat (fst (snd b)) else 0))"

definition posi :: "int \<Rightarrow> 'f::field \<Rightarrow> bool" where
  "posi bound v \<longleftrightarrow> (\<exists>z. 0 < z \<and> z \<le> bound \<and> v = of_int z)"

lemma posi_of_int:
  assumes inj: "inj_on (of_int :: int \<Rightarrow> 'f::field) {-bound..bound}" and z: "\<bar>z\<bar> \<le> bound"
  shows "posi bound (of_int z :: 'f) \<longleftrightarrow> 0 < z"
proof
  assume "posi bound (of_int z :: 'f)"
  then obtain z' where z': "0 < z'" "z' \<le> bound" "(of_int z :: 'f) = of_int z'" by (auto simp add: posi_def)
  have "z = z'" using inj_onD[OF inj z'(3)] z z' by (auto simp add: abs_le_iff)
  then show "0 < z" using z' by simp
next
  assume "0 < z"
  then show "posi bound (of_int z :: 'f)"
    unfolding posi_def using z by (intro exI[of _ z]) (auto simp add: abs_le_iff)
qed

lemma sum_if_eq: "(\<Sum>m\<in>(UNIV :: 'm::finite set). g m * (if m = x then c else 0)) = g x * (c :: 'f::field)"
proof -
  have "(\<Sum>m\<in>(UNIV :: 'm set). g m * (if m = x then c else 0)) = (\<Sum>m\<in>UNIV. if m = x then g m * c else 0)"
    by (rule sum.cong) auto
  also have "\<dots> = g x * c" by (simp add: sum.delta)
  finally show ?thesis .
qed

locale block_release = linear_release pt n t
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and n :: nat and t :: nat +
  fixes lev :: "nat \<Rightarrow> 'm::finite" and sc :: 'm and k :: nat and bound :: int
  assumes lev_inj: "inj_on lev {..<2 ^ k}"
    and sc_out: "sc \<notin> lev ` {..<2 ^ k}"
    and char: "inj_on (of_int :: int \<Rightarrow> 'f) {-bound..bound}"
begin

sublocale S: search_release pt n t "acoef lev sc (2 ^ k)" "posi bound" k 0 "2 ^ k - 1" ..

definition orders :: "block list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "orders B = map (enc lev sc) B"

lemma lin_enc:
  assumes "fst b < 2 ^ k"
  shows "S.lin p (enc lev sc b)
       = of_int (int (if p < fst b then fst (snd b) else 0) - int (if snd (snd b) then fst (snd b) else 0))"
proof -
  obtain L u s where b: "b = (L, u, s)" by (cases b) auto
  have L: "L < 2 ^ k" using assms b by simp
  have ne: "lev L \<noteq> sc" using sc_out L by auto
  have iff: "(\<exists>l. p < l \<and> l < 2 ^ k \<and> lev L = lev l) \<longleftrightarrow> p < L"
  proof
    assume "\<exists>l. p < l \<and> l < 2 ^ k \<and> lev L = lev l"
    then obtain l where l: "p < l" "l < 2 ^ k" "lev L = lev l" by blast
    have "L = l" using inj_onD[OF lev_inj l(3)] L l(2) by simp
    then show "p < L" using l by simp
  next
    assume "p < L"
    then show "\<exists>l. p < l \<and> l < 2 ^ k \<and> lev L = lev l" using L by blast
  qed
  have alev: "acoef lev sc (2 ^ k) p (lev L) = (if p < L then 1 else (0 :: 'f))"
    using ne iff by (simp add: acoef_def)
  have asc: "acoef lev sc (2 ^ k) p sc = (-1 :: 'f)" by (simp add: acoef_def)
  have e: "enc lev sc b = (\<lambda>m. (if m = lev L then of_nat u else 0) + (if m = sc then (if s then of_nat u else 0) else (0 :: 'f)))"
    by (auto simp add: enc_def b fun_eq_iff)
  have "S.lin p (enc lev sc b)
      = (\<Sum>m\<in>UNIV. acoef lev sc (2 ^ k) p m * (if m = lev L then of_nat u else 0))
        + (\<Sum>m\<in>UNIV. acoef lev sc (2 ^ k) p m * (if m = sc then (if s then of_nat u else 0) else 0))"
    by (simp only: S.lin_def e distrib_left sum.distrib)
  also have "\<dots> = acoef lev sc (2 ^ k) p (lev L) * of_nat u + acoef lev sc (2 ^ k) p sc * (if s then of_nat u else 0)"
    by (simp only: sum_if_eq)
  also have "\<dots> = of_int (int (if p < L then u else 0) - int (if s then u else 0))"
    using alev asc by (cases s; cases "p < L") simp_all
  finally show ?thesis by (simp add: b)
qed

lemma ex_orders:
  assumes "\<forall>b\<in>set B. fst b < 2 ^ k"
  shows "S.ex (orders B) p = of_int (excess B p)"
proof -
  have "S.ex (orders B) p
      = (\<Sum>i<length B. of_int (int (if p < fst (B ! i) then fst (snd (B ! i)) else 0)
                               - int (if snd (snd (B ! i)) then fst (snd (B ! i)) else 0)))"
    unfolding S.ex_def orders_def by (intro sum.cong) (simp_all add: lin_enc assms)
  also have "\<dots> = of_int (\<Sum>i<length B. int (if p < fst (B ! i) then fst (snd (B ! i)) else 0)
                               - int (if snd (snd (B ! i)) then fst (snd (B ! i)) else 0))"
    by simp
  also have "\<dots> = of_int (excess B p)"
    by (rule arg_cong[where f = of_int])
       (simp add: excess_def strict_def offered_def sum_list_map_nth sum_subtractf)
  finally show ?thesis .
qed

lemma excess_bound:
  assumes "int (units_total B) \<le> bound"
  shows "\<bar>excess B p\<bar> \<le> bound"
proof -
  have "int (strict B p) \<le> int (units_total B)" "int (offered B) \<le> int (units_total B)"
    using strict_le_total[of B p] supply_le_total[of B] by simp_all
  then show ?thesis using assms by (simp add: excess_def abs_le_iff)
qed

text \<open>For a book of blocks whose limits are levels and whose units are at most the bound, the
  opened sign at p is "p is below the price".\<close>

theorem sign_is_threshold:
  assumes "\<forall>b\<in>set B. fst b < 2 ^ k" "int (units_total B) \<le> bound"
  shows "posi bound (S.ex (orders B) p) \<longleftrightarrow> p < price B"
  using posi_of_int[OF char excess_bound[OF assms(2)]] ex_orders[OF assms(1)] sign_threshold[of B p]
  by simp

theorem search_finds_price:
  assumes "\<forall>b\<in>set B. fst b < 2 ^ k" "int (units_total B) \<le> bound"
  shows "snd (bisect (\<lambda>p. posi bound (S.ex (orders B) p)) k 0 (2 ^ k - 1)) = price B"
proof (rule bisect_threshold)
  show "posi bound (S.ex (orders B) p) \<longleftrightarrow> p < price B" for p by (rule sign_is_threshold[OF assms])
  have "price B < 2 ^ k" by (rule price_lt) (use assms(1) in auto)
  then show "price B \<le> 2 ^ k - 1" by linarith
qed simp_all

lemma run_orders:
  assumes "\<forall>b\<in>set B. fst b < 2 ^ k" "int (units_total B) \<le> bound"
  shows "S.run (orders B) = fst (bisect (\<lambda>p. p < price B) k 0 (2 ^ k - 1))"
  unfolding S.run_def by (simp only: bisect_threshold_run[OF sign_is_threshold[OF assms]])

text \<open>The main theorem of the mechanization: two books of the same length and the same price
  give the coalition the same view of the search, as distributions.\<close>

theorem search_view_depends_only_on_price:
  assumes C: "set C \<subseteq> {..<n}" "length C < t"
    and B: "\<forall>b\<in>set B. fst b < 2 ^ k" "int (units_total B) \<le> bound"
    and B': "\<forall>b\<in>set B'. fst b < 2 ^ k" "int (units_total B') \<le> bound"
    and len: "length B' = length B"
    and pr: "price B' = price B"
  shows "map_spmf (\<lambda>(css, \<omega>s). S.sview C (orders B) css \<omega>s) (S.coins (length B))
       = map_spmf (\<lambda>(css, \<omega>s). S.sview C (orders B') css \<omega>s) (S.coins (length B'))"
proof -
  have "length (orders B') = length (orders B)" using len by (simp add: orders_def)
  moreover have "S.run (orders B') = S.run (orders B)" using run_orders[OF B] run_orders[OF B'] pr by simp
  ultimately have "map_spmf (\<lambda>(css, \<omega>s). S.sview C (orders B) css \<omega>s) (S.coins (length (orders B)))
       = map_spmf (\<lambda>(css, \<omega>s). S.sview C (orders B') css \<omega>s) (S.coins (length (orders B')))"
    by (rule S.search_view_depends_only_on_run[OF C])
  then show ?thesis by (simp add: orders_def)
qed

end

end
