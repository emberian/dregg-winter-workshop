theory Function_Release_Clearing
  imports Function_Release_Coded Function_Release_View
begin

text \<open>
  The clearing in the mode where owners clamp (pqtr research/function-release-rs, clear.rs:
  \<open>reach\<close>, \<open>search\<close>, \<open>allocate\<close>; lib.rs: \<open>gts\<close>, \<open>below\<close>, \<open>products\<close>), written as a program that opens
  linear forms of shared rows. Rows are named; every row is one sharing. The program contains
  every opening of the code: the digit openings, the masked excess of every comparison, the
  Beaver differences of its table lookups, the signs, the products of the fills and the padded
  results. The main theorem: the joint distribution of what fewer than t members hold of every
  row, of every member's post of every opening, and of the opened values is the same for two
  books with the same number of orders, the same price, and, for the owners in a corrupted set
  A, the same orders and the same results.

  Differences from the code, all in names or order: the ticket rows are named after the public
  rotation; the comparison at a level uses the table named by that level (the code pops the
  next one); openings that the code posts in one round are listed one after another; a corrupted
  owner is given the polynomial of each of its order's rows, where the code gives it a packed
  combination of them.

  The fills here are those of the code before 23 December 2026, whose owners clamped an opened
  residual. The clearing with the fills clamped under the sharing, against validators that deviate,
  is in \<open>Function_Release_Rounds\<close> and \<open>Function_Release_Malicious\<close>.
\<close>

section \<open>Views from the distribution of the opened values\<close>

context linear_release
begin

theorem view_from_values:
  fixes D D' :: "('m::finite \<Rightarrow> 'f) list spmf"
  assumes C: "set C \<subseteq> {..<n}" "length C < t"
    and len: "\<And>s. s \<in> set_spmf D \<Longrightarrow> length s = W" "\<And>s. s \<in> set_spmf D' \<Longrightarrow> length s = W"
    and vals: "map_spmf (\<lambda>s. vals sc s K) D = map_spmf (\<lambda>s. vals sc s K) D'"
  shows "bind_spmf D (\<lambda>s. map_spmf (lview C sc K s) (lcoins W)) = bind_spmf D' (\<lambda>s. map_spmf (lview C sc K s) (lcoins W))"
proof -
  define rep where "rep = (\<lambda>v. SOME s :: ('m \<Rightarrow> 'f) list. length s = W \<and> vals sc s K = v)"
  define kap where "kap = (\<lambda>v. map_spmf (lview C sc K (rep v)) (lcoins W))"
  have k: "map_spmf (lview C sc K s) (lcoins W) = kap (vals sc s K)" if l: "length s = W" for s
  proof -
    have r: "length (rep (vals sc s K)) = W \<and> vals sc (rep (vals sc s K)) K = vals sc s K"
      unfolding rep_def by (rule someI[where x = s]) (simp add: l)
    have "map_spmf (lview C sc K s) (lcoins (length s))
        = map_spmf (lview C sc K (rep (vals sc s K))) (lcoins (length (rep (vals sc s K))))"
      by (rule linear_view[OF C]) (use r l in simp_all)
    then show ?thesis using r l by (simp add: kap_def)
  qed
  have e: "bind_spmf E (\<lambda>s. map_spmf (lview C sc K s) (lcoins W)) = bind_spmf (map_spmf (\<lambda>s. vals sc s K) E) kap"
    if "\<And>s. s \<in> set_spmf E \<Longrightarrow> length s = W" for E
    unfolding bind_map_spmf o_def by (rule bind_spmf_cong[OF refl]) (rule k, rule that)
  show ?thesis by (simp only: e[OF len(1)] e[OF len(2)] vals)
qed

end

section \<open>Programs that open linear forms\<close>

definition fval :: "('r \<Rightarrow> 'f::field) \<Rightarrow> ('f \<times> 'r) list \<times> 'f \<Rightarrow> 'f" where
  "fval v F = (\<Sum>cr\<leftarrow>fst F. fst cr * v (snd cr)) + snd F"

definition fc :: "'f \<Rightarrow> ('f::field \<times> 'r) list \<times> 'f" where "fc c = ([], c)"
definition fr :: "'f \<Rightarrow> 'r \<Rightarrow> ('f::field \<times> 'r) list \<times> 'f" where "fr c r = ([(c, r)], 0)"
definition fa :: "('f::field \<times> 'r) list \<times> 'f \<Rightarrow> ('f \<times> 'r) list \<times> 'f \<Rightarrow> ('f \<times> 'r) list \<times> 'f" where
  "fa F G = (fst F @ fst G, snd F + snd G)"
definition fs :: "'f \<Rightarrow> ('f::field \<times> 'r) list \<times> 'f \<Rightarrow> ('f \<times> 'r) list \<times> 'f" where
  "fs c F = (map (\<lambda>cr. (c * fst cr, snd cr)) (fst F), c * snd F)"
definition fsum :: "('i \<Rightarrow> ('f::field \<times> 'r) list \<times> 'f) \<Rightarrow> 'i list \<Rightarrow> ('f \<times> 'r) list \<times> 'f" where
  "fsum F xs = foldr (\<lambda>i. fa (F i)) xs (fc 0)"

lemma fval_fc [simp]: "fval v (fc c) = c" by (simp add: fval_def fc_def)
lemma fval_fr [simp]: "fval v (fr c r) = c * v r" by (simp add: fval_def fr_def)
lemma fval_fa [simp]: "fval v (fa F G) = fval v F + fval v G" by (simp add: fval_def fa_def algebra_simps)
lemma fval_fs [simp]: "fval v (fs c F) = c * fval v F"
  by (simp add: fval_def fs_def o_def distrib_left sum_list_const_mult[symmetric] mult.assoc)
lemma fval_fsum [simp]: "fval v (fsum F xs) = (\<Sum>i\<leftarrow>xs. fval v (F i))"
  by (induction xs) (simp_all add: fsum_def)

datatype ('f, 'r) prog = Done | Open "('f \<times> 'r) list \<times> 'f" "'f \<Rightarrow> ('f, 'r) prog"

primrec out :: "('r \<Rightarrow> 'f::field) \<Rightarrow> ('f, 'r) prog \<Rightarrow> 'f list" where
  "out v Done = []"
| "out v (Open F k) = fval v F # out v (k (fval v F))"

text \<open>The form a program opens after the values \<open>vs\<close>; after its end, the zero form.\<close>

primrec nxt :: "('f, 'r) prog \<Rightarrow> 'f list \<Rightarrow> ('f::field \<times> 'r) list \<times> 'f" where
  "nxt Done = (\<lambda>vs. fc 0)"
| "nxt (Open F k) = (\<lambda>vs. case vs of [] \<Rightarrow> F | x # xs \<Rightarrow> nxt (k x) xs)"

lemma nxt_val:
  "i < length (out v p) + m \<Longrightarrow> fval v (nxt p (take i (out v p @ replicate m 0))) = (out v p @ replicate m 0) ! i"
proof (induction p arbitrary: i)
  case Done
  then show ?case by simp
next
  case (Open F k)
  show ?case
  proof (cases i)
    case 0
    then show ?thesis by simp
  next
    case (Suc i')
    then show ?thesis using Open.IH[OF rangeI, of i' "fval v F"] Open.prems by simp
  qed
qed

fun openall :: "('i \<Rightarrow> ('f::field \<times> 'r) list \<times> 'f) \<Rightarrow> 'i list \<Rightarrow> (('i \<Rightarrow> 'f) \<Rightarrow> ('f, 'r) prog) \<Rightarrow> ('i \<Rightarrow> 'f) \<Rightarrow> ('f, 'r) prog" where
  "openall F [] k acc = k acc"
| "openall F (i # is) k acc = Open (F i) (\<lambda>x. openall F is k (acc(i := x)))"

lemma openall_out:
  "out v (openall F is k acc) = map (\<lambda>i. fval v (F i)) is @ out v (k (\<lambda>i. if i \<in> set is then fval v (F i) else acc i))"
proof (induction "is" arbitrary: acc)
  case Nil
  then show ?case by simp
next
  case (Cons i "is")
  have "(\<lambda>j. if j \<in> set is then fval v (F j) else (acc(i := fval v (F i))) j)
      = (\<lambda>j. if j \<in> set (i # is) then fval v (F j) else acc j)" by (auto simp add: fun_eq_iff)
  then show ?case by (simp add: Cons.IH)
qed

section \<open>The comparison in integers\<close>

lemma mod_shift:
  assumes "- P \<le> y" "y < 2 * (P :: int)"
  shows "y mod P = (if y < 0 then y + P else if y < P then y else y - P)"
proof -
  have P: "0 < P" using assms by linarith
  consider "y < 0" | "0 \<le> y" "y < P" | "P \<le> y" by linarith
  then show ?thesis
  proof cases
    case 1
    have "y mod P = (y + P) mod P" by simp
    also have "\<dots> = y + P" by (rule mod_pos_pos_trivial) (use assms 1 in linarith)+
    finally show ?thesis using 1 by simp
  next
    case 2
    then show ?thesis by simp
  next
    case 3
    have "y mod P = (y - P) mod P" by simp
    also have "\<dots> = y - P" by (rule mod_pos_pos_trivial) (use assms 3 in linarith)+
    finally show ?thesis using 3 P by simp
  qed
qed

text \<open>The bound has to be positive: with bound 0 the empty interval would read as the whole
  cycle. The code's bound is at least 1.\<close>

lemma cyclic_sign:
  fixes z R P b :: int
  assumes "0 \<le> R" "R < P" "\<bar>z\<bar> \<le> b" "1 \<le> b" "2 * b + 1 \<le> P"
  shows "(if R < (z + R - 1) mod P + 1 then 1 else 0) - (if R < (z + R - b) mod P then 1 else 0)
       + (if (z + R - 1) mod P + 1 \<le> (z + R - b) mod P then 1 else 0) = (if 0 < z then 1 else (0 :: int))"
proof -
  have m1: "(z + R - 1) mod P = (if z + R - 1 < 0 then z + R - 1 + P else if z + R - 1 < P then z + R - 1 else z + R - 1 - P)"
    by (rule mod_shift) (use assms in linarith)+
  have m2: "(z + R - b) mod P = (if z + R - b < 0 then z + R - b + P else if z + R - b < P then z + R - b else z + R - b - P)"
    by (rule mod_shift) (use assms in linarith)+
  show ?thesis unfolding m1 m2 using assms
    by (cases "0 < z"; cases "z + R - 1 < 0"; cases "z + R - 1 < P"; cases "z + R - b < 0"; cases "z + R - b < P")
       (auto split: if_split)
qed

section \<open>Rows\<close>

text \<open>Per order o: the indicator of its digit j (\<open>RE\<close>), the scalar of digit j (\<open>RA\<close>) and the
  scalar times the indicator (\<open>RT\<close>), the side bit (\<open>RS\<close>), the quantity bits (\<open>RQ\<close>), the first
  scalar times the side bit (\<open>RL\<close>), the pad (\<open>RPad\<close>). Per level p that a comparison may test: the
  mask (\<open>RM\<close>), the indicators of its two digits (\<open>RH\<close>, \<open>RLo\<close>) and two triples. Per order the
  triple of its fill.\<close>

datatype row = RE nat nat nat | RA nat nat | RT nat nat nat | RS nat | RQ nat nat | RL nat | RPad nat
  | RM nat | RH nat nat | RLo nat nat | TA nat nat | TB nat nat | TC nat nat | FA nat | FB nat | FC nat

fun isrow :: "nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> row \<Rightarrow> bool" where
  "isrow B wz bts NH LL (RE o1 j h) = (o1 < B \<and> j < length wz \<and> h < 2 ^ (wz ! j))"
| "isrow B wz bts NH LL (RA o1 j) = (o1 < B \<and> j < length wz)"
| "isrow B wz bts NH LL (RT o1 j h) = (o1 < B \<and> j < length wz \<and> h < 2 ^ (wz ! j))"
| "isrow B wz bts NH LL (RS o1) = (o1 < B)"
| "isrow B wz bts NH LL (RQ o1 i) = (o1 < B \<and> i < bts)"
| "isrow B wz bts NH LL (RL o1) = (o1 < B)"
| "isrow B wz bts NH LL (RPad o1) = (o1 < B)"
| "isrow B wz bts NH LL (RM p) = (p < 2 ^ sum_list wz)"
| "isrow B wz bts NH LL (RH p h) = (p < 2 ^ sum_list wz \<and> h < NH)"
| "isrow B wz bts NH LL (RLo p l) = (p < 2 ^ sum_list wz \<and> l < LL)"
| "isrow B wz bts NH LL (TA p i) = (p < 2 ^ sum_list wz \<and> i < 2)"
| "isrow B wz bts NH LL (TB p i) = (p < 2 ^ sum_list wz \<and> i < 2)"
| "isrow B wz bts NH LL (TC p i) = (p < 2 ^ sum_list wz \<and> i < 2)"
| "isrow B wz bts NH LL (FA o1) = (o1 < B)"
| "isrow B wz bts NH LL (FB o1) = (o1 < B)"
| "isrow B wz bts NH LL (FC o1) = (o1 < B)"

fun maskrow :: "row \<Rightarrow> bool" where
  "maskrow (RA _ _) = True" | "maskrow (RPad _) = True" | "maskrow (RM _) = True"
| "maskrow (TA _ _) = True" | "maskrow (TB _ _) = True" | "maskrow (FA _) = True" | "maskrow (FB _) = True"
| "maskrow _ = False"

definition sup1 :: "block \<Rightarrow> nat" where
  "sup1 b = (if snd (snd b) then fst (snd b) else 0)"

text \<open>\<open>num\<close> reads a field element as a number below the field's size P; \<open>LL\<close> is the size of the low
  digit of a comparison mask and \<open>NH\<close> the number of high digits; \<open>wz\<close> the bits of the price's
  digits from the top; \<open>stp w\<close> the steps in a digit of w bits; \<open>bts\<close> the number of quantity bits
  and \<open>unit\<close> whether orders are unit orders; B the number of orders; \<open>nm\<close> names the rows by the
  coordinates of one shared vector.\<close>

locale clearing = linear_release pt n t
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and n :: nat and t :: nat +
  fixes num :: "'f \<Rightarrow> nat" and P LL NH :: nat and bound :: int
    and wz :: "nat list" and stp :: "nat \<Rightarrow> nat list" and bts :: nat and unit :: bool and B :: nat
    and nm :: "row \<Rightarrow> 'm::finite"
  assumes num_lt: "num x < P" and num_id: "of_nat (num x) = x"
    and num_inj: "a < P \<Longrightarrow> b < P \<Longrightarrow> (of_nat a :: 'f) = of_nat b \<Longrightarrow> a = b" and P0: "(of_nat P :: 'f) = 0"
    and LL: "0 < LL" "P \<le> NH * LL" and bnd: "1 \<le> bound" "2 * bound + 1 \<le> int P"
    and stp: "w \<in> set wz \<Longrightarrow> sum_list (stp w) = w" and wz: "wz \<noteq> []"
    and nm: "inj_on nm {r. isrow B wz bts NH LL r}"
begin

abbreviation "isr \<equiv> isrow B wz bts NH LL"
abbreviation "kk \<equiv> sum_list wz"

text \<open>The secrets of a book X under the masks \<open>\<omega>\<close>.\<close>

fun raw :: "block list \<Rightarrow> (row \<Rightarrow> 'f) \<Rightarrow> row \<Rightarrow> 'f" where
  "raw X \<omega> (RE o1 j h) = (if dig (sum_list (drop (Suc j) wz)) (wz ! j) (X ! o1) = h then 1 else 0)"
| "raw X \<omega> (RA o1 j) = \<omega> (RA o1 j)"
| "raw X \<omega> (RT o1 j h) = (if dig (sum_list (drop (Suc j) wz)) (wz ! j) (X ! o1) = h then \<omega> (RA o1 j) else 0)"
| "raw X \<omega> (RS o1) = (if snd (snd (X ! o1)) then 1 else 0)"
| "raw X \<omega> (RQ o1 i) = of_nat (fst (snd (X ! o1)) div 2 ^ i mod 2)"
| "raw X \<omega> (RL o1) = (if snd (snd (X ! o1)) then \<omega> (RA o1 0) else 0)"
| "raw X \<omega> (RPad o1) = \<omega> (RPad o1)"
| "raw X \<omega> (RM p) = \<omega> (RM p)"
| "raw X \<omega> (RH p h) = (if num (\<omega> (RM p)) div LL = h then 1 else 0)"
| "raw X \<omega> (RLo p l) = (if num (\<omega> (RM p)) mod LL = l then 1 else 0)"
| "raw X \<omega> (TA p i) = \<omega> (TA p i)"
| "raw X \<omega> (TB p i) = \<omega> (TB p i)"
| "raw X \<omega> (TC p i) = \<omega> (TA p i) * \<omega> (TB p i)"
| "raw X \<omega> (FA o1) = \<omega> (FA o1)"
| "raw X \<omega> (FB o1) = \<omega> (FB o1)"
| "raw X \<omega> (FC o1) = \<omega> (FA o1) * \<omega> (FB o1)"

definition val :: "block list \<Rightarrow> (row \<Rightarrow> 'f) \<Rightarrow> row \<Rightarrow> 'f" where
  "val X \<omega> r = (if isr r then raw X \<omega> r else 0)"

section \<open>The program\<close>

definition thr :: "'f \<Rightarrow> nat \<Rightarrow> nat" where
  "thr c i = (if i = 0 then num (c - 1) + 1 else num (c - of_int bound))"

text \<open>\<open>below\<close>: a sharing of "the mask of table p is below a".\<close>

definition bel where
  "bel i p a k = (let hs = fsum (\<lambda>h. fr 1 (RH p h)) [0..<a div LL] in
     if a = 0 then k (fc 0) else if P \<le> a then k (fc 1) else if a mod LL = 0 then k hs
     else Open (fa (fr 1 (RH p (a div LL))) (fr (- 1) (TA p i)))
       (\<lambda>d. Open (fa (fsum (\<lambda>l. fr 1 (RLo p l)) [0..<a mod LL]) (fr (- 1) (TB p i)))
         (\<lambda>e. k (fa hs (fa (fr 1 (TC p i)) (fa (fr d (TB p i)) (fa (fr e (TA p i)) (fc (d * e)))))))))"

text \<open>\<open>gts\<close> with its opened sign, on the form \<open>Ef\<close> with table p.\<close>

definition cmp where
  "cmp p Ef k = Open (fa Ef (fr 1 (RM p))) (\<lambda>c. bel 0 p (thr c 0) (\<lambda>F. bel 1 p (thr c 1)
     (\<lambda>G. Open (fa (fa F (fs (- 1) G)) (fc (if thr c 0 \<le> thr c 1 then 1 else 0))) k)))"

fun cmps where
  "cmps lv rf [] acc k = k acc"
| "cmps lv rf (h # hs) acc k = cmp (lv h) (rf h) (\<lambda>\<sigma>. cmps lv rf hs (acc @ [\<sigma> = 1]) k)"

fun dprog where
  "dprog lv rf [] lo k = k lo"
| "dprog lv rf (s # ss) lo k = cmps lv rf (tests s (2 ^ sum_list ss) lo) []
     (\<lambda>sg. dprog lv rf ss (lo + above sg * 2 ^ sum_list ss) k)"

definition scaled :: "nat \<Rightarrow> bool" where "scaled j \<longleftrightarrow> 0 < j \<or> \<not> unit"

definition reach where
  "reach j aa k = (if scaled j then openall (\<lambda>o1. fa (aa o1) (fr (- 1) (RA o1 j))) [0..<B] k (\<lambda>_. 0) else k (\<lambda>_. 0))"

definition gg where
  "gg j x o1 h = (if scaled j then fa (fr (x o1) (RE o1 j h)) (fr 1 (RT o1 j h)) else fr 1 (RE o1 j h))"

definition su' where
  "su' j x su o1 = (if j = 0 \<and> \<not> unit then fa (fr (x o1) (RS o1)) (fr 1 (RL o1)) else su o1)"

definition rowf where
  "rowf w j x st su h = fsum (\<lambda>o1. fa (st o1) (fa (fsum (gg j x o1) [Suc h..<2 ^ w]) (fs (- 1) (su o1)))) [0..<B]"

fun sprog where
  "sprog [] j pre aa st su k = k pre aa st su"
| "sprog (w # ws) j pre aa st su k = reach j aa (\<lambda>x.
     dprog (level (sum_list ws) w pre) (rowf w j x st (su' j x su)) (stp w) 0 (\<lambda>d.
       sprog ws (Suc j) (pre * 2 ^ w + d) (\<lambda>o1. gg j x o1 d)
         (\<lambda>o1. fa (st o1) (fsum (gg j x o1) [Suc d..<2 ^ w])) (su' j x su) k))"

definition turnf where
  "turnf aa st su o1 = fa (fsum (\<lambda>o2. fa (su o2) (fs (- 1) (st o2))) [0..<B]) (fs (- 1) (fsum aa [0..<o1]))"

definition fprog where
  "fprog aa st su = openall (\<lambda>o1. fa (aa o1) (fr (- 1) (FA o1))) [0..<B] (\<lambda>d.
     openall (\<lambda>o1. fa (turnf aa st su o1) (fr (- 1) (FB o1))) [0..<B] (\<lambda>e.
     openall (\<lambda>o1. fa (fa (fr 1 (FC o1)) (fa (fr (d o1) (FB o1)) (fa (fr (e o1) (FA o1)) (fc (d o1 * e o1))))) (fr 1 (RPad o1)))
       [0..<B] (\<lambda>_. Done) (\<lambda>_. 0)) (\<lambda>_. 0)) (\<lambda>_. 0)"

text \<open>What the owners in A are given: every row of their orders and their pads.\<close>

definition arows :: "nat set \<Rightarrow> row list" where
  "arows A = concat (map (\<lambda>o1. if o1 \<in> A then concat (map (\<lambda>j. map (RE o1 j) [0..<2 ^ (wz ! j)]) [0..<length wz])
      @ [RS o1] @ map (RQ o1) [0..<bts] @ [RPad o1] else []) [0..<B])"

definition clr where
  "clr A = openall (fr 1) (arows A) (\<lambda>_. sprog wz 0 0
      (\<lambda>o1. if unit then fc 1 else fsum (\<lambda>i. fr (2 ^ i) (RQ o1 i)) [0..<bts]) (\<lambda>_. fc 0) (\<lambda>o1. fr 1 (RS o1))
      (\<lambda>pre aa st su. fprog aa st su)) (\<lambda>_. 0)"

section \<open>What it opens, from uniform values and the ideal outputs\<close>

definition sbel :: "(row \<Rightarrow> 'f) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list" where
  "sbel u i p a = (if a = 0 \<or> P \<le> a \<or> a mod LL = 0 then [] else [u (TA p i), u (TB p i)])"

definition scmp :: "(row \<Rightarrow> 'f) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> 'f list" where
  "scmp u p s = u (RM p) # sbel u 0 p (thr (u (RM p)) 0) @ sbel u 1 p (thr (u (RM p)) 1) @ [if s then 1 else 0]"

fun sdig :: "(row \<Rightarrow> 'f) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> 'f list" where
  "sdig u p0 lv [] lo = []"
| "sdig u p0 lv (s # ss) lo = concat (map (\<lambda>h. scmp u (lv h) (lv h < p0)) (tests s (2 ^ sum_list ss) lo))
     @ sdig u p0 lv ss (snd (kstep (\<lambda>h. lv h < p0) s (2 ^ sum_list ss) lo))"

fun ssearch :: "(row \<Rightarrow> 'f) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f list" where
  "ssearch u p0 [] j pre = []"
| "ssearch u p0 (w # ws) j pre = (if scaled j then map (\<lambda>o1. u (RA o1 j)) [0..<B] else [])
     @ sdig u p0 (level (sum_list ws) w pre) (stp w) 0
     @ ssearch u p0 ws (Suc j) (pre * 2 ^ w + snd (dsearch (\<lambda>h. level (sum_list ws) w pre h < p0) (stp w) 0))"

text \<open>\<open>XA\<close> is used only for the orders of A, \<open>Y\<close> only for the results of A.\<close>

definition simout :: "nat set \<Rightarrow> block list \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> nat \<Rightarrow> (row \<Rightarrow> 'f) \<Rightarrow> 'f list" where
  "simout A XA Y p0 u = map (\<lambda>r. if maskrow r then u r else raw XA (\<lambda>_. 0) r) (arows A)
     @ ssearch u p0 wz 0 0 @ map (\<lambda>o1. u (FA o1)) [0..<B] @ map (\<lambda>o1. u (FB o1)) [0..<B]
     @ map (\<lambda>o1. (if o1 \<in> A then Y o1 else 0) + u (RPad o1)) [0..<B]"

section \<open>The ideal outputs, and the bijection on the masks\<close>

text \<open>\<open>turn\<close>: the units left after the strict demand less the units at the price ahead; \<open>res\<close>: what
  the owner's result unpads to.\<close>

definition turn :: "block list \<Rightarrow> nat \<Rightarrow> int" where
  "turn X o1 = int (offered X) - int (strict X (price X)) - (\<Sum>o2\<leftarrow>[0..<o1]. int (uat 0 (price X) (X ! o2)))"

definition res :: "block list \<Rightarrow> nat \<Rightarrow> 'f" where
  "res X o1 = of_nat (uat 0 (price X) (X ! o1)) * of_int (turn X o1)"

fun tau :: "nat set \<Rightarrow> block list \<Rightarrow> (row \<Rightarrow> 'f) \<Rightarrow> row \<Rightarrow> 'f" where
  "tau A X \<omega> (RA o1 j) = of_nat (uat (sum_list (drop j wz)) (price X div 2 ^ sum_list (drop j wz)) (X ! o1)) - \<omega> (RA o1 j)"
| "tau A X \<omega> (RM p) = of_int (excess X p) + \<omega> (RM p)"
| "tau A X \<omega> (TA p i) = (if num (\<omega> (RM p)) div LL = thr (of_int (excess X p) + \<omega> (RM p)) i div LL then 1 else 0) - \<omega> (TA p i)"
| "tau A X \<omega> (TB p i) = (if num (\<omega> (RM p)) mod LL < thr (of_int (excess X p) + \<omega> (RM p)) i mod LL then 1 else 0) - \<omega> (TB p i)"
| "tau A X \<omega> (FA o1) = of_nat (uat 0 (price X) (X ! o1)) - \<omega> (FA o1)"
| "tau A X \<omega> (FB o1) = of_int (turn X o1) - \<omega> (FB o1)"
| "tau A X \<omega> (RPad o1) = (if o1 \<in> A then 0 else res X o1) + \<omega> (RPad o1)"
| "tau A X \<omega> r = 0"

definition tau0 :: "nat set \<Rightarrow> block list \<Rightarrow> (row \<Rightarrow> 'f) \<Rightarrow> row \<Rightarrow> 'f" where
  "tau0 A X \<omega> r = (if isr r \<and> maskrow r then tau A X \<omega> r else 0)"

definition masks :: "(row \<Rightarrow> 'f) set" where
  "masks = {\<omega>. \<forall>r. \<not> (isr r \<and> maskrow r) \<longrightarrow> \<omega> r = 0}"

definition good :: "block list \<Rightarrow> bool" where
  "good X \<longleftrightarrow> length X = B \<and> (\<forall>b\<in>set X. fst b < 2 ^ kk) \<and> int (units_total X) \<le> bound
     \<and> (if unit then \<forall>b\<in>set X. fst (snd b) = 1 else \<forall>b\<in>set X. fst (snd b) < 2 ^ bts)"

lemma finite_isr: "finite {r. isr r}"
  by (rule finite_imageD[OF _ nm]) simp

lemma finite_masks: "finite masks"
proof -
  have "finite {f :: row \<Rightarrow> 'f. \<forall>x. (x \<in> {r. isr r \<and> maskrow r} \<longrightarrow> f x \<in> UNIV) \<and> (x \<notin> {r. isr r \<and> maskrow r} \<longrightarrow> f x = 0)}"
    by (rule finite_set_of_finite_funs) (use finite_isr in \<open>auto intro: finite_subset\<close>)
  then show ?thesis by (simp add: masks_def)
qed

lemma tau_bij: "tau0 A X ` masks = masks" "inj_on (tau0 A X) masks"
proof -
  show inj: "inj_on (tau0 A X) masks"
  proof (rule inj_onI)
    fix \<omega> \<omega>' assume w: "\<omega> \<in> masks" "\<omega>' \<in> masks" and e: "tau0 A X \<omega> = tau0 A X \<omega>'"
    have z: "\<omega> r = \<omega>' r" if "\<not> (isr r \<and> maskrow r)" for r using w that by (simp add: masks_def)
    have e': "tau A X \<omega> r = tau A X \<omega>' r" if "isr r" "maskrow r" for r
      using fun_cong[OF e, of r] that by (simp add: tau0_def)
    have M: "\<omega> (RM p) = \<omega>' (RM p)" for p
      using z[of "RM p"] e'[of "RM p"] by (cases "isr (RM p)") auto
    show "\<omega> = \<omega>'"
    proof
      fix r show "\<omega> r = \<omega>' r"
      proof (cases "isr r \<and> maskrow r")
        case False
        then show ?thesis by (rule z)
      next
        case True
        then show ?thesis using e'[of r] by (cases r) (auto simp add: M)
      qed
    qed
  qed
  have "tau0 A X ` masks \<subseteq> masks" by (auto simp add: masks_def tau0_def)
  then show "tau0 A X ` masks = masks" using finite_masks inj by (simp add: endo_inj_surj)
qed

section \<open>Every opening is what the simulation says\<close>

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

lemma thr_le: "thr c i \<le> P" using num_lt[of "c - 1"] num_lt[of "c - of_int bound"] by (simp add: thr_def)

lemma sign_value:
  assumes z: "\<bar>z\<bar> \<le> bound"
  shows "(if num r < thr (of_int z + r) 0 then 1 else 0) - (if num r < thr (of_int z + r) 1 then 1 else 0)
       + (if thr (of_int z + r) 0 \<le> thr (of_int z + r) 1 then 1 else 0) = (if 0 < z then 1 else (0 :: 'f))"
proof -
  let ?R = "int (num r)"
  have r: "r = of_int ?R" by (simp add: num_id)
  have a: "of_int z + r - 1 = of_int (z + ?R - 1)" "of_int z + r - of_int bound = of_int (z + ?R - bound)"
    by (simp_all add: num_id)
  have h: "int (thr (of_int z + r) 0) = (z + ?R - 1) mod int P + 1"
    and l: "int (thr (of_int z + r) 1) = (z + ?R - bound) mod int P"
    by (simp_all only: thr_def a if_True of_nat_add num_of_int of_nat_1 simp_thms one_neq_zero if_False)
  have c: "(if ?R < int (thr (of_int z + r) 0) then 1 else 0) - (if ?R < int (thr (of_int z + r) 1) then 1 else 0)
       + (if int (thr (of_int z + r) 0) \<le> int (thr (of_int z + r) 1) then 1 else 0) = (if 0 < z then 1 else (0 :: int))"
    unfolding h l by (rule cyclic_sign) (use z bnd num_lt[of r] in simp_all)
  from arg_cong[OF c, of "of_int :: int \<Rightarrow> 'f"] show ?thesis by (simp split: if_splits)
qed

lemma sum_ind: "(\<Sum>h\<leftarrow>[0..<a]. if x = h then 1 else 0) = (if x < a then 1 else (0 :: 'f))"
  by (induction a) auto

lemma sum_ind_from: "(\<Sum>h\<leftarrow>[Suc a..<m]. if x = h then c else 0) = (if a < x \<and> x < m then c else (0 :: 'f))"
  by (induction m) auto

context
  fixes X :: "block list" and \<omega> :: "row \<Rightarrow> 'f" and A :: "nat set"
  assumes X: "good X"
begin

abbreviation "v \<equiv> val X \<omega>"
abbreviation "u \<equiv> tau0 A X \<omega>"
abbreviation "p0 \<equiv> price X"

lemma lenX: "length X = B" using X by (simp add: good_def)
lemma nthX: "o1 < B \<Longrightarrow> X ! o1 \<in> set X" by (simp add: lenX)

lemma good_lim: "o1 < B \<Longrightarrow> fst (X ! o1) < 2 ^ kk"
  using X[unfolded good_def] nthX by blast

lemma good_unit: "unit \<Longrightarrow> o1 < B \<Longrightarrow> fst (snd (X ! o1)) = 1"
  using X[unfolded good_def] nthX by presburger

lemma good_quant: "\<not> unit \<Longrightarrow> o1 < B \<Longrightarrow> fst (snd (X ! o1)) < 2 ^ bts"
  using X[unfolded good_def] nthX by presburger

lemma exb: "\<bar>excess X p\<bar> \<le> bound"
proof -
  have "int (strict X p) \<le> int (units_total X)" "int (offered X) \<le> int (units_total X)"
    using strict_le_total[of X p] supply_le_total[of X] by simp_all
  then show ?thesis using X by (simp add: good_def excess_def abs_le_iff)
qed

lemma bel_out:
  assumes p: "p < 2 ^ kk" and i: "i < 2" and a: "a = thr (of_int (excess X p) + \<omega> (RM p)) i"
    and k: "\<And>F. fval v F = (if num (\<omega> (RM p)) < a then 1 else 0) \<Longrightarrow> out v (k F) = zs"
  shows "out v (bel i p a k) = sbel u i p a @ zs"
proof -
  let ?R = "num (\<omega> (RM p))"
  have aP: "a \<le> P" unfolding a by (rule thr_le)
  consider "a = 0" | "a = P" "0 < P" | "0 < a" "a < P" using aP num_lt[of 0] by linarith
  then show ?thesis
  proof cases
    case 1
    then show ?thesis by (simp add: bel_def sbel_def k)
  next
    case 2
    then show ?thesis using num_lt[of "\<omega> (RM p)"] by (simp add: bel_def sbel_def k)
  next
    case 3
    have "a < NH * LL" using 3 LL(2) by linarith
    then have ah: "a div LL < NH" by (rule less_mult_imp_div_less)
    have hs: "(\<Sum>h\<leftarrow>[0..<a div LL]. 1 * v (RH p h)) = (if ?R div LL < a div LL then 1 else 0)"
    proof -
      have "(\<Sum>h\<leftarrow>[0..<a div LL]. 1 * v (RH p h)) = (\<Sum>h\<leftarrow>[0..<a div LL]. if ?R div LL = h then 1 else 0)"
        by (rule arg_cong[where f = sum_list], rule map_cong[OF refl]) (use p ah in \<open>auto simp add: val_def\<close>)
      then show ?thesis by (simp only: sum_ind)
    qed
    have ls: "(\<Sum>l\<leftarrow>[0..<a mod LL]. 1 * v (RLo p l)) = (if ?R mod LL < a mod LL then 1 else 0)"
    proof -
      have m: "a mod LL < LL" using LL(1) by simp
      have "(\<Sum>l\<leftarrow>[0..<a mod LL]. 1 * v (RLo p l)) = (\<Sum>h\<leftarrow>[0..<a mod LL]. if ?R mod LL = h then 1 else 0)"
        by (rule arg_cong[where f = sum_list], rule map_cong[OF refl]) (use p m in \<open>auto simp add: val_def\<close>)
      then show ?thesis by (simp only: sum_ind)
    qed
    have lex: "?R < a \<longleftrightarrow> ?R div LL < a div LL \<or> (a div LL = ?R div LL \<and> ?R mod LL < a mod LL)"
      using lex_less[of "?R mod LL" LL "a mod LL" "?R div LL" "a div LL"] LL(1) by (simp add: div_mult_mod_eq)
    show ?thesis
    proof (cases "a mod LL = 0")
      case True
      have "out v (k (fsum (\<lambda>h. fr 1 (RH p h)) [0..<a div LL])) = zs"
        by (rule k) (simp only: fval_fsum fval_fr hs lex True not_less0 simp_thms)
      then show ?thesis using 3 True by (simp add: bel_def sbel_def Let_def)
    next
      case False
      have uA: "u (TA p i) = (if ?R div LL = a div LL then 1 else 0) - \<omega> (TA p i)"
        and uB: "u (TB p i) = (if ?R mod LL < a mod LL then 1 else 0) - \<omega> (TB p i)"
        using p i by (simp_all add: tau0_def a)
      have d: "fval v (fa (fr 1 (RH p (a div LL))) (fr (- 1) (TA p i))) = u (TA p i)"
        using p i ah by (simp add: val_def uA)
      have e: "fval v (fa (fsum (\<lambda>l. fr 1 (RLo p l)) [0..<a mod LL]) (fr (- 1) (TB p i))) = u (TB p i)"
        using p i by (simp only: fval_fa fval_fsum fval_fr ls uB) (simp add: val_def)
      have "out v (k (fa (fsum (\<lambda>h. fr 1 (RH p h)) [0..<a div LL]) (fa (fr 1 (TC p i)) (fa (fr (u (TA p i)) (TB p i))
             (fa (fr (u (TB p i)) (TA p i)) (fc (u (TA p i) * u (TB p i)))))))) = zs"
      proof (rule k)
        have t: "v (TA p i) = \<omega> (TA p i)" "v (TB p i) = \<omega> (TB p i)" "v (TC p i) = \<omega> (TA p i) * \<omega> (TB p i)"
          using p i by (simp_all add: val_def)
        have "fval v (fa (fsum (\<lambda>h. fr 1 (RH p h)) [0..<a div LL]) (fa (fr 1 (TC p i)) (fa (fr (u (TA p i)) (TB p i))
             (fa (fr (u (TB p i)) (TA p i)) (fc (u (TA p i) * u (TB p i)))))))
          = (if ?R div LL < a div LL then 1 else 0) + (u (TA p i) + \<omega> (TA p i)) * (u (TB p i) + \<omega> (TB p i))"
          unfolding fval_fa fval_fsum fval_fr hs fval_fc t by (simp add: algebra_simps)
        also have "\<dots> = (if ?R < a then 1 else 0)" unfolding uA uB lex by auto
        finally show "fval v (fa (fsum (\<lambda>h. fr 1 (RH p h)) [0..<a div LL]) (fa (fr 1 (TC p i)) (fa (fr (u (TA p i)) (TB p i))
             (fa (fr (u (TB p i)) (TA p i)) (fc (u (TA p i) * u (TB p i))))))) = (if ?R < a then 1 else 0)" .
      qed
      moreover have n: "(a = 0) = False" "(P \<le> a) = False" "(a mod LL = 0) = False" using 3 False by simp_all
      ultimately show ?thesis
        by (simp only: bel_def sbel_def Let_def n if_False simp_thms out.simps d e append_Cons append_Nil)
    qed
  qed
qed

lemma cmp_out:
  assumes p: "p < 2 ^ kk" and Ef: "fval v Ef = of_int (excess X p)"
    and k: "out v (k (if p < p0 then 1 else 0)) = zs"
  shows "out v (cmp p Ef k) = scmp u p (p < p0) @ zs"
proof -
  let ?c = "of_int (excess X p) + \<omega> (RM p)"
  have uM: "u (RM p) = ?c" using p by (simp add: tau0_def)
  have c: "fval v (fa Ef (fr 1 (RM p))) = u (RM p)" using p by (simp add: Ef uM val_def)
  have "out v (bel 0 p (thr ?c 0) (\<lambda>F. bel 1 p (thr ?c 1)
     (\<lambda>G. Open (fa (fa F (fs (- 1) G)) (fc (if thr ?c 0 \<le> thr ?c 1 then 1 else 0))) k)))
     = sbel u 0 p (thr ?c 0) @ sbel u 1 p (thr ?c 1) @ (if p < p0 then 1 else 0) # zs"
  proof (rule bel_out[OF p _ refl])
    fix F assume F: "fval v F = (if num (\<omega> (RM p)) < thr ?c 0 then 1 else 0)"
    show "out v (bel 1 p (thr ?c 1) (\<lambda>G. Open (fa (fa F (fs (- 1) G)) (fc (if thr ?c 0 \<le> thr ?c 1 then 1 else 0))) k))
        = sbel u 1 p (thr ?c 1) @ (if p < p0 then 1 else 0) # zs"
    proof (rule bel_out[OF p _ refl])
      fix G assume G: "fval v G = (if num (\<omega> (RM p)) < thr ?c 1 then 1 else 0)"
      have "fval v (fa (fa F (fs (- 1) G)) (fc (if thr ?c 0 \<le> thr ?c 1 then 1 else 0)))
          = (if num (\<omega> (RM p)) < thr ?c 0 then 1 else 0) - (if num (\<omega> (RM p)) < thr ?c 1 then 1 else 0)
            + (if thr ?c 0 \<le> thr ?c 1 then 1 else 0)"
        unfolding fval_fa fval_fs fval_fc F G by simp
      also have "\<dots> = (if 0 < excess X p then 1 else 0)" by (rule sign_value[OF exb])
      finally have s: "fval v (fa (fa F (fs (- 1) G)) (fc (if thr ?c 0 \<le> thr ?c 1 then 1 else 0))) = (if p < p0 then 1 else 0)"
        by (simp only: sign_threshold)
      show "out v (Open (fa (fa F (fs (- 1) G)) (fc (if thr ?c 0 \<le> thr ?c 1 then 1 else 0))) k)
          = (if p < p0 then 1 else 0) # zs"
        by (simp only: out.simps s k)
    qed simp
  qed simp
  then show ?thesis by (simp only: cmp_def out.simps c scmp_def uM append_Cons append_assoc append_Nil)
qed

lemma cmps_out:
  "\<forall>h\<in>set hs. lv h < 2 ^ kk \<and> fval v (rf h) = of_int (excess X (lv h)) \<Longrightarrow>
   out v (k (acc @ map (\<lambda>h. lv h < p0) hs)) = zs \<Longrightarrow>
   out v (cmps lv rf hs acc k) = concat (map (\<lambda>h. scmp u (lv h) (lv h < p0)) hs) @ zs"
proof (induction hs arbitrary: acc)
  case Nil
  then show ?case by simp
next
  case (Cons h hs)
  have "out v (cmps lv rf hs (acc @ [(if lv h < p0 then 1 else (0 :: 'f)) = 1]) k)
      = concat (map (\<lambda>h. scmp u (lv h) (lv h < p0)) hs) @ zs"
    by (rule Cons.IH) (use Cons.prems in \<open>cases "lv h < p0"; simp\<close>)+
  then have "out v (cmp (lv h) (rf h) (\<lambda>\<sigma>. cmps lv rf hs (acc @ [\<sigma> = 1]) k))
      = scmp u (lv h) (lv h < p0) @ concat (map (\<lambda>h. scmp u (lv h) (lv h < p0)) hs) @ zs"
    by (intro cmp_out) (use Cons.prems in simp_all)
  then show ?case by simp
qed

lemma tests_lt:
  assumes "h \<in> set (tests s sz lo)" "0 < sz"
  shows "h < lo + 2 ^ s * sz"
proof -
  obtain b where b: "h = lo + b * sz - 1" "b < 2 ^ s" using assms(1) by (auto simp add: tests_def)
  have "b * sz < 2 ^ s * sz" using b(2) assms(2) by simp
  then show ?thesis using b(1) by linarith
qed

lemma step_room:
  assumes "lo + 2 ^ s * sz \<le> (N :: nat)"
  shows "snd (kstep Q s sz lo) + sz \<le> N"
proof -
  have "above (map Q (tests s sz lo)) \<le> length (map Q (tests s sz lo))"
    unfolding above_def by (rule length_takeWhile_le)
  then have "above (map Q (tests s sz lo)) + 1 \<le> 2 ^ s" by (simp add: tests_def) (metis One_nat_def Suc_leI Suc_pred add.commute add_le_cancel_left le_diff_conv plus_1_eq_Suc zero_less_numeral zero_less_power)
  then have "(above (map Q (tests s sz lo)) + 1) * sz \<le> 2 ^ s * sz" by (rule mult_le_mono1)
  then show ?thesis using assms by (simp add: kstep_def Let_def)
qed

lemma dsearch_lt: "lo + 2 ^ sum_list ss \<le> N \<Longrightarrow> snd (dsearch Q ss lo) < N"
proof (induction ss arbitrary: lo)
  case Nil
  then show ?case by simp
next
  case (Cons s ss)
  have "snd (kstep Q s (2 ^ sum_list ss) lo) + 2 ^ sum_list ss \<le> N"
    by (rule step_room) (use Cons.prems in \<open>simp add: power_add\<close>)
  from Cons.IH[OF this] show ?case by (simp add: Let_def)
qed

lemma dprog_out:
  "lo + 2 ^ sum_list ss \<le> N \<Longrightarrow> \<forall>h<N. lv h < 2 ^ kk \<and> fval v (rf h) = of_int (excess X (lv h)) \<Longrightarrow>
   out v (k (snd (dsearch (\<lambda>h. lv h < p0) ss lo))) = zs \<Longrightarrow>
   out v (dprog lv rf ss lo k) = sdig u p0 lv ss lo @ zs"
proof (induction ss arbitrary: lo)
  case Nil
  then show ?case by simp
next
  case (Cons s ss)
  let ?sz = "2 ^ sum_list ss" and ?Q = "\<lambda>h. lv h < p0"
  have rm: "lo + 2 ^ s * ?sz \<le> N" using Cons.prems(1) by (simp add: power_add)
  let ?lo = "snd (kstep ?Q s ?sz lo)"
  have lo: "?lo = lo + above (map ?Q (tests s ?sz lo)) * ?sz" by (simp add: kstep_def Let_def)
  have ih: "out v (dprog lv rf ss ?lo k) = sdig u p0 lv ss ?lo @ zs"
    by (rule Cons.IH[OF step_room[OF rm] Cons.prems(2)]) (use Cons.prems(3) in \<open>simp add: Let_def\<close>)
  have "\<forall>h\<in>set (tests s ?sz lo). lv h < 2 ^ kk \<and> fval v (rf h) = of_int (excess X (lv h))"
  proof
    fix h assume "h \<in> set (tests s ?sz lo)"
    then have "h < lo + 2 ^ s * ?sz" by (rule tests_lt) simp
    then show "lv h < 2 ^ kk \<and> fval v (rf h) = of_int (excess X (lv h))" using rm Cons.prems(2) by simp
  qed
  from cmps_out[OF this, of "\<lambda>sg. dprog lv rf ss (lo + above sg * ?sz) k" "[]"] ih
  show ?case by (simp only: dprog.simps sdig.simps append_assoc append_Nil lo)
qed

lemma sum_int:
  "(\<And>o1. o1 \<in> set os \<Longrightarrow> f o1 = of_int (g o1)) \<Longrightarrow> (\<Sum>o1\<leftarrow>os. f o1) = (of_int (\<Sum>o1\<leftarrow>os. g o1) :: 'f)"
  by (induction os) simp_all

lemma book_sum: "(\<Sum>b\<leftarrow>X. f b) = (\<Sum>o1\<leftarrow>[0..<B]. f (X ! o1))"
proof -
  have "map f X = map (\<lambda>i. f (X ! i)) [0..<length X]" by (rule nth_equalityI) simp_all
  then show ?thesis by (simp add: lenX)
qed

lemma int_sum3: "(\<Sum>o1\<leftarrow>os. int (a o1) + int (b o1) - int (c o1)) = int (\<Sum>o1\<leftarrow>os. a o1 + b o1) - int (\<Sum>o1\<leftarrow>os. c o1)"
  by (induction os) simp_all

lemma offered_sup: "offered X = (\<Sum>o1\<leftarrow>[0..<B]. sup1 (X ! o1))"
  unfolding offered_def book_sum by (simp add: sup1_def)

lemma p0_lt: "p0 < 2 ^ kk" by (rule price_lt) (use X in \<open>simp_all add: good_def\<close>)

lemma level_lt:
  assumes "pre < 2 ^ m" "h < 2 ^ w"
  shows "level R w pre h < 2 ^ (m + w + R)"
proof -
  have "(pre + 1) * 2 ^ w \<le> 2 ^ m * 2 ^ w" using assms(1) by (intro mult_le_mono1) simp
  then have "pre * 2 ^ w + h + 1 \<le> 2 ^ (m + w)" using assms(2) by (simp add: power_add)
  then have "(pre * 2 ^ w + h + 1) * 2 ^ R \<le> 2 ^ (m + w) * 2 ^ R" by (rule mult_le_mono1)
  moreover have "0 < (pre * 2 ^ w + h + 1) * (2 :: nat) ^ R" by simp
  ultimately have "(pre * 2 ^ w + h + 1) * 2 ^ R - 1 < 2 ^ (m + w) * 2 ^ R" by linarith
  then show ?thesis unfolding level_def by (simp only: power_add)
qed

lemma sprog_out:
  "ws = drop j wz \<Longrightarrow> j + length ws = length wz \<Longrightarrow> pre = p0 div 2 ^ sum_list ws \<Longrightarrow>
   (\<forall>o1<B. fval v (aa o1) = of_nat (uat (sum_list ws) pre (X ! o1))) \<Longrightarrow>
   (\<forall>o1<B. fval v (st o1) = of_nat (ust (sum_list ws) pre (X ! o1))) \<Longrightarrow>
   (scaled j \<longrightarrow> j \<noteq> 0 \<longrightarrow> (\<forall>o1<B. fval v (su o1) = of_nat (sup1 (X ! o1)))) \<Longrightarrow>
   (unit \<longrightarrow> (\<forall>o1<B. fval v (su o1) = of_nat (sup1 (X ! o1)))) \<Longrightarrow>
   (\<And>aa st su. (\<forall>o1<B. fval v (aa o1) = of_nat (uat 0 p0 (X ! o1))) \<Longrightarrow>
      (\<forall>o1<B. fval v (st o1) = of_nat (ust 0 p0 (X ! o1))) \<Longrightarrow>
      (\<forall>o1<B. fval v (su o1) = of_nat (sup1 (X ! o1))) \<Longrightarrow> out v (k p0 aa st su) = zs) \<Longrightarrow>
   out v (sprog ws j pre aa st su k) = ssearch u p0 ws j pre @ zs"
proof (induction ws arbitrary: j pre aa st su)
  case Nil
  have "0 < j" using Nil.prems(1,2) wz by (cases j) auto
  then have "\<forall>o1<B. fval v (su o1) = of_nat (sup1 (X ! o1))" using Nil.prems(6) by (simp add: scaled_def)
  then show ?case using Nil.prems(3,4,5,8) by simp
next
  case (Cons w ws)
  let ?R = "sum_list ws"
  have j: "j < length wz" using Cons.prems(2) by simp
  have dr: "drop j wz = wz ! j # drop (Suc j) wz" using j by (rule Cons_nth_drop_Suc[symmetric])
  have w: "w = wz ! j" and ws: "ws = drop (Suc j) wz" using Cons.prems(1) dr by simp_all
  have sw: "sum_list (stp w) = w" by (rule stp) (use w j in simp)
  have sws: "sum_list (w # ws) = ?R + w" by simp
  have pre: "pre = p0 div 2 ^ (?R + w)" using Cons.prems(3) by (simp only: sws)
  let ?d = "snd (dsearch (\<lambda>h. level ?R w pre h < p0) (stp w) 0)"
  have dv: "?d = p0 div 2 ^ ?R mod 2 ^ w" and nx: "pre * 2 ^ w + ?d = p0 div 2 ^ ?R"
    using digit_found[where P = "\<lambda>p. p < p0" and s = p0, OF refl sw pre] by simp_all
  have dlt: "?d < 2 ^ w" by (simp add: dv)
  have q1: "of_nat (uat (?R + w) pre (X ! o1)) = (1 :: 'f)" if ns: "\<not> scaled j" and o1: "o1 < B" for o1
  proof -
    have j0: "j = 0" "unit" using ns by (simp_all add: scaled_def)
    have kk: "?R + w = kk" using Cons.prems(1) j0 by (metis drop0 sws)
    have "pre = 0" unfolding pre kk using p0_lt by simp
    moreover have "fst (X ! o1) < 2 ^ kk" "fst (snd (X ! o1)) = 1" using good_lim[OF o1] good_unit[OF j0(2) o1] by simp_all
    ultimately show ?thesis unfolding kk using coded_first[of "X ! o1" kk] by simp
  qed
  define x where "x = (\<lambda>o1. if scaled j \<and> o1 < B then u (RA o1 j) else 0)"
  have uA: "u (RA o1 j) = of_nat (uat (?R + w) pre (X ! o1)) - \<omega> (RA o1 j)" if "o1 < B" for o1
  proof -
    have "sum_list (drop j wz) = ?R + w" using Cons.prems(1) by (simp only: sws[symmetric])
    then show ?thesis using that j by (simp add: tau0_def pre)
  qed
  have g: "fval v (gg j x o1 h) = (if dig ?R w (X ! o1) = h then of_nat (uat (?R + w) pre (X ! o1)) else 0)"
    if o1: "o1 < B" and h: "h < 2 ^ w" for o1 h
  proof (cases "scaled j")
    case True
    have "fval v (gg j x o1 h) = u (RA o1 j) * v (RE o1 j h) + v (RT o1 j h)" using True o1 by (simp add: gg_def x_def)
    also have "\<dots> = (if dig ?R w (X ! o1) = h then u (RA o1 j) + \<omega> (RA o1 j) else 0)"
      using o1 j h by (simp add: val_def w ws)
    finally show ?thesis by (simp add: uA[OF o1])
  next
    case False
    then show ?thesis using o1 j h q1[OF False o1] by (simp add: gg_def val_def w ws)
  qed
  have st0: "\<forall>o1<B. fval v (st o1) = of_nat (ust (?R + w) pre (X ! o1))" using Cons.prems(5) by (simp only: sws)
  have dgl: "dig ?R w b < 2 ^ w" for b by (simp add: dig_def)
  have gs: "(\<Sum>h'\<leftarrow>[Suc h..<2 ^ w]. fval v (gg j x o1 h')) = (if h < dig ?R w (X ! o1) then of_nat (uat (?R + w) pre (X ! o1)) else 0)"
    if o1: "o1 < B" for o1 h
  proof -
    have "(\<Sum>h'\<leftarrow>[Suc h..<2 ^ w]. fval v (gg j x o1 h'))
        = (\<Sum>h'\<leftarrow>[Suc h..<2 ^ w]. if dig ?R w (X ! o1) = h' then of_nat (uat (?R + w) pre (X ! o1)) else 0)"
      by (rule arg_cong[where f = sum_list], rule map_cong[OF refl]) (simp add: g[OF o1])
    then show ?thesis using dgl[of "X ! o1"] by (simp only: sum_ind_from) simp
  qed
  let ?su = "su' j x su"
  have suI: "fval v (?su o1) = of_nat (sup1 (X ! o1))" if o1: "o1 < B" for o1
  proof (cases "j = 0 \<and> \<not> unit")
    case True
    then have sc: "scaled j" unfolding scaled_def by blast
    have kk: "?R + w = kk" using Cons.prems(1) True by (metis drop0 sws)
    have p: "pre = 0" unfolding pre kk using p0_lt by simp
    have "fst (X ! o1) < 2 ^ kk" by (rule good_lim[OF o1])
    then have q: "uat (?R + w) pre (X ! o1) = fst (snd (X ! o1))" unfolding kk p using coded_first by simp
    have "fval v (?su o1) = x o1 * v (RS o1) + v (RL o1)"
      unfolding su'_def if_P[OF True] by simp
    then show ?thesis using True sc o1 uA[OF o1] by (simp add: x_def val_def q sup1_def)
  next
    case False
    then show ?thesis using Cons.prems(6,7) o1 by (auto simp add: su'_def scaled_def)
  qed
  have ro: "fval v (rowf w j x st ?su h) = of_int (excess X (level ?R w pre h))" if h: "h < 2 ^ w" for h
  proof -
    have "fval v (rowf w j x st ?su h) = (\<Sum>o1\<leftarrow>[0..<B]. fval v (st o1)
        + ((\<Sum>h'\<leftarrow>[Suc h..<2 ^ w]. fval v (gg j x o1 h')) - fval v (?su o1)))"
      by (simp add: rowf_def)
    also have "\<dots> = of_int (\<Sum>o1\<leftarrow>[0..<B]. int (ust (?R + w) pre (X ! o1))
        + int (if h < dig ?R w (X ! o1) then uat (?R + w) pre (X ! o1) else 0) - int (sup1 (X ! o1)))"
      by (rule sum_int) (use st0 in \<open>simp add: gs suI\<close>)
    also have "\<dots> = of_int (excess X (level ?R w pre h))"
      by (simp only: int_sum3 excess_def coded_row[OF h] offered_sup book_sum)
    finally show ?thesis .
  qed
  have plt: "pre < 2 ^ (kk - (?R + w))"
  proof -
    have le: "?R + w \<le> kk"
    proof -
      have "kk = sum_list (take j wz) + sum_list (drop j wz)" by (simp only: sum_list_append[symmetric] append_take_drop_id)
      then show ?thesis using Cons.prems(1) by (simp only: sws[symmetric])
    qed
    have "p0 < 2 ^ (kk - (?R + w)) * 2 ^ (?R + w)" using p0_lt le by (simp add: power_add[symmetric])
    then show ?thesis unfolding pre by (rule less_mult_imp_div_less)
  qed
  have lvl: "level ?R w pre h < 2 ^ kk" if "h < 2 ^ w" for h
  proof -
    have le: "?R + w \<le> kk"
    proof -
      have "kk = sum_list (take j wz) + sum_list (drop j wz)" by (simp only: sum_list_append[symmetric] append_take_drop_id)
      then show ?thesis using Cons.prems(1) by (simp only: sws[symmetric])
    qed
    have "kk - (?R + w) + w + ?R = kk" using le by simp
    then show ?thesis using level_lt[OF plt that, of ?R] by simp
  qed
  have cont: "out v (dprog (level ?R w pre) (rowf w j x st ?su) (stp w) 0 (\<lambda>d.
       sprog ws (Suc j) (pre * 2 ^ w + d) (\<lambda>o1. gg j x o1 d)
         (\<lambda>o1. fa (st o1) (fsum (gg j x o1) [Suc d..<2 ^ w])) ?su k))
     = sdig u p0 (level ?R w pre) (stp w) 0 @ ssearch u p0 ws (Suc j) (pre * 2 ^ w + ?d) @ zs"
  proof (rule dprog_out[where N = "2 ^ w"])
    show "0 + 2 ^ sum_list (stp w) \<le> (2 :: nat) ^ w" by (simp add: sw)
    show "\<forall>h<2 ^ w. level ?R w pre h < 2 ^ kk \<and> fval v (rowf w j x st ?su h) = of_int (excess X (level ?R w pre h))"
      using ro lvl by blast
    show "out v (sprog ws (Suc j) (pre * 2 ^ w + ?d) (\<lambda>o1. gg j x o1 ?d)
         (\<lambda>o1. fa (st o1) (fsum (gg j x o1) [Suc ?d..<2 ^ w])) ?su k) = ssearch u p0 ws (Suc j) (pre * 2 ^ w + ?d) @ zs"
    proof (rule Cons.IH[OF ws _ nx])
      show "Suc j + length ws = length wz" using Cons.prems(2) by simp
      show "\<forall>o1<B. fval v (gg j x o1 ?d) = of_nat (uat ?R (pre * 2 ^ w + ?d) (X ! o1))"
        using g dlt by (simp add: coded_at_next[OF dlt])
      show "\<forall>o1<B. fval v (fa (st o1) (fsum (gg j x o1) [Suc ?d..<2 ^ w])) = of_nat (ust ?R (pre * 2 ^ w + ?d) (X ! o1))"
        using st0 by (simp add: gs coded_strict_next[OF dlt])
      show "scaled (Suc j) \<longrightarrow> Suc j \<noteq> 0 \<longrightarrow> (\<forall>o1<B. fval v (?su o1) = of_nat (sup1 (X ! o1)))"
        and "unit \<longrightarrow> (\<forall>o1<B. fval v (?su o1) = of_nat (sup1 (X ! o1)))" using suI by blast+
    qed (rule Cons.prems(8))
  qed
  show ?case
  proof (cases "scaled j")
    case False
    then have "x = (\<lambda>_. 0)" by (simp add: x_def)
    then show ?thesis using cont False by (simp add: reach_def)
  next
    case True
    have f: "fval v (fa (aa o1) (fr (- 1) (RA o1 j))) = u (RA o1 j)" if "o1 < B" for o1
    proof -
      have "v (RA o1 j) = \<omega> (RA o1 j)" using that j by (simp add: val_def)
      moreover have "fval v (aa o1) = of_nat (uat (?R + w) pre (X ! o1))" using Cons.prems(4) that by (simp only: sws)
      ultimately show ?thesis by (simp add: uA[OF that])
    qed
    have xe: "(\<lambda>o1. if o1 \<in> set [0..<B] then fval v (fa (aa o1) (fr (- 1) (RA o1 j))) else 0) = x"
      using True f by (auto simp add: x_def fun_eq_iff)
    have m: "map (\<lambda>o1. fval v (fa (aa o1) (fr (- 1) (RA o1 j)))) [0..<B] = map (\<lambda>o1. u (RA o1 j)) [0..<B]"
      by (rule map_cong[OF refl]) (use f in auto)
    show ?thesis using True by (simp only: sprog.simps reach_def if_True openall_out xe m cont ssearch.simps append_assoc)
  qed
qed

lemma fprog_out:
  assumes aa: "\<forall>o1<B. fval v (aa o1) = of_nat (uat 0 p0 (X ! o1))"
    and st: "\<forall>o1<B. fval v (st o1) = of_nat (ust 0 p0 (X ! o1))"
    and su: "\<forall>o1<B. fval v (su o1) = of_nat (sup1 (X ! o1))"
  shows "out v (fprog aa st su) = map (\<lambda>o1. u (FA o1)) [0..<B] @ map (\<lambda>o1. u (FB o1)) [0..<B]
     @ map (\<lambda>o1. (if o1 \<in> A then res X o1 else 0) + u (RPad o1)) [0..<B]"
proof -
  have tn: "fval v (turnf aa st su o1) = of_int (turn X o1)" if o1: "o1 < B" for o1
  proof -
    have a: "(\<Sum>o2\<leftarrow>[0..<B]. fval v (su o2) + - 1 * fval v (st o2))
        = of_int (\<Sum>o2\<leftarrow>[0..<B]. int (sup1 (X ! o2)) + int 0 - int (ust 0 p0 (X ! o2)))"
      by (rule sum_int) (use st su in simp)
    have b: "(\<Sum>o2\<leftarrow>[0..<o1]. fval v (aa o2)) = of_int (\<Sum>o2\<leftarrow>[0..<o1]. int (uat 0 p0 (X ! o2)))"
      by (rule sum_int) (use aa o1 in simp)
    have s: "strict X p0 = (\<Sum>o2\<leftarrow>[0..<B]. ust 0 p0 (X ! o2))"
      by (simp only: coded_last(2)[symmetric] book_sum)
    show ?thesis unfolding turnf_def fval_fa fval_fs fval_fsum a b int_sum3 turn_def offered_sup s by simp
  qed
  have d: "fval v (fa (aa o1) (fr (- 1) (FA o1))) = u (FA o1)" if "o1 < B" for o1
    using aa that by (simp add: val_def tau0_def)
  have e: "fval v (fa (turnf aa st su o1) (fr (- 1) (FB o1))) = u (FB o1)" if "o1 < B" for o1
    using that by (simp add: tn val_def tau0_def)
  have z: "fval v (fa (fa (fr 1 (FC o1)) (fa (fr (u (FA o1)) (FB o1)) (fa (fr (u (FB o1)) (FA o1)) (fc (u (FA o1) * u (FB o1)))))) (fr 1 (RPad o1)))
      = (if o1 \<in> A then res X o1 else 0) + u (RPad o1)" if o1: "o1 < B" for o1
  proof -
    have "u (FA o1) = of_nat (uat 0 p0 (X ! o1)) - \<omega> (FA o1)" "u (FB o1) = of_int (turn X o1) - \<omega> (FB o1)"
      "u (RPad o1) = (if o1 \<in> A then 0 else res X o1) + \<omega> (RPad o1)"
      using o1 by (simp_all add: tau0_def)
    then show ?thesis using o1 by (simp add: val_def res_def) (simp add: algebra_simps)
  qed
  have m: "map f [0..<B] = map g [0..<B]" if "\<And>o1. o1 < B \<Longrightarrow> f o1 = g o1" for f g :: "nat \<Rightarrow> 'f"
    by (rule map_cong[OF refl]) (simp add: that)
  show ?thesis
    unfolding fprog_def openall_out out.simps append_Nil2
    by (intro arg_cong2[where f = "(@)"] m) (simp_all only: d e z set_upt atLeastLessThan_iff le0 simp_thms if_True)
qed

lemma quantity_bits: "q < 2 ^ m \<Longrightarrow> (\<Sum>i\<leftarrow>[0..<m]. 2 ^ i * (q div 2 ^ i mod 2)) = (q :: nat)"
proof -
  have "(\<Sum>i\<leftarrow>[0..<m]. 2 ^ i * (q div 2 ^ i mod 2)) = q mod 2 ^ m" for m
  proof (induction m)
    case 0
    then show ?case by simp
  next
    case (Suc m)
    have "q mod 2 ^ Suc m = 2 ^ m * (q div 2 ^ m mod 2) + q mod 2 ^ m"
      using mod_mult2_eq[of q "2 ^ m" 2] by (simp add: mult.commute)
    then show ?case using Suc by simp
  qed
  then show "q < 2 ^ m \<Longrightarrow> ?thesis" by simp
qed

lemma arow_out:
  assumes "r \<in> set (arows A)" and XA: "\<And>o1. o1 \<in> A \<Longrightarrow> o1 < B \<Longrightarrow> XA ! o1 = X ! o1"
  shows "fval v (fr 1 r) = (if maskrow r then u r else raw XA (\<lambda>_. 0) r)"
  using assms by (auto simp add: arows_def val_def tau0_def split: if_splits)

theorem clr_out:
  assumes XA: "\<And>o1. o1 \<in> A \<Longrightarrow> o1 < B \<Longrightarrow> XA ! o1 = X ! o1"
    and Y: "\<And>o1. o1 \<in> A \<Longrightarrow> o1 < B \<Longrightarrow> Y o1 = res X o1"
  shows "out v (clr A) = simout A XA Y p0 u"
proof -
  have a: "map (\<lambda>r. fval v (fr 1 r)) (arows A) = map (\<lambda>r. if maskrow r then u r else raw XA (\<lambda>_. 0) r) (arows A)"
    by (rule map_cong[OF refl]) (rule arow_out[OF _ XA])
  have at0: "fval v (if unit then fc 1 else fsum (\<lambda>i. fr (2 ^ i) (RQ o1 i)) [0..<bts]) = of_nat (uat kk 0 (X ! o1))"
    if o1: "o1 < B" for o1
  proof -
    have L: "fst (X ! o1) < 2 ^ kk" by (rule good_lim[OF o1])
    show ?thesis
    proof (cases unit)
      case True
      then show ?thesis using good_unit[OF True o1] coded_first[OF L] by simp
    next
      case False
      let ?q = "fst (snd (X ! o1))"
      have q: "?q < 2 ^ bts" by (rule good_quant[OF False o1])
      have "(\<Sum>i\<leftarrow>[0..<bts]. fval v (fr (2 ^ i) (RQ o1 i))) = (\<Sum>i\<leftarrow>[0..<bts]. of_nat (2 ^ i * (?q div 2 ^ i mod 2)))"
        by (rule arg_cong[where f = sum_list], rule map_cong[OF refl]) (use o1 in \<open>simp add: val_def\<close>)
      also have "\<dots> = of_nat (\<Sum>i\<leftarrow>[0..<bts]. 2 ^ i * (?q div 2 ^ i mod 2))"
        by (induction bts) simp_all
      also have "\<dots> = of_nat ?q" by (simp only: quantity_bits[OF q])
      finally show ?thesis using False coded_first[OF L] by simp
    qed
  qed
  have b: "out v (sprog wz 0 0 (\<lambda>o1. if unit then fc 1 else fsum (\<lambda>i. fr (2 ^ i) (RQ o1 i)) [0..<bts]) (\<lambda>_. fc 0) (\<lambda>o1. fr 1 (RS o1))
      (\<lambda>pre aa st su. fprog aa st su))
    = ssearch u p0 wz 0 0 @ map (\<lambda>o1. u (FA o1)) [0..<B] @ map (\<lambda>o1. u (FB o1)) [0..<B]
     @ map (\<lambda>o1. (if o1 \<in> A then res X o1 else 0) + u (RPad o1)) [0..<B]"
  proof (rule sprog_out)
    show "0 = p0 div 2 ^ kk" using p0_lt by simp
    show "\<forall>o1<B. fval v (if unit then fc 1 else fsum (\<lambda>i. fr (2 ^ i) (RQ o1 i)) [0..<bts]) = of_nat (uat kk 0 (X ! o1))"
      using at0 by blast
    show "\<forall>o1<B. fval v (fc 0) = of_nat (ust kk 0 (X ! o1))"
    proof (intro allI impI)
      fix o1 assume "o1 < B"
      then have "fst (X ! o1) < 2 ^ kk" by (rule good_lim)
      then show "fval v (fc 0) = of_nat (ust kk 0 (X ! o1))" using coded_first by simp
    qed
    show "unit \<longrightarrow> (\<forall>o1<B. fval v (fr 1 (RS o1)) = of_nat (sup1 (X ! o1)))"
      using good_unit by (simp add: val_def sup1_def)
  qed (simp_all add: fprog_out)
  have y: "map (\<lambda>o1. (if o1 \<in> A then res X o1 else 0) + u (RPad o1)) [0..<B]
      = map (\<lambda>o1. (if o1 \<in> A then Y o1 else 0) + u (RPad o1)) [0..<B]"
    by (rule map_cong[OF refl]) (simp add: Y)
  show ?thesis unfolding clr_def openall_out a b simout_def y by (simp only: append_assoc)
qed

end

section \<open>The view of the clearing\<close>

text \<open>One vector over the row names carries all secrets; the schedule is the program's.\<close>

definition sec :: "(row \<Rightarrow> 'f) \<Rightarrow> 'm \<Rightarrow> 'f" where
  "sec vf m = (if m \<in> nm ` {r. isr r} then vf (inv_into {r. isr r} nm m) else 0)"

definition conv :: "('f \<times> row) list \<times> 'f \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> 'f" where
  "conv F = (\<lambda>_ m. \<Sum>cr\<leftarrow>fst F. if isr (snd cr) \<and> nm (snd cr) = m then fst cr else 0, snd F)"

lemma sec_nm: "isr r \<Longrightarrow> sec vf (nm r) = vf r"
  using inv_into_f_f[OF nm, of r] by (simp add: sec_def)

lemma lf_conv:
  assumes vf: "\<And>r. \<not> isr r \<Longrightarrow> vf r = 0"
  shows "lf (conv F) [sec vf] = fval vf F"
proof -
  have "(\<Sum>m\<in>UNIV. (\<Sum>cr\<leftarrow>cs. if isr (snd cr) \<and> nm (snd cr) = m then fst cr else 0) * sec vf m)
      = (\<Sum>cr\<leftarrow>cs. fst cr * vf (snd cr))" for cs :: "('f \<times> row) list"
  proof (induction cs)
    case Nil
    then show ?case by simp
  next
    case (Cons cr cs)
    have "(\<Sum>m\<in>UNIV. (if isr (snd cr) \<and> nm (snd cr) = m then fst cr else 0) * sec vf m) = fst cr * vf (snd cr)"
    proof (cases "isr (snd cr)")
      case True
      have "(\<Sum>m\<in>UNIV. (if isr (snd cr) \<and> nm (snd cr) = m then fst cr else 0) * sec vf m)
          = (\<Sum>m\<in>UNIV. if nm (snd cr) = m then fst cr * sec vf m else 0)"
        by (rule sum.cong) (use True in auto)
      also have "\<dots> = fst cr * sec vf (nm (snd cr))" by simp
      finally show ?thesis by (simp add: sec_nm[OF True])
    next
      case False
      then show ?thesis by (simp add: vf)
    qed
    then show ?case using Cons.IH by (simp add: distrib_right sum.distrib)
  qed
  then show ?thesis by (simp add: lf_def conv_def fval_def)
qed

lemma vals_prog:
  assumes vf: "\<And>r. \<not> isr r \<Longrightarrow> vf r = 0"
  shows "i \<le> K \<Longrightarrow> vals (\<lambda>vs. conv (nxt p vs)) [sec vf] i = take i (out vf p @ replicate K 0)"
proof (induction i)
  case 0
  then show ?case by simp
next
  case (Suc i)
  let ?L = "out vf p @ replicate K 0"
  have i: "i < length (out vf p) + K" using Suc.prems by simp
  have ih: "vals (\<lambda>vs. conv (nxt p vs)) [sec vf] i = take i ?L" using Suc by simp
  have "vals (\<lambda>vs. conv (nxt p vs)) [sec vf] (Suc i) = take i ?L @ [fval vf (nxt p (take i ?L))]"
  proof -
    have "lf (conv (nxt p (take i ?L))) [sec vf] = fval vf (nxt p (take i ?L))" by (rule lf_conv) (rule vf)
    then show ?thesis by (simp only: vals.simps ih)
  qed
  also have "\<dots> = take i ?L @ [?L ! i]" by (simp only: nxt_val[OF i])
  also have "\<dots> = take (Suc i) ?L" by (rule take_Suc_conv_app_nth[symmetric]) (use i in simp)
  finally show ?case .
qed

text \<open>The secrets of a book: uniform masks, everything else a function of them and the book.\<close>

definition world :: "block list \<Rightarrow> ('m \<Rightarrow> 'f) list spmf" where
  "world X = map_spmf (\<lambda>\<omega>. [sec (val X \<omega>)]) (spmf_of_set masks)"

lemma opened_simulated:
  assumes X: "good X" and XA: "\<And>o1. o1 \<in> A \<Longrightarrow> o1 < B \<Longrightarrow> XA ! o1 = X ! o1"
    and Y: "\<And>o1. o1 \<in> A \<Longrightarrow> o1 < B \<Longrightarrow> Y o1 = res X o1"
  shows "map_spmf (\<lambda>s. vals (\<lambda>vs. conv (nxt (clr A) vs)) s K) (world X)
       = map_spmf (\<lambda>uu. take K (simout A XA Y (price X) uu @ replicate K 0)) (spmf_of_set masks)"
proof -
  have "map_spmf (\<lambda>s. vals (\<lambda>vs. conv (nxt (clr A) vs)) s K) (world X)
      = map_spmf (\<lambda>\<omega>. take K (simout A XA Y (price X) (tau0 A X \<omega>) @ replicate K 0)) (spmf_of_set masks)"
    unfolding world_def spmf.map_comp o_def
  proof (rule map_spmf_cong[OF refl])
    fix \<omega>
    have "vals (\<lambda>vs. conv (nxt (clr A) vs)) [sec (val X \<omega>)] K = take K (out (val X \<omega>) (clr A) @ replicate K 0)"
      by (rule vals_prog) (simp_all add: val_def)
    then show "vals (\<lambda>vs. conv (nxt (clr A) vs)) [sec (val X \<omega>)] K
        = take K (simout A XA Y (price X) (tau0 A X \<omega>) @ replicate K 0)"
      by (simp only: clr_out[OF X XA Y])
  qed
  also have "\<dots> = map_spmf (\<lambda>uu. take K (simout A XA Y (price X) uu @ replicate K 0)) (map_spmf (tau0 A X) (spmf_of_set masks))"
    by (simp add: spmf.map_comp o_def)
  also have "map_spmf (tau0 A X) (spmf_of_set masks) = spmf_of_set masks"
    by (simp add: map_spmf_of_set_inj_on[OF tau_bij(2)] tau_bij(1))
  finally show ?thesis .
qed

text \<open>The main theorem.\<close>

theorem clearing_view:
  assumes C: "set C \<subseteq> {..<n}" "length C < t"
    and X: "good X" and X': "good X'" and pr: "price X' = price X"
    and own: "\<And>o1. o1 \<in> A \<Longrightarrow> o1 < B \<Longrightarrow> X' ! o1 = X ! o1 \<and> res X' o1 = res X o1"
  shows "bind_spmf (world X) (\<lambda>s. map_spmf (lview C (\<lambda>vs. conv (nxt (clr A) vs)) K s) (lcoins 1))
       = bind_spmf (world X') (\<lambda>s. map_spmf (lview C (\<lambda>vs. conv (nxt (clr A) vs)) K s) (lcoins 1))"
proof (rule view_from_values[OF C])
  show "length s = 1" if "s \<in> set_spmf (world X)" for s using that by (auto simp add: world_def)
  show "length s = 1" if "s \<in> set_spmf (world X')" for s using that by (auto simp add: world_def)
  have "map_spmf (\<lambda>s. vals (\<lambda>vs. conv (nxt (clr A) vs)) s K) (world X)
      = map_spmf (\<lambda>uu. take K (simout A X (res X) (price X) uu @ replicate K 0)) (spmf_of_set masks)"
    by (rule opened_simulated[OF X]) simp_all
  moreover have "map_spmf (\<lambda>s. vals (\<lambda>vs. conv (nxt (clr A) vs)) s K) (world X')
      = map_spmf (\<lambda>uu. take K (simout A X (res X) (price X') uu @ replicate K 0)) (spmf_of_set masks)"
    by (rule opened_simulated[OF X']) (use own in auto)
  ultimately show "map_spmf (\<lambda>s. vals (\<lambda>vs. conv (nxt (clr A) vs)) s K) (world X)
      = map_spmf (\<lambda>s. vals (\<lambda>vs. conv (nxt (clr A) vs)) s K) (world X')" by (simp only: pr)
qed

end

end
