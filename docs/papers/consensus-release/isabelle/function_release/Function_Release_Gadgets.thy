theory Function_Release_Gadgets
  imports Function_Release_Robust
begin

text \<open>
  Beaver products and the comparison as the code runs them, a round at a time
  (lib.rs: \<open>products_and\<close>, \<open>gts\<close>, \<open>below\<close>), and the simulator's version of each. The
  simulator works on the secret-free parts of the rows and opens uniform values. The two have the
  same distribution against every adversary (\<open>prods_sim\<close>, \<open>gts_sim\<close>), whatever comes after them.
\<close>

section \<open>Running a program\<close>

lemma map_uniform:
  fixes g :: "'a::finite \<Rightarrow> 'a"
  assumes "bij g"
  shows "bind_spmf (spmf_of_set (UNIV :: 'a set)) (\<lambda>x. F (g x)) = bind_spmf (spmf_of_set UNIV) F"
proof -
  have "map_spmf g (spmf_of_set UNIV) = spmf_of_set (UNIV :: 'a set)"
    using assms by (simp add: map_spmf_of_set_inj_on bij_def)
  then have "bind_spmf (spmf_of_set UNIV) F = bind_spmf (map_spmf g (spmf_of_set UNIV)) F" by simp
  then show ?thesis by (simp add: bind_map_spmf o_def)
qed

lemma bij_minus: "bij (\<lambda>a. x - a :: 'a::ab_group_add)"
  by (rule o_bij[where g = "\<lambda>a. x - a"]) (simp_all add: fun_eq_iff)

lemma bij_plus: "bij (\<lambda>a. x + a :: 'a::ab_group_add)"
  by (rule o_bij[where g = "\<lambda>a. a - x"]) (simp_all add: fun_eq_iff)

lemma bij_minus2: "bij (\<lambda>ab. (x - fst ab, y - snd ab) :: 'a::ab_group_add \<times> 'a)"
  by (rule o_bij[where g = "\<lambda>ab. (x - fst ab, y - snd ab)"]) (simp_all add: fun_eq_iff)

lemma iid_each:
  fixes g :: "'z \<Rightarrow> 'a::finite \<Rightarrow> 'a"
  assumes "\<And>z. z \<in> set zs \<Longrightarrow> bij (g z)"
  shows "bind_spmf (iid (length zs) (spmf_of_set (UNIV :: 'a set))) (\<lambda>xs. F (map2 g zs xs))
       = bind_spmf (iid (length zs) (spmf_of_set UNIV)) F"
  using assms
proof (induction zs arbitrary: F)
  case Nil
  then show ?case by simp
next
  case (Cons z zs)
  have "bind_spmf (iid (length (z # zs)) (spmf_of_set (UNIV :: 'a set))) (\<lambda>xs. F (map2 g (z # zs) xs))
      = bind_spmf (spmf_of_set UNIV) (\<lambda>x. bind_spmf (iid (length zs) (spmf_of_set UNIV)) (\<lambda>xs. F (g z x # map2 g zs xs)))"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>x. bind_spmf (iid (length zs) (spmf_of_set UNIV)) (\<lambda>xs. F (g z x # xs)))"
    by (rule bind_spmf_cong[OF refl]) (rule Cons.IH[where F = "\<lambda>ys. F (g z _ # ys)"], use Cons.prems in simp)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>x. bind_spmf (iid (length zs) (spmf_of_set UNIV)) (\<lambda>xs. F (x # xs)))"
    by (rule map_uniform[where F = "\<lambda>x. bind_spmf (iid (length zs) (spmf_of_set UNIV)) (\<lambda>xs. F (x # xs))"]) (use Cons.prems in simp)
  finally show ?case by simp
qed

text \<open>The names of the prepared rows that a comparison, a product or a coin uses. The two tables
  of a comparison are free but for their entries 0; these and the mask are computed from the
  others (PROOF.md, 1.3).\<close>

datatype item = TH nat nat | TL nat nat | IA nat | IB nat | IC nat | CO nat

locale gadgets = robust pt n f C for pt :: "nat \<Rightarrow> 'f::{field,finite}" and n f C +
  fixes num :: "'f \<Rightarrow> nat" and P LL NH :: nat
  assumes num_lt: "num x < P" and num_id: "of_nat (num x) = x"
    and num_inj: "a < P \<Longrightarrow> b < P \<Longrightarrow> (of_nat a :: 'f) = of_nat b \<Longrightarrow> a = b" and P0: "(of_nat P :: 'f) = 0"
    and LL: "0 < LL" "P \<le> NH * LL"
begin

definition indi :: "bool \<Rightarrow> 'f" where "indi b = (if b then 1 else 0)"

text \<open>The rows of table i from its free rows; \<open>c1\<close> is the constant row 1.\<close>

definition dtab :: "'f poly \<Rightarrow> (nat \<Rightarrow> 'f poly) \<Rightarrow> (nat \<Rightarrow> 'f poly) \<Rightarrow> 'f poly \<times> (nat \<Rightarrow> 'f poly) \<times> (nat \<Rightarrow> 'f poly)" where
  "dtab c1 hh ll = (let hi = (\<lambda>h. if h = 0 then c1 - (\<Sum>h\<leftarrow>[1..<NH]. hh h) else hh h);
       lo = (\<lambda>l. if l = 0 then c1 - (\<Sum>l\<leftarrow>[1..<LL]. ll l) else ll l)
     in (smult (of_nat LL) (\<Sum>h\<leftarrow>[1..<NH]. smult (of_nat h) (hh h)) + (\<Sum>l\<leftarrow>[1..<LL]. smult (of_nat l) (ll l)), hi, lo))"

definition ktab :: "(item \<Rightarrow> 'f poly) \<Rightarrow> nat \<Rightarrow> 'f poly \<times> (nat \<Rightarrow> 'f poly) \<times> (nat \<Rightarrow> 'f poly)" where
  "ktab K i = dtab (cz 1) (\<lambda>h. K (TH i h)) (\<lambda>l. K (TL i l))"
definition rtab :: "(item \<Rightarrow> 'f poly) \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow> 'f poly \<times> (nat \<Rightarrow> 'f poly) \<times> (nat \<Rightarrow> 'f poly)" where
  "rtab K i r = dtab (cr 1) (\<lambda>h. up (indi (num r div LL = h)) (K (TH i h))) (\<lambda>l. up (indi (num r mod LL = l)) (K (TL i l)))"
definition ktri :: "(item \<Rightarrow> 'f poly) \<Rightarrow> nat \<Rightarrow> 'f poly \<times> 'f poly \<times> 'f poly" where
  "ktri K q = (K (IA q), K (IB q), K (IC q))"
definition rtri :: "(item \<Rightarrow> 'f poly) \<Rightarrow> nat \<Rightarrow> 'f \<times> 'f \<Rightarrow> 'f poly \<times> 'f poly \<times> 'f poly" where
  "rtri K q ab = (up (fst ab) (K (IA q)), up (snd ab) (K (IB q)), up (fst ab * snd ab) (K (IC q)))"

abbreviation "U1 \<equiv> spmf_of_set (UNIV :: 'f set)"
abbreviation "U2 \<equiv> spmf_of_set (UNIV :: ('f \<times> 'f) set)"

text \<open>K names the secret-free parts of the prepared rows; i, q, c count the tables, triples and
  coins used; h is what has been posted. An item's secret is drawn when it is taken; that this is
  the same as drawing all of them first is \<open>erun_lrun\<close> below.\<close>

primrec lrun :: "'f adv \<Rightarrow> (item \<Rightarrow> 'f poly) \<Rightarrow> ('f, 'f poly, 'x) pr \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f hist \<Rightarrow> ('x res \<times> 'f hist) spmf" where
  "lrun adv K (Ret x) = (\<lambda>i q c h. return_spmf (Fin x, h))"
| "lrun adv K Fail = (\<lambda>i q c h. return_spmf (Bad, h))"
| "lrun adv K (Opn Fs k) = (\<lambda>i q c h. case fst (opn adv h Fs) of None \<Rightarrow> return_spmf (Stall, snd (opn adv h Fs))
     | Some vs \<Rightarrow> lrun adv K (k vs) i q c (snd (opn adv h Fs)))"
| "lrun adv K (Tab k) = (\<lambda>i q c h. bind_spmf U1 (\<lambda>r. lrun adv K (k (rtab K i r)) (Suc i) q c h))"
| "lrun adv K (Tri k) = (\<lambda>i q c h. bind_spmf U2 (\<lambda>ab. lrun adv K (k (rtri K q ab)) i (Suc q) c h))"
| "lrun adv K (Coin k) = (\<lambda>i q c h. bind_spmf U1 (\<lambda>a. lrun adv K (k (up a (K (CO c)))) i q (Suc c) h))"
| "lrun adv K (STab k) = (\<lambda>i q c h. lrun adv K (k (ktab K i)) (Suc i) q c h)"
| "lrun adv K (STri k) = (\<lambda>i q c h. lrun adv K (k (ktri K q)) i (Suc q) c h)"
| "lrun adv K (SCoin k) = (\<lambda>i q c h. lrun adv K (k (K (CO c))) i q (Suc c) h)"
| "lrun adv K (Rnd k) = (\<lambda>i q c h. bind_spmf U1 (\<lambda>x. lrun adv K (k x) i q c h))"

section \<open>Programs\<close>

text \<open>Both versions of a computation on rows share one definition; the parameter c is how a
  constant is written: \<open>cr\<close> for the validators, \<open>cz\<close> for the simulator.\<close>

fun tabs where "tabs 0 k = k []" | "tabs (Suc m) k = Tab (\<lambda>t. tabs m (\<lambda>ts. k (t # ts)))"
fun tris where "tris 0 k = k []" | "tris (Suc m) k = Tri (\<lambda>t. tris m (\<lambda>ts. k (t # ts)))"
fun coins where "coins 0 k = k []" | "coins (Suc m) k = Coin (\<lambda>t. coins m (\<lambda>ts. k (t # ts)))"
fun stabs where "stabs 0 k = k []" | "stabs (Suc m) k = STab (\<lambda>t. stabs m (\<lambda>ts. k (t # ts)))"
fun stris where "stris 0 k = k []" | "stris (Suc m) k = STri (\<lambda>t. stris m (\<lambda>ts. k (t # ts)))"
fun scoins where "scoins 0 k = k []" | "scoins (Suc m) k = SCoin (\<lambda>t. scoins m (\<lambda>ts. k (t # ts)))"
fun rnds where "rnds 0 k = k []" | "rnds (Suc m) k = Rnd (\<lambda>t. rnds m (\<lambda>ts. k (t # ts)))"
fun rnds2 where "rnds2 0 k = k []" | "rnds2 (Suc m) k = Rnd (\<lambda>d. Rnd (\<lambda>e. rnds2 m (\<lambda>ts. k ((d, e) # ts))))"

definition flat :: "('a \<times> 'a) list \<Rightarrow> 'a list" where "flat ps = concat (map (\<lambda>p. [fst p, snd p]) ps)"
fun unflat :: "'a list \<Rightarrow> ('a \<times> 'a) list" where "unflat (x # y # zs) = (x, y) # unflat zs" | "unflat _ = []"

definition bee :: "('f \<Rightarrow> 'f poly) \<Rightarrow> 'f poly \<times> 'f poly \<times> 'f poly \<Rightarrow> 'f \<times> 'f \<Rightarrow> 'f poly" where
  "bee c t de = snd (snd t) + smult (fst de) (fst (snd t)) + smult (snd de) (fst t) + c (fst de * snd de)"

definition dif :: "'f poly \<times> 'f poly \<Rightarrow> 'f poly \<times> 'f poly \<times> 'f poly \<Rightarrow> 'f poly \<times> 'f poly" where
  "dif xy t = (fst xy - fst t, snd xy - fst (snd t))"

text \<open>Products of the pairs \<open>xys\<close>, opened together with the rows \<open>ext\<close>.\<close>

definition prods where
  "prods xys ext k = tris (length xys) (\<lambda>ts. Opn (flat (map2 dif xys ts) @ ext)
     (\<lambda>vs. k (map2 (bee cr) ts (unflat (take (2 * length xys) vs))) (drop (2 * length xys) vs)))"

definition sprods where
  "sprods xys ext k = stris (length xys) (\<lambda>ts. rnds2 (length xys) (\<lambda>ds. 
     Opn (flat (map2 (\<lambda>d p. (up (fst d) (fst p), up (snd d) (snd p))) ds (map2 dif xys ts)) @ ext)
     (\<lambda>vs. k (map2 (bee cz) ts (unflat (take (2 * length xys) vs))) (drop (2 * length xys) vs))))"

definition thr :: "int \<Rightarrow> 'f \<Rightarrow> nat \<Rightarrow> nat" where
  "thr bound c i = (if i = 0 then num (c - 1) + 1 else num (c - of_int bound))"

text \<open>\<open>below\<close>: a row for "the mask is below a", up to a product.\<close>

definition bel :: "('f \<Rightarrow> 'f poly) \<Rightarrow> 'f poly \<times> (nat \<Rightarrow> 'f poly) \<times> (nat \<Rightarrow> 'f poly) \<Rightarrow> nat \<Rightarrow> 'f poly \<times> ('f poly \<times> 'f poly) option" where
  "bel c t a = (if a = 0 then (c 0, None) else if P \<le> a then (c 1, None)
     else (\<Sum>h\<leftarrow>[0..<a div LL]. fst (snd t) h,
       if a mod LL = 0 then None else Some (fst (snd t) (a div LL), \<Sum>l\<leftarrow>[0..<a mod LL]. snd (snd t) l)))"

fun wants :: "('a \<times> 'b option) list \<Rightarrow> 'b list" where
  "wants [] = []" | "wants ((x, None) # bs) = wants bs" | "wants ((x, Some r) # bs) = r # wants bs"
fun fill :: "('f poly \<times> 'b option) list \<Rightarrow> 'f poly list \<Rightarrow> 'f poly list" where
  "fill [] rs = []" | "fill ((x, None) # bs) rs = x # fill bs rs"
| "fill ((x, Some _) # bs) rs = (x + hd rs) # fill bs (tl rs)"

definition bels where
  "bels c bound ts vs = flat (map2 (\<lambda>t v. (bel c t (thr bound v 0), bel c t (thr bound v 1))) ts vs)"
definition signs where
  "signs c bound vs rs = map2 (\<lambda>v ab. fst ab - snd ab + c (indi (thr bound v 0 \<le> thr bound v 1))) vs (unflat rs)"

definition gts where
  "gts bound xs k = tabs (length xs) (\<lambda>ts. Opn (map2 (\<lambda>x t. x + fst t) xs ts) (\<lambda>vs.
     prods (wants (bels cr bound ts vs)) [] (\<lambda>rs _. k (signs cr bound vs (fill (bels cr bound ts vs) rs)))))"

definition sgts where
  "sgts bound xs k = stabs (length xs) (\<lambda>ts. rnds (length xs) (\<lambda>us. Opn (map2 up us (map2 (\<lambda>x t. x + fst t) xs ts)) (\<lambda>vs.
     sprods (wants (bels cz bound ts vs)) [] (\<lambda>rs _. k (signs cz bound vs (fill (bels cz bound ts vs) rs))))))"

section \<open>What the prepared items are\<close>

definition wfK :: "(item \<Rightarrow> 'f poly) \<Rightarrow> bool" where "wfK K \<longleftrightarrow> (\<forall>x. zr (K x))"

lemma U2: "bind_spmf U2 F = bind_spmf U1 (\<lambda>d. bind_spmf U1 (\<lambda>e. F (d, e)))"
proof -
  have "U2 = pair_spmf U1 U1" by (simp add: pair_spmf_of_set)
  then show ?thesis by (simp add: pair_spmf_alt_def)
qed

lemma upt_shift: "[q..<q + Suc m] = q # [Suc q..<Suc q + m]" by (simp add: upt_conv_Cons)

lemma lrun_tris: "lrun adv K (tris m k) i q c h
   = bind_spmf (iid m U2) (\<lambda>abs. lrun adv K (k (map2 (rtri K) [q..<q + m] abs)) i (q + m) c h)"
proof (induction m arbitrary: k q)
  case 0
  then show ?case by simp
next
  case (Suc m)
  show ?case unfolding tris.simps lrun.simps Suc upt_shift by (simp add: bind_map_spmf o_def)
qed

lemma lrun_tabs: "lrun adv K (tabs m k) i q c h
   = bind_spmf (iid m U1) (\<lambda>rs. lrun adv K (k (map2 (rtab K) [i..<i + m] rs)) (i + m) q c h)"
proof (induction m arbitrary: k i)
  case 0
  then show ?case by simp
next
  case (Suc m)
  show ?case unfolding tabs.simps lrun.simps Suc upt_shift by (simp add: bind_map_spmf o_def)
qed

lemma lrun_coins: "lrun adv K (coins m k) i q c h
   = bind_spmf (iid m U1) (\<lambda>as. lrun adv K (k (map2 (\<lambda>x a. up a (K (CO x))) [c..<c + m] as)) i q (c + m) h)"
proof (induction m arbitrary: k c)
  case 0
  then show ?case by simp
next
  case (Suc m)
  show ?case unfolding coins.simps lrun.simps Suc upt_shift by (simp add: bind_map_spmf o_def)
qed

lemma lrun_stris: "lrun adv K (stris m k) i q c h = lrun adv K (k (map (ktri K) [q..<q + m])) i (q + m) c h"
proof (induction m arbitrary: k q)
  case (Suc m)
  show ?case unfolding stris.simps lrun.simps Suc upt_shift by simp
qed simp

lemma lrun_stabs: "lrun adv K (stabs m k) i q c h = lrun adv K (k (map (ktab K) [i..<i + m])) (i + m) q c h"
proof (induction m arbitrary: k i)
  case (Suc m)
  show ?case unfolding stabs.simps lrun.simps Suc upt_shift by simp
qed simp

lemma lrun_scoins: "lrun adv K (scoins m k) i q c h = lrun adv K (k (map (\<lambda>x. K (CO x)) [c..<c + m])) i q (c + m) h"
proof (induction m arbitrary: k c)
  case (Suc m)
  show ?case unfolding scoins.simps lrun.simps Suc upt_shift by simp
qed simp

lemma lrun_rnds: "lrun adv K (rnds m k) i q c h = bind_spmf (iid m U1) (\<lambda>us. lrun adv K (k us) i q c h)"
  by (induction m arbitrary: k) (simp_all add: bind_map_spmf o_def)

lemma lrun_rnds2: "lrun adv K (rnds2 m k) i q c h = bind_spmf (iid m U2) (\<lambda>us. lrun adv K (k us) i q c h)"
  by (induction m arbitrary: k) (simp_all add: U2 bind_map_spmf o_def)

text \<open>A round of two programs that open the same rows.\<close>

lemma lrun_Opn:
  assumes "\<And>F. F \<in> set Fs \<Longrightarrow> degree F \<le> f"
  shows "lrun adv K (Opn Fs k) i q c h = (if okr adv h Fs
     then lrun adv K (k (map (\<lambda>F. poly F 0) Fs)) i q c (h @ [(posts Fs, adv h (posts Fs))])
     else return_spmf (Stall, h @ [(posts Fs, adv h (posts Fs))]))"
  by (simp add: opn_val[OF assms])

lemma lrun_Opn_cong:
  assumes "Fs = Fs'" "\<And>F. F \<in> set Fs \<Longrightarrow> degree F \<le> f"
    and "\<And>h. lrun adv K (k (map (\<lambda>F. poly F 0) Fs)) i q c h = lrun adv K (k' (map (\<lambda>F. poly F 0) Fs)) i q c h"
  shows "lrun adv K (Opn Fs k) i q c h = lrun adv K (Opn Fs' k') i q c h"
  by (simp only: assms(1)[symmetric] lrun_Opn[OF assms(2)] assms(3))

lemma sum_indi: "distinct xs \<Longrightarrow> (\<Sum>h\<leftarrow>xs. indi (x = h)) = indi (x \<in> set xs)"
  by (induction xs) (auto simp add: indi_def)

lemma sum_indi_w: "distinct xs \<Longrightarrow> (\<Sum>h\<leftarrow>xs. of_nat h * indi (x = h)) = (if x \<in> set xs then of_nat x else (0 :: 'f))"
  by (induction xs) (auto simp add: indi_def)

lemma dtab_up:
  fixes Kh Kl :: "nat \<Rightarrow> 'f poly"
  assumes a: "a < NH" and b: "b < LL"
  defines "R \<equiv> dtab (cr 1) (\<lambda>h. up (indi (a = h)) (Kh h)) (\<lambda>l. up (indi (b = l)) (Kl l))" and "S \<equiv> dtab (cz 1) Kh Kl"
  shows "fst R = up (of_nat (a * LL + b)) (fst S)"
    and "h < NH \<Longrightarrow> fst (snd R) h = up (indi (a = h)) (fst (snd S) h)"
    and "l < LL \<Longrightarrow> snd (snd R) l = up (indi (b = l)) (snd (snd S) l)"
proof -
  have w: "(\<Sum>h\<leftarrow>[1..<m]. of_nat h * indi (x = h)) = (of_nat x :: 'f)" if "x < m" for x m
    unfolding sum_indi_w[OF distinct_upt] using that by (cases x) auto
  show "fst R = up (of_nat (a * LL + b)) (fst S)"
    unfolding R_def S_def dtab_def Let_def fst_conv up_smult up_sum up_add w[OF a] w[OF b] by (simp add: mult.commute)
  have z: "1 - (\<Sum>h\<leftarrow>[1..<m]. indi (x = h)) = indi (x = 0)" if "x < m" for x m
    unfolding sum_indi[OF distinct_upt] using that by (auto simp add: indi_def)
  show "fst (snd R) h = up (indi (a = h)) (fst (snd S) h)" if "h < NH"
    unfolding R_def S_def dtab_def Let_def fst_conv snd_conv up_sum up_cr[of 1] up_diff z[OF a] by simp
  show "snd (snd R) l = up (indi (b = l)) (snd (snd S) l)" if "l < LL"
    unfolding R_def S_def dtab_def Let_def snd_conv up_sum up_cr[of 1] up_diff z[OF b] by simp
qed

lemma hi_lt: "num r div LL < NH"
  using num_lt[of r] LL(2) by (intro less_mult_imp_div_less) linarith

lemma rtab_up:
  "fst (rtab K i r) = up r (fst (ktab K i))"
  "h < NH \<Longrightarrow> fst (snd (rtab K i r)) h = up (indi (num r div LL = h)) (fst (snd (ktab K i)) h)"
  "l < LL \<Longrightarrow> snd (snd (rtab K i r)) l = up (indi (num r mod LL = l)) (snd (snd (ktab K i)) l)"
  using dtab_up[where a = "num r div LL" and b = "num r mod LL" and Kh = "\<lambda>h. K (TH i h)" and Kl = "\<lambda>l. K (TL i l)", OF hi_lt] LL(1)
  by (simp_all only: rtab_def ktab_def mod_less_divisor div_mult_mod_eq num_id)

lemma ktab_zr:
  assumes "wfK K"
  shows "zr (fst (ktab K i))" "zr (fst (snd (ktab K i)) h)" "zr (snd (snd (ktab K i)) l)"
  using assms unfolding wfK_def ktab_def dtab_def Let_def by (auto intro!: zrs)

section \<open>Products\<close>

lemma length_flat [simp]: "length (flat ps) = 2 * length ps" by (induction ps) (simp_all add: flat_def)
lemma unflat_flat [simp]: "unflat (flat ps) = ps" by (induction ps) (simp_all add: flat_def)
lemma flat_Nil [simp]: "flat [] = []" and flat_Cons [simp]: "flat (p # ps) = fst p # snd p # flat ps" by (simp_all add: flat_def)
lemma map_flat: "map g (flat ps) = flat (map (\<lambda>p. (g (fst p), g (snd p))) ps)" by (induction ps) simp_all
lemma set_flat: "set (flat ps) = fst ` set ps \<union> snd ` set ps" by (induction ps) auto

lemma ball_flat: "\<forall>x\<in>set ps. Q (fst x) \<and> Q (snd x) \<Longrightarrow> \<forall>y\<in>set (flat ps). Q y"
  by (induction ps) simp_all

lemma bee_up:
  assumes "ab = (a, b)" "de = (x - a, y - b)"
  shows "bee cr (rtri K q ab) de = up (x * y) (bee cz (ktri K q) de)"
proof -
  have "bee cr (rtri K q ab) de = up (a * b + (x - a) * b + (y - b) * a + (x - a) * (y - b)) (bee cz (ktri K q) de)"
    unfolding bee_def rtri_def ktri_def assms fst_conv snd_conv up_smult up_cr up_add by simp
  also have "a * b + (x - a) * b + (y - b) * a + (x - a) * (y - b) = x * y" by (simp add: algebra_simps)
  finally show ?thesis .
qed

lemma bee_zr: "wfK K \<Longrightarrow> zr (bee cz (ktri K q) de)"
  unfolding wfK_def bee_def ktri_def by (auto intro!: zrs)

text \<open>\<open>zs\<close> lists the factors: the secret and the secret-free part of each.\<close>

theorem prods_sim:
  fixes zs :: "(('f \<times> 'f poly) \<times> ('f \<times> 'f poly)) list" and es :: "('f \<times> 'f poly) list"
  assumes K: "wfK K" and zs: "\<And>z. z \<in> set zs \<Longrightarrow> zr (snd (fst z)) \<and> zr (snd (snd z))" and es: "\<And>e. e \<in> set es \<Longrightarrow> zr (snd e)"
    and k: "\<And>Rs h. length Rs = length zs \<Longrightarrow> (\<And>R. R \<in> set Rs \<Longrightarrow> zr R) \<Longrightarrow>
       lrun adv K (k (map2 up (map (\<lambda>z. fst (fst z) * fst (snd z)) zs) Rs) (map fst es)) i (q + length zs) c h
     = lrun adv K (k' Rs (map fst es)) i (q + length zs) c h"
  shows "lrun adv K (prods (map (\<lambda>z. (up (fst (fst z)) (snd (fst z)), up (fst (snd z)) (snd (snd z)))) zs) (map (\<lambda>e. up (fst e) (snd e)) es) k) i q c h
       = lrun adv K (sprods (map (\<lambda>z. (snd (fst z), snd (snd z))) zs) (map (\<lambda>e. up (fst e) (snd e)) es) k') i q c h"
proof -
  let ?m = "length zs" and ?Q = "[q..<q + length zs]" and ?E = "map (\<lambda>e. up (fst e) (snd e)) es"
  let ?xys = "map (\<lambda>z. (up (fst (fst z)) (snd (fst z)), up (fst (snd z)) (snd (snd z)))) zs"
  let ?kxys = "map (\<lambda>z. (snd (fst z), snd (snd z))) zs"
  define g where "g = (\<lambda>(z :: ('f \<times> 'f poly) \<times> ('f \<times> 'f poly)) (ab :: 'f \<times> 'f). (fst (fst z) - fst ab, fst (snd z) - snd ab))"
  define G where "G = (\<lambda>ds. lrun adv K (Opn (flat (map2 (\<lambda>d p. (up (fst d) (fst p), up (snd d) (snd p))) ds (map2 dif ?kxys (map (ktri K) ?Q))) @ ?E)
     (\<lambda>vs. k' (map2 (bee cz) (map (ktri K) ?Q) (unflat (take (2 * ?m) vs))) (drop (2 * ?m) vs))) i (q + ?m) c h)"
  have r: "lrun adv K (sprods ?kxys ?E k') i q c h = bind_spmf (iid ?m U2) G"
    unfolding sprods_def lrun_stris lrun_rnds2 length_map G_def by simp
  have l: "lrun adv K (Opn (flat (map2 dif ?xys (map2 (rtri K) ?Q abs)) @ ?E)
     (\<lambda>vs. k (map2 (bee cr) (map2 (rtri K) ?Q abs) (unflat (take (2 * ?m) vs))) (drop (2 * ?m) vs))) i (q + ?m) c h = G (map2 g zs abs)"
    if "abs \<in> set_spmf (iid ?m U2)" for abs
  proof -
    have la: "length abs = ?m" using that by (rule set_iid_length)
    let ?ds = "map2 g zs abs"
    let ?Z = "map2 dif ?kxys (map (ktri K) ?Q)"
    let ?op = "map2 (\<lambda>d p. (up (fst d) (fst p), up (snd d) (snd p))) ?ds ?Z"
    have e: "map2 dif ?xys (map2 (rtri K) ?Q abs) = ?op"
      by (rule nth_equalityI) (simp_all add: la dif_def rtri_def ktri_def g_def up_diff)
    have zZ': "zr (fst (?Z ! j))" "zr (snd (?Z ! j))" if "j < ?m" for j
      using zs[OF nth_mem[OF that]] K that by (simp_all add: dif_def ktri_def wfK_def zr_diff)
    have zZ: "zr (fst p) \<and> zr (snd p)" if p: "p \<in> set ?Z" for p
    proof -
      from p[unfolded in_set_conv_nth] obtain j where j: "j < length ?Z" "?Z ! j = p" by blast
      have "j < ?m" using j(1) by simp
      then show ?thesis unfolding j(2)[symmetric] using zZ' by blast
    qed
    have dg: "degree F \<le> f" if "F \<in> set (flat ?op @ ?E)" for F
    proof -
      have gen: "\<forall>x\<in>set (map2 (\<lambda>d p. (up (fst d) (fst p), up (snd d) (snd p))) ds Z). degree (fst x) \<le> f \<and> degree (snd x) \<le> f"
        if "\<forall>p\<in>set Z. zr (fst p) \<and> zr (snd p)" for ds :: "('f \<times> 'f) list" and Z
      proof
        fix x assume "x \<in> set (map2 (\<lambda>d p. (up (fst d) (fst p), up (snd d) (snd p))) ds Z)"
        then obtain d p where dp: "(d, p) \<in> set (zip ds Z)" "x = (up (fst d) (fst p), up (snd d) (snd p))" by force
        have "p \<in> set Z" using dp(1) by (rule set_zip_rightD)
        then show "degree (fst x) \<le> f \<and> degree (snd x) \<le> f" using that by (simp add: dp(2) up_deg)
      qed
      have "\<forall>x\<in>set ?op. degree (fst x) \<le> f \<and> degree (snd x) \<le> f" by (rule gen) (use zZ in blast)
      then have a: "\<forall>F\<in>set (flat ?op). degree F \<le> f" by (rule ball_flat)
      have b: "\<forall>F\<in>set ?E. degree F \<le> f" using es up_deg by simp
      from that have "F \<in> set (flat ?op) \<or> F \<in> set ?E" by (simp only: set_append Un_iff)
      then show ?thesis by (rule disjE) (rule bspec[OF a], assumption, rule bspec[OF b])
    qed
    have "map (\<lambda>p. (poly (fst p) 0, poly (snd p) 0)) ?op = ?ds"
      by (rule nth_equalityI) (use zZ' in \<open>simp_all add: la up_0 del: nth_zip\<close>, simp add: la up_0 zZ')
    then have v: "map (\<lambda>F. poly F 0) (flat ?op @ ?E) = flat ?ds @ map fst es"
      by (auto simp add: map_flat up_0 es)
    have t: "take (2 * ?m) (flat ?ds @ map fst es) = flat ?ds" "drop (2 * ?m) (flat ?ds @ map fst es) = map fst es"
      by (simp_all add: la)
    let ?Rs = "map2 (bee cz) (map (ktri K) ?Q) ?ds"
    have res: "map2 (bee cr) (map2 (rtri K) ?Q abs) ?ds = map2 up (map (\<lambda>z. fst (fst z) * fst (snd z)) zs) ?Rs"
    proof (rule nth_equalityI)
      fix j assume "j < length (map2 (bee cr) (map2 (rtri K) ?Q abs) ?ds)"
      then have j: "j < ?m" by simp
      have "bee cr (rtri K (q + j) (abs ! j)) (g (zs ! j) (abs ! j))
          = up (fst (fst (zs ! j)) * fst (snd (zs ! j))) (bee cz (ktri K (q + j)) (g (zs ! j) (abs ! j)))"
        by (rule bee_up[where a = "fst (abs ! j)" and b = "snd (abs ! j)"]) (simp_all add: g_def)
      then show "map2 (bee cr) (map2 (rtri K) ?Q abs) ?ds ! j = map2 up (map (\<lambda>z. fst (fst z) * fst (snd z)) zs) ?Rs ! j"
        using j by (simp add: la)
    qed (simp add: la)
    show ?thesis unfolding G_def
    proof (rule lrun_Opn_cong)
      show "flat (map2 dif ?xys (map2 (rtri K) ?Q abs)) @ ?E = flat ?op @ ?E" by (simp only: e)
      show "degree F \<le> f" if "F \<in> set (flat (map2 dif ?xys (map2 (rtri K) ?Q abs)) @ ?E)" for F
        using that dg unfolding e by blast
      show "lrun adv K (k (map2 (bee cr) (map2 (rtri K) ?Q abs) (unflat (take (2 * ?m) (map (\<lambda>F. poly F 0) (flat (map2 dif ?xys (map2 (rtri K) ?Q abs)) @ ?E)))))
          (drop (2 * ?m) (map (\<lambda>F. poly F 0) (flat (map2 dif ?xys (map2 (rtri K) ?Q abs)) @ ?E)))) i (q + ?m) c h
        = lrun adv K (k' (map2 (bee cz) (map (ktri K) ?Q) (unflat (take (2 * ?m) (map (\<lambda>F. poly F 0) (flat (map2 dif ?xys (map2 (rtri K) ?Q abs)) @ ?E)))))
          (drop (2 * ?m) (map (\<lambda>F. poly F 0) (flat (map2 dif ?xys (map2 (rtri K) ?Q abs)) @ ?E)))) i (q + ?m) c h" for h
        unfolding e v t unflat_flat res by (rule k) (auto simp add: la dest!: set_zip_leftD intro!: bee_zr[OF K])
    qed
  qed
  have "lrun adv K (prods ?xys ?E k) i q c h = bind_spmf (iid ?m U2) (\<lambda>abs. G (map2 g zs abs))"
    unfolding prods_def lrun_tris length_map by (rule bind_spmf_cong[OF refl]) (rule l)
  also have "\<dots> = bind_spmf (iid ?m U2) G" by (rule iid_each) (simp add: g_def bij_minus2)
  finally show ?thesis by (simp only: r)
qed

end

end
