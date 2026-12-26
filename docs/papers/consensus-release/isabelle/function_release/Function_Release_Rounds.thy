theory Function_Release_Rounds
  imports Function_Release_Compare Function_Release_Order Function_Release_Clamp
begin

text \<open>
  The clearing in both modes, round by round, as the validators run it (clear.rs: \<open>reach\<close>,
  \<open>search\<close>, \<open>clamp\<close>, \<open>allocate\<close>; turning.rs), and the simulator's version. The fills are computed
  under the sharing: the units at the price are split by side, the 2 B residuals are searched in
  blocks of width \<open>csz (2 * B)\<close> without opening a sign, and what is opened is the fill plus its pad. The validators' program (\<open>rclr\<close>) gets the
  rows of the live orders. The simulator's (\<open>sclr\<close>) gets the secret-free parts of these rows,
  the number of orders, the price, uniform values \<open>xv\<close> for the digit openings, and the padded
  results \<open>zv\<close>. The main statement is \<open>clear_sim\<close>: against every adversary the two have the
  same distribution of what is posted, and end with the same result.
\<close>

section \<open>Programs\<close>

locale rounds = gadgets pt n f C num P LL NH + order_shape wz bts
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and n f C num P LL NH wz bts +
  fixes stp :: "nat \<Rightarrow> nat list" and bit :: bool and nc nl :: nat and wts :: "'f list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f"
  assumes stp: "w \<in> set wz \<Longrightarrow> sum_list (stp w) = w" and wz: "wz \<noteq> []"
    and bit: "bit \<Longrightarrow> bts = 0"
begin

text \<open>The rows of live order o after placing: digit j has value h; the scalar of digit j; their
  product; the side; the quantity; the first scalar times the side; the pad.\<close>

end

datatype prow = PE nat nat nat | PA nat nat | PT nat nat nat | PS nat | PQ nat | PL nat | PP nat

context rounds
begin

definition scaled :: "nat \<Rightarrow> bool" where "scaled j \<longleftrightarrow> 0 < j \<or> bts \<noteq> 0"
definition bd :: "nat \<Rightarrow> int" where "bd B = int (max B 1 * (if bts = 0 then 1 else 2 ^ bts - 1))"

text \<open>Local computations on rows.\<close>

definition at0 where "at0 c pl = (\<lambda>o1. if bts = 0 then c 1 else pl (PQ o1))"
definition gg where "gg pl j x o1 h = (if scaled j then smult (x o1) (pl (PE o1 j h)) + pl (PT o1 j h) else pl (PE o1 j h))"
definition su' where "su' pl j x su o1 = (if j = 0 \<and> bts \<noteq> 0 then smult (x o1) (pl (PS o1)) + pl (PL o1) else su o1)"
definition rowf where
  "rowf B pl w j x st su h = (\<Sum>o1\<leftarrow>[0..<B]. st o1 + (\<Sum>h'\<leftarrow>[Suc h..<2 ^ w]. gg pl j x o1 h') - su o1)"
definition st' where "st' pl w j x st d o1 = st o1 + (\<Sum>h'\<leftarrow>[Suc d..<2 ^ w]. gg pl j x o1 h')"

text \<open>The clamp. \<open>sl\<close> are the units at the price of the sellers; \<open>wrow i\<close> is what the i-th turn takes,
  \<open>rrow k\<close> what is left before the k-th; \<open>us\<close> are the signs of the heads of the blocks, \<open>erow j\<close> marks
  the block in which the signs turn, \<open>pk\<close> the residuals of the marked block, \<open>brow q\<close> its place q,
  \<open>vs\<close> the signs of its places but the first; \<open>mrow k\<close> is the positive part of \<open>rrow k\<close>, and \<open>frow o1\<close>
  the fill.\<close>

definition wrow where "wrow B aa sl i = (if i < B then aa i - sl ! i else sl ! (2 * B - 1 - i))"
definition rrow where
  "rrow B aa st su sl k = (\<Sum>o2\<leftarrow>[0..<B]. su o2 - st o2) - (\<Sum>i\<leftarrow>[0..<k]. wrow B aa sl i)"
definition erow where "erow m us j = (if Suc j < cct m then us ! j - us ! Suc j else us ! j)"
definition brow where
  "brow m pk q = (\<Sum>j\<leftarrow>[0..<cct m]. if j * csz m + q < m then pk ! (j * csz m + q) else 0)"
definition cfac where
  "cfac m x us pk vs kb = (if snd kb then (vs ! (fst kb mod csz m - 1), pk ! fst kb) else (us ! Suc (fst kb div csz m), x (fst kb)))"
definition lkp :: "(nat \<times> bool) list \<Rightarrow> 'f poly list \<Rightarrow> nat \<times> bool \<Rightarrow> 'f poly" where "lkp ks ts y = the (map_of (zip ks ts) y)"
definition mrow where
  "mrow m pk ts k = (if k < m then (if Suc (k div csz m) < cct m then lkp (clst m) ts (k, False) else 0)
     + (if 0 < k mod csz m then lkp (clst m) ts (k, True) else pk ! k) else 0)"
definition frow where
  "frow B st pk ts o1 = st o1 + ((mrow (2 * B) pk ts o1 - mrow (2 * B) pk ts (Suc o1))
     + (mrow (2 * B) pk ts (2 * B - 1 - o1) - mrow (2 * B) pk ts (2 * B - o1)))"

text \<open>The certificate: units are conserved, and a fill at the price is all of the order or nothing.
  Its \<open>nl\<close> limbs are the coordinates of one element of the extension field; \<open>w\<close> is one limb of the
  weights.\<close>

definition acc where
  "acc B w x su tm = smult (w 0) (\<Sum>o1\<leftarrow>[0..<B]. x o1 - su o1) + (\<Sum>o1\<leftarrow>[0..<B]. smult (w (Suc o1)) (tm ! o1))"
definition arg where
  "arg B st aa x = map (\<lambda>o1. (x o1 - st o1, aa o1 - (x o1 - st o1))) [0..<B]"

text \<open>The validators' program. A sign that is neither 0 nor 1, or a one after a zero, and a
  certificate that is not 0 stop the batch with an error.\<close>

definition rreach where
  "rreach B pl j aa k = (if scaled j then Opn (map (\<lambda>o1. aa o1 - pl (PA o1 j)) [0..<B]) (\<lambda>vs. k (\<lambda>o1. if o1 < B then vs ! o1 else 0)) else k (\<lambda>_. 0))"

definition serr :: "'f list \<Rightarrow> bool" where "serr vs = (\<exists>x\<in>set (dropWhile (\<lambda>x. x = 1) vs). x \<noteq> 0)"

fun rsteps where
  "rsteps b ex [] lo k = k lo"
| "rsteps b ex (s # ss) lo k = gts b (map ex (tests s (2 ^ sum_list ss) lo)) (\<lambda>rs. Opn rs (\<lambda>vs.
     if serr vs then Fail else rsteps b ex ss (lo + above (map (\<lambda>x. x = 1) vs) * 2 ^ sum_list ss) k))"

fun rsrch where
  "rsrch B pl [] j pre aa st su k = k pre aa st su"
| "rsrch B pl (w # ws) j pre aa st su k = rreach B pl j aa (\<lambda>x.
     rsteps (bd B) (rowf B pl w j x st (su' pl j x su)) (stp w) 0 (\<lambda>d.
       rsrch B pl ws (Suc j) (pre * 2 ^ w + d) (\<lambda>o1. gg pl j x o1 d) (st' pl w j x st d) (su' pl j x su) k))"

definition rfin where
  "rfin B pl p v = Opn (map (\<lambda>o1. v o1 + pl (PP o1)) [0..<B]) (\<lambda>zs. Ret (p, zs))"

definition rclamp where
  "rclamp B sel aa st su k = prods (map (\<lambda>o1. (aa o1, sel o1)) [0..<B]) [] (\<lambda>sl _.
     gts (bd B) (map (\<lambda>j. rrow B aa st su sl (j * csz (2 * B))) [0..<cct (2 * B)]) (\<lambda>us.
     prods (map (\<lambda>i. (erow (2 * B) us (i div csz (2 * B)), rrow B aa st su sl i)) [0..<2 * B]) [] (\<lambda>pk _.
     gts (bd B) (map (brow (2 * B) pk) [1..<csz (2 * B)]) (\<lambda>vs.
     prods (map (cfac (2 * B) (rrow B aa st su sl) us pk vs) (clst (2 * B))) [] (\<lambda>ts _.
     k (frow B st pk ts))))))"

definition rfill where
  "rfill B pl p aa st su = rclamp B (\<lambda>o1. pl (PS o1)) aa st su (\<lambda>x. if \<not> bit then rfin B pl p x
     else coins nc (\<lambda>co. prods (arg B st aa x) co (\<lambda>tm cv.
       Opn (map (\<lambda>l. acc B (wts cv l) x su tm) [0..<nl]) (\<lambda>ce.
         if \<forall>y\<in>set ce. y = 0 then rfin B pl p x else Fail))))"

definition rclr where
  "rclr B pl = rsrch B pl wz 0 0 (at0 cr pl) (\<lambda>_. 0) (\<lambda>o1. pl (PS o1)) (rfill B pl)"

text \<open>The simulator's program: the same computations on secret-free parts, and every opened
  value drawn or computed from p0, xv and zv.\<close>

definition sreach where
  "sreach xv B pl j aa k = (if scaled j then Opn (map (\<lambda>o1. up (xv o1 j) (aa o1 - pl (PA o1 j))) [0..<B]) (\<lambda>vs. k (\<lambda>o1. if o1 < B then vs ! o1 else 0)) else k (\<lambda>_. 0))"

fun ssteps where
  "ssteps b Q ex [] lo k = k lo"
| "ssteps b Q ex (s # ss) lo k = sgts b (map ex (tests s (2 ^ sum_list ss) lo)) (\<lambda>rs.
     Opn (map2 up (map (\<lambda>h. indi (Q h)) (tests s (2 ^ sum_list ss) lo)) rs) (\<lambda>_.
     ssteps b Q ex ss (snd (kstep Q s (2 ^ sum_list ss) lo)) k))"

fun ssrch where
  "ssrch p0 xv B pl [] j pre aa st su k = k pre aa st su"
| "ssrch p0 xv B pl (w # ws) j pre aa st su k = sreach xv B pl j aa (\<lambda>x.
     ssteps (bd B) (\<lambda>h. level (sum_list ws) w pre h < p0) (rowf B pl w j x st (su' pl j x su)) (stp w) 0 (\<lambda>d.
       ssrch p0 xv B pl ws (Suc j) (pre * 2 ^ w + d) (\<lambda>o1. gg pl j x o1 d) (st' pl w j x st d) (su' pl j x su) k))"

definition sfin where
  "sfin zv B pl p v = Opn (map (\<lambda>o1. up (zv o1) (v o1 + pl (PP o1))) [0..<B]) (\<lambda>zs. Ret (p, zs))"

definition sclamp where
  "sclamp B sel aa st su k = sprods (map (\<lambda>o1. (aa o1, sel o1)) [0..<B]) [] (\<lambda>sl _.
     sgts (bd B) (map (\<lambda>j. rrow B aa st su sl (j * csz (2 * B))) [0..<cct (2 * B)]) (\<lambda>us.
     sprods (map (\<lambda>i. (erow (2 * B) us (i div csz (2 * B)), rrow B aa st su sl i)) [0..<2 * B]) [] (\<lambda>pk _.
     sgts (bd B) (map (brow (2 * B) pk) [1..<csz (2 * B)]) (\<lambda>vs.
     sprods (map (cfac (2 * B) (rrow B aa st su sl) us pk vs) (clst (2 * B))) [] (\<lambda>ts _.
     k (frow B st pk ts))))))"

definition sfill where
  "sfill zv B pl p aa st su = sclamp B (\<lambda>o1. pl (PS o1)) aa st su (\<lambda>x. if \<not> bit then sfin zv B pl p x
     else scoins nc (\<lambda>co. rnds nc (\<lambda>cs. sprods (arg B st aa x) (map2 up cs co) (\<lambda>tm cv.
       Opn (map (\<lambda>l. up 0 (acc B (wts cv l) x su tm)) [0..<nl]) (\<lambda>_. sfin zv B pl p x)))))"

definition sclr where
  "sclr p0 xv zv B pl = ssrch p0 xv B pl wz 0 0 (at0 cz pl) (\<lambda>_. 0) (\<lambda>o1. pl (PS o1)) (sfill zv B pl)"

section \<open>The secrets of the rows of a book\<close>

definition sup1 :: "block \<Rightarrow> nat" where "sup1 b = (if snd (snd b) then fst (snd b) else 0)"

text \<open>a: the scalars; \<open>pad\<close>: the pads.\<close>

fun sp :: "block list \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> prow \<Rightarrow> 'f" where
  "sp X a pad (PE o1 j h) = indi (dig (sum_list (drop (Suc j) wz)) (wz ! j) (X ! o1) = h)"
| "sp X a pad (PA o1 j) = a o1 j"
| "sp X a pad (PT o1 j h) = a o1 j * indi (dig (sum_list (drop (Suc j) wz)) (wz ! j) (X ! o1) = h)"
| "sp X a pad (PS o1) = indi (snd (snd (X ! o1)))"
| "sp X a pad (PQ o1) = of_nat (fst (snd (X ! o1)))"
| "sp X a pad (PL o1) = a o1 0 * indi (snd (snd (X ! o1)))"
| "sp X a pad (PP o1) = pad o1"

fun prok :: "nat \<Rightarrow> prow \<Rightarrow> bool" where
  "prok B (PE o1 j h) = (o1 < B \<and> j < length wz \<and> h < 2 ^ (wz ! j))"
| "prok B (PA o1 j) = (o1 < B \<and> j < length wz)"
| "prok B (PT o1 j h) = (o1 < B \<and> j < length wz \<and> h < 2 ^ (wz ! j))"
| "prok B (PS o1) = (o1 < B)" | "prok B (PQ o1) = (o1 < B)" | "prok B (PL o1) = (o1 < B)" | "prok B (PP o1) = (o1 < B)"

text \<open>What the search's rows hold when digit j is reached; what order o's result unpads to.\<close>

definition atv :: "block list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f" where
  "atv X o1 j = of_nat (uat (sum_list (drop j wz)) (price X div 2 ^ sum_list (drop j wz)) (X ! o1))"

definition fillv :: "block list \<Rightarrow> nat \<Rightarrow> nat" where
  "fillv X o1 = side_fills (price X) (offered X - strict X (price X)) X ! o1"

definition rslt :: "block list \<Rightarrow> nat \<Rightarrow> 'f" where "rslt X o1 = of_nat (fillv X o1)"

definition goodb :: "block list \<Rightarrow> bool" where
  "goodb X \<longleftrightarrow> (\<forall>b\<in>set X. wfb b) \<and> 2 * bd (length X) + 1 \<le> int P"

definition rl :: "'f \<Rightarrow> 'f poly \<Rightarrow> 'f poly \<Rightarrow> bool" where "rl s F K \<longleftrightarrow> F = up s K \<and> zr K"

lemma rl_add: "rl s F K \<Longrightarrow> rl s' F' K' \<Longrightarrow> rl (s + s') (F + F') (K + K')" by (simp add: rl_def up_add zr_add)
lemma rl_diff: "rl s F K \<Longrightarrow> rl s' F' K' \<Longrightarrow> rl (s - s') (F - F') (K - K')" by (simp add: rl_def up_diff zr_diff)
lemma rl_smult: "rl s F K \<Longrightarrow> rl (c * s) (smult c F) (smult c K)" by (simp add: rl_def up_smult zr_smult)
lemma rl_c: "rl c (cr c) (cz c)" by (simp add: rl_def up_cr[symmetric] zr_cz)
lemma rl_0: "rl 0 0 0" by (simp add: rl_def up_zero[symmetric])
lemma rl_sum: "(\<And>x. x \<in> set xs \<Longrightarrow> rl (s x) (F x) (K x)) \<Longrightarrow> rl (\<Sum>x\<leftarrow>xs. s x) (\<Sum>x\<leftarrow>xs. F x) (\<Sum>x\<leftarrow>xs. K x)"
  by (induction xs) (simp_all add: rl_add rl_0)
lemma rl_eq: "rl s F K \<Longrightarrow> s = s' \<Longrightarrow> rl s' F K" by simp

lemma rl_map2: "length Rs = length ss \<Longrightarrow> \<forall>R\<in>set Rs. zr R \<Longrightarrow> j < length ss \<Longrightarrow> rl (ss ! j) (map2 up ss Rs ! j) (Rs ! j)"
  by (simp add: rl_def)

lemma rl_maps:
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> rl (s x) (F x) (K x)"
  shows "map F xs = map2 up (map s xs) (map K xs)" "\<And>R. R \<in> set (map K xs) \<Longrightarrow> zr R"
    "map (\<lambda>F. poly F 0) (map F xs) = map s xs" "\<And>R. R \<in> set (map F xs) \<Longrightarrow> degree R \<le> f"
  using assms by (induction xs) (auto simp add: rl_def up_0 up_deg)

lemma lrun_Opn_rl:
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> rl (s x) (F x) (Kr x)" "\<And>x. x \<in> set xs \<Longrightarrow> s' x = s x"
    and "\<And>h. lrun adv K (k (map s xs)) i q c h = lrun adv K (k' (map s xs)) i q c h"
  shows "lrun adv K (Opn (map F xs) k) i q c h = lrun adv K (Opn (map (\<lambda>x. up (s' x) (Kr x)) xs) k') i q c h"
proof (rule lrun_Opn_cong)
  show "map F xs = map (\<lambda>x. up (s' x) (Kr x)) xs" using assms(1,2) by (simp add: rl_def)
  show "degree R \<le> f" if "R \<in> set (map F xs)" for R using rl_maps(4)[OF assms(1) that] .
  show "lrun adv K (k (map (\<lambda>F. poly F 0) (map F xs))) i q c h = lrun adv K (k' (map (\<lambda>F. poly F 0) (map F xs))) i q c h" for h
  proof -
    have e: "map (\<lambda>F. poly F 0) (map F xs) = map s xs" by (rule rl_maps(3)) (rule assms(1))
    show ?thesis unfolding e by (rule assms(3))
  qed
qed

section \<open>The steps of a digit\<close>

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
  then have "above (map Q (tests s sz lo)) \<le> 2 ^ s - 1" by (simp add: tests_def)
  moreover have "(0 :: nat) < 2 ^ s" by simp
  ultimately have "above (map Q (tests s sz lo)) + 1 \<le> 2 ^ s" by linarith
  then have "(above (map Q (tests s sz lo)) + 1) * sz \<le> 2 ^ s * sz" by (rule mult_le_mono1)
  then show ?thesis using assms by (simp add: kstep_def Let_def)
qed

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

lemma indi_1: "(indi b = 1) = b" and indi_0: "(indi b = 0) = (\<not> b)" by (simp_all add: indi_def)

lemma serr_signs: "serr (map (\<lambda>h. indi (Q h)) hs) = sign_error (map Q hs)"
proof -
  have "dropWhile (\<lambda>x. x = 1) (map (\<lambda>h. indi (Q h)) hs) = map (\<lambda>h. indi (Q h)) (dropWhile Q hs)"
    "dropWhile id (map Q hs) = map Q (dropWhile Q hs)" by (simp_all add: dropWhile_map o_def indi_1)
  then show ?thesis unfolding serr_def sign_error_def by (auto simp add: indi_0)
qed

lemma steps_sim:
  assumes K: "wfK K" and b: "1 \<le> b" "2 * b + 1 \<le> int P"
    and ex: "\<And>h. h < N \<Longrightarrow> rl (of_int (z h)) (ex h) (kex h) \<and> \<bar>z h\<bar> \<le> b"
    and Q: "\<And>h. Q h \<longleftrightarrow> 0 < z h"
  shows "lo + 2 ^ sum_list ss \<le> N \<Longrightarrow> \<forall>sg\<in>set (fst (dsearch Q ss lo)). \<not> sign_error sg \<Longrightarrow>
    (\<And>i q h. lrun adv K (k (snd (dsearch Q ss lo))) i q c h = lrun adv K (k' (snd (dsearch Q ss lo))) i q c h) \<Longrightarrow>
    lrun adv K (rsteps b ex ss lo k) i q c h = lrun adv K (ssteps b Q kex ss lo k') i q c h"
proof (induction ss arbitrary: lo i q h)
  case Nil
  then show ?case by simp
next
  case (Cons s ss)
  let ?sz = "2 ^ sum_list ss"
  let ?hs = "tests s ?sz lo"
  have rm: "lo + 2 ^ s * ?sz \<le> N" using Cons.prems(1) by (simp add: power_add)
  have hN: "h < N" if "h \<in> set ?hs" for h using tests_lt[OF that] rm by simp
  let ?lo = "snd (kstep Q s ?sz lo)"
  have lo: "?lo = lo + above (map Q ?hs) * ?sz" and sg: "\<not> sign_error (map Q ?hs)"
    using Cons.prems(2) by (simp_all add: kstep_def Let_def)
  have ih: "lrun adv K (rsteps b ex ss ?lo k) i q c h = lrun adv K (ssteps b Q kex ss ?lo k') i q c h" for i q h
    by (rule Cons.IH[OF step_room[OF rm]]) (use Cons.prems(2,3) in \<open>simp_all add: Let_def\<close>)
  have rlh: "rl (of_int (z h)) (ex h) (kex h)" if "h \<in> set ?hs" for h using ex[OF hN[OF that]] by blast
  have m: "map ex ?hs = map2 up (map of_int (map z ?hs)) (map kex ?hs)"
    using rl_maps(1)[OF rlh] by (simp add: o_def)
  show ?case unfolding rsteps.simps ssteps.simps m
  proof (rule gts_sim[OF K b])
    show "\<bar>y\<bar> \<le> b" if "y \<in> set (map z ?hs)" for y using that ex hN by auto
    show "zr R" if "R \<in> set (map kex ?hs)" for R using rl_maps(2)[OF rlh that] .
    fix Rs :: "'f poly list" and q h
    assume l: "length Rs = length (map z ?hs)" and zR: "\<And>R. R \<in> set Rs \<Longrightarrow> zr R"
    let ?si = "map (\<lambda>h. indi (Q h)) ?hs"
    have e: "map (\<lambda>z. indi (0 < z)) (map z ?hs) = ?si" by (simp add: Q)
    have gen: "map (\<lambda>F. poly F 0) (map2 up us Xs) = us \<and> (\<forall>F\<in>set (map2 up us Xs). degree F \<le> f)"
      if "length us = length Xs" "\<forall>x\<in>set Xs. zr x" for us Xs
      using that by (induction us Xs rule: list_induct2) (simp_all add: up_0 up_deg)
    have g: "map (\<lambda>F. poly F 0) (map2 up ?si Rs) = ?si \<and> (\<forall>F\<in>set (map2 up ?si Rs). degree F \<le> f)"
      by (rule gen) (use l zR in simp_all)
    have ab: "map (\<lambda>x. x = 1) ?si = map Q ?hs" by (simp add: o_def indi_1)
    show "lrun adv K (Opn (map2 up (map (\<lambda>z. indi (0 < z)) (map z ?hs)) Rs) (\<lambda>vs. if serr vs then Fail
          else rsteps b ex ss (lo + above (map (\<lambda>x. x = 1) vs) * ?sz) k)) (i + length (map z ?hs)) q c h
        = lrun adv K (Opn (map2 up ?si Rs) (\<lambda>_. ssteps b Q kex ss ?lo k')) (i + length (map z ?hs)) q c h"
      unfolding e
      by (rule lrun_Opn_cong[OF refl]) (use g in \<open>simp_all only: serr_signs sg if_False ab lo[symmetric] ih\<close>)
  qed simp
qed

section \<open>The search\<close>

lemma bd1: "1 \<le> bd B"
proof -
  have "bts \<noteq> 0 \<Longrightarrow> (2 :: nat) ^ 1 \<le> 2 ^ bts" by (rule power_increasing) simp_all
  then have "1 \<le> (if bts = 0 then 1 else 2 ^ bts - 1 :: nat)" by auto
  then have "1 * 1 \<le> max B 1 * (if bts = 0 then 1 else 2 ^ bts - 1 :: nat)" by (intro mult_le_mono) simp_all
  from of_nat_mono[OF this, where 'a = int] show ?thesis unfolding bd_def by (simp only: of_nat_1 mult_1)
qed

lemma total_bd:
  assumes "\<forall>b\<in>set X. wfb b"
  shows "int (units_total X) \<le> bd (length X)"
proof -
  let ?Q = "if bts = 0 then 1 else 2 ^ bts - 1 :: nat"
  have q: "fst (snd b) \<le> ?Q" if "wfb b" for b using that by (auto simp add: wfb_def split: if_splits)
  have "units_total X \<le> length X * ?Q" using assms
  proof (induction X)
    case Nil
    then show ?case by (simp add: units_total_def)
  next
    case (Cons b X)
    have "units_total (b # X) = fst (snd b) + units_total X" by (simp add: units_total_def)
    then show ?case using Cons q[of b] by simp
  qed
  also have "\<dots> \<le> max (length X) 1 * ?Q" by (rule mult_le_mono1) simp
  finally have u: "units_total X \<le> max (length X) 1 * ?Q" .
  from of_nat_mono[OF u, where 'a = int] show ?thesis unfolding bd_def .
qed

context
  fixes adv :: "'f adv" and K :: "item \<Rightarrow> 'f poly" and X :: "block list" and a :: "nat \<Rightarrow> nat \<Rightarrow> 'f" and pad :: "nat \<Rightarrow> 'f"
    and pl kpl :: "prow \<Rightarrow> 'f poly" and xv :: "nat \<Rightarrow> nat \<Rightarrow> 'f" and zv :: "nat \<Rightarrow> 'f"
  assumes K: "wfK K" and X: "goodb X"
    and pl: "\<And>r. prok (length X) r \<Longrightarrow> rl (sp X a pad r) (pl r) (kpl r)"
    and xv: "\<And>o1 j. o1 < length X \<Longrightarrow> j < length wz \<Longrightarrow> a o1 j = atv X o1 j - xv o1 j"
    and zv: "\<And>o1. o1 < length X \<Longrightarrow> pad o1 = zv o1 - rslt X o1"
begin

private abbreviation "B \<equiv> length X"
private abbreviation "p0 \<equiv> price X"

lemma bdB: "1 \<le> bd B" "2 * bd B + 1 \<le> int P" using bd1 X by (simp_all add: goodb_def)
lemma wfX: "o1 < B \<Longrightarrow> wfb (X ! o1)" using X by (simp add: goodb_def)
lemma unitX: "bts = 0 \<Longrightarrow> o1 < B \<Longrightarrow> fst (snd (X ! o1)) = 1" using wfX[of o1] unfolding wfb_def by presburger
lemma limX: "o1 < B \<Longrightarrow> fst (X ! o1) < 2 ^ kk" using wfX by (simp add: wfb_def)
lemma totX: "int (units_total X) \<le> bd B" by (rule total_bd) (use X in \<open>simp add: goodb_def\<close>)

lemma exb: "\<bar>excess X p\<bar> \<le> bd B"
  using strict_le_total[of X p] supply_le_total[of X] totX by (simp add: excess_def abs_le_iff)

lemma p0_lt: "p0 < 2 ^ kk" by (rule price_lt) (use X in \<open>auto simp add: goodb_def wfb_def\<close>)

lemma book_sum: "(\<Sum>b\<leftarrow>X. g b) = (\<Sum>o1\<leftarrow>[0..<B]. g (X ! o1))"
proof -
  have "map g X = map (\<lambda>i. g (X ! i)) [0..<length X]" by (rule nth_equalityI) simp_all
  then show ?thesis by simp
qed

lemma offered_sup: "offered X = (\<Sum>o1\<leftarrow>[0..<B]. sup1 (X ! o1))"
  unfolding offered_def book_sum by (simp add: sup1_def)

lemma of_int_sum: "(\<Sum>o1\<leftarrow>os. of_int (g o1)) = (of_int (\<Sum>o1\<leftarrow>os. g o1) :: 'f)" by (induction os) simp_all
lemma int_sum3: "(\<Sum>o1\<leftarrow>os. int (x o1) + int (y o1) - int (z o1)) = int (\<Sum>o1\<leftarrow>os. x o1 + y o1) - int (\<Sum>o1\<leftarrow>os. z o1)"
  by (induction os) simp_all

lemma sum_from: "(\<Sum>h\<leftarrow>[Suc h0..<m]. if y = h then s else 0) = (if h0 < y \<and> y < m then s else (0 :: 'f))"
  by (induction m) auto

lemma srch_sim:
  "ws = drop j wz \<Longrightarrow> j + length ws = length wz \<Longrightarrow> pre = p0 div 2 ^ sum_list ws \<Longrightarrow>
   (\<forall>o1<B. rl (of_nat (uat (sum_list ws) pre (X ! o1))) (aa o1) (kaa o1)) \<Longrightarrow>
   (\<forall>o1<B. rl (of_nat (ust (sum_list ws) pre (X ! o1))) (st o1) (kst o1)) \<Longrightarrow>
   (0 < j \<or> bts = 0 \<longrightarrow> (\<forall>o1<B. rl (of_nat (sup1 (X ! o1))) (su o1) (ksu o1))) \<Longrightarrow>
   (\<And>aa st su kaa kst ksu i q h. (\<forall>o1<B. rl (of_nat (uat 0 p0 (X ! o1))) (aa o1) (kaa o1)) \<Longrightarrow>
      (\<forall>o1<B. rl (of_nat (ust 0 p0 (X ! o1))) (st o1) (kst o1)) \<Longrightarrow>
      (\<forall>o1<B. rl (of_nat (sup1 (X ! o1))) (su o1) (ksu o1)) \<Longrightarrow>
      lrun adv K (k p0 aa st su) i q c h = lrun adv K (k' p0 kaa kst ksu) i q c h) \<Longrightarrow>
   lrun adv K (rsrch B pl ws j pre aa st su k) i q c h = lrun adv K (ssrch p0 xv B kpl ws j pre kaa kst ksu k') i q c h"
proof (induction ws arbitrary: j pre aa st su kaa kst ksu i q h)
  case Nil
  have "0 < j" using Nil.prems(1,2) wz by (cases j) auto
  then show ?case using Nil.prems(3,4,5,6,7) by simp
next
  case (Cons w ws)
  let ?R = "sum_list ws"
  have j: "j < length wz" using Cons.prems(2) by simp
  have dr: "drop j wz = wz ! j # drop (Suc j) wz" using j by (rule Cons_nth_drop_Suc[symmetric])
  have w: "w = wz ! j" and ws: "ws = drop (Suc j) wz" using Cons.prems(1) dr by simp_all
  have sw: "sum_list (stp w) = w" by (rule stp) (use w j in simp)
  have sws: "sum_list (w # ws) = ?R + w" by simp
  have sd: "sum_list (drop j wz) = ?R + w" using Cons.prems(1) by (simp only: sws[symmetric])
  have pre: "pre = p0 div 2 ^ (?R + w)" using Cons.prems(3) by (simp only: sws)
  let ?Qp = "\<lambda>h. level ?R w pre h < p0"
  let ?d = "snd (dsearch ?Qp (stp w) 0)"
  have dv: "?d = p0 div 2 ^ ?R mod 2 ^ w" and nx: "pre * 2 ^ w + ?d = p0 div 2 ^ ?R"
    and sg: "\<forall>sg \<in> set (fst (dsearch ?Qp (stp w) 0)). \<not> sign_error sg"
    using digit_found[where P = "\<lambda>p. p < p0" and s = p0, OF refl sw pre] by simp_all
  have dlt: "?d < 2 ^ w" by (simp add: dv)
  have le: "?R + w \<le> kk"
  proof -
    have "kk = sum_list (take j wz) + sum_list (drop j wz)" by (simp only: sum_list_append[symmetric] append_take_drop_id)
    then show ?thesis by (simp only: sd)
  qed
  have aa0: "\<And>o1. o1 < B \<Longrightarrow> rl (of_nat (uat (?R + w) pre (X ! o1))) (aa o1) (kaa o1)" using Cons.prems(4) by (simp only: sws)
  have st0: "\<And>o1. o1 < B \<Longrightarrow> rl (of_nat (ust (?R + w) pre (X ! o1))) (st o1) (kst o1)" using Cons.prems(5) by (simp only: sws)
  have p00: "pre = 0 \<and> ?R + w = kk" if "j = 0"
  proof -
    have "?R + w = kk" using sd that by simp
    then show ?thesis unfolding pre using p0_lt by simp
  qed
  have q1: "of_nat (uat (?R + w) pre (X ! o1)) = (1 :: 'f)" if ns: "\<not> scaled j" and o1: "o1 < B" for o1
  proof -
    have j0: "j = 0" "bts = 0" using ns by (simp_all add: scaled_def)
    have "fst (snd (X ! o1)) = 1" by (rule unitX[OF j0(2) o1])
    then show ?thesis using p00[OF j0(1)] coded_first[OF limX[OF o1]] by simp
  qed
  define x where "x = (\<lambda>o1. if scaled j \<and> o1 < B then xv o1 j else 0)"
  have xa: "x o1 + a o1 j = of_nat (uat (?R + w) pre (X ! o1))" if "scaled j" "o1 < B" for o1
    using that xv[OF that(2) j] by (simp add: x_def atv_def sd pre)
  let ?g = "\<lambda>o1 h. if dig ?R w (X ! o1) = h then of_nat (uat (?R + w) pre (X ! o1)) else (0 :: 'f)"
  have g: "rl (?g o1 h) (gg pl j x o1 h) (gg kpl j x o1 h)" if o1: "o1 < B" and h: "h < 2 ^ w" for o1 h
  proof -
    let ?i = "indi (dig ?R w (X ! o1) = h)"
    have e: "rl ?i (pl (PE o1 j h)) (kpl (PE o1 j h))" "rl (a o1 j * ?i) (pl (PT o1 j h)) (kpl (PT o1 j h))"
      using pl[of "PE o1 j h"] pl[of "PT o1 j h"] o1 j h by (simp_all add: w ws)
    show ?thesis
    proof (cases "scaled j")
      case True
      have "rl (x o1 * ?i + a o1 j * ?i) (gg pl j x o1 h) (gg kpl j x o1 h)"
        unfolding gg_def if_P[OF True] by (intro rl_add rl_smult e)
      moreover have "x o1 * ?i + a o1 j * ?i = ?g o1 h" using xa[OF True o1] by (simp add: indi_def)
      ultimately show ?thesis by (rule rl_eq)
    next
      case False
      have "?i = ?g o1 h" using q1[OF False o1] by (simp add: indi_def)
      then show ?thesis unfolding gg_def if_not_P[OF False] using e(1) by (rule rl_eq[rotated])
    qed
  qed
  have dgl: "dig ?R w b < 2 ^ w" for b by (simp add: dig_def)
  have gs: "rl (of_nat (if h < dig ?R w (X ! o1) then uat (?R + w) pre (X ! o1) else 0))
      (\<Sum>h'\<leftarrow>[Suc h..<2 ^ w]. gg pl j x o1 h') (\<Sum>h'\<leftarrow>[Suc h..<2 ^ w]. gg kpl j x o1 h')" if o1: "o1 < B" for o1 h
  proof (rule rl_eq)
    show "rl (\<Sum>h'\<leftarrow>[Suc h..<2 ^ w]. ?g o1 h') (\<Sum>h'\<leftarrow>[Suc h..<2 ^ w]. gg pl j x o1 h') (\<Sum>h'\<leftarrow>[Suc h..<2 ^ w]. gg kpl j x o1 h')"
      by (rule rl_sum) (rule g[OF o1], simp)
    show "(\<Sum>h'\<leftarrow>[Suc h..<2 ^ w]. ?g o1 h') = of_nat (if h < dig ?R w (X ! o1) then uat (?R + w) pre (X ! o1) else 0)"
      unfolding sum_from using dgl[of "X ! o1"] by simp
  qed
  let ?su = "su' pl j x su" and ?ksu = "su' kpl j x ksu"
  have suI: "rl (of_nat (sup1 (X ! o1))) (?su o1) (?ksu o1)" if o1: "o1 < B" for o1
  proof (cases "j = 0 \<and> bts \<noteq> 0")
    case True
    then have sc: "scaled j" unfolding scaled_def by blast
    have q: "uat (?R + w) pre (X ! o1) = fst (snd (X ! o1))" using p00 True coded_first[OF limX[OF o1]] by simp
    let ?i = "indi (snd (snd (X ! o1)))"
    have e: "rl ?i (pl (PS o1)) (kpl (PS o1))" "rl (a o1 0 * ?i) (pl (PL o1)) (kpl (PL o1))"
      using pl[of "PS o1"] pl[of "PL o1"] o1 by simp_all
    have "rl (x o1 * ?i + a o1 0 * ?i) (?su o1) (?ksu o1)"
      unfolding su'_def if_P[OF True] by (intro rl_add rl_smult e)
    moreover have "x o1 * ?i + a o1 0 * ?i = of_nat (sup1 (X ! o1))"
      using xa[OF sc o1] True unfolding q by (simp add: indi_def sup1_def)
    ultimately show ?thesis by (rule rl_eq)
  next
    case False
    then have "0 < j \<or> bts = 0" by (cases j) simp_all
    then show ?thesis unfolding su'_def if_not_P[OF False] using Cons.prems(6) o1 by blast
  qed
  have ro: "rl (of_int (excess X (level ?R w pre h))) (rowf B pl w j x st ?su h) (rowf B kpl w j x kst ?ksu h)" if h: "h < 2 ^ w" for h
  proof (rule rl_eq)
    let ?u = "\<lambda>o1. if h < dig ?R w (X ! o1) then uat (?R + w) pre (X ! o1) else 0"
    show "rl (\<Sum>o1\<leftarrow>[0..<B]. of_nat (ust (?R + w) pre (X ! o1)) + of_nat (?u o1) - of_nat (sup1 (X ! o1)))
       (rowf B pl w j x st ?su h) (rowf B kpl w j x kst ?ksu h)"
      unfolding rowf_def by (rule rl_sum) (intro rl_diff rl_add st0 gs suI; simp)
    have "(\<Sum>o1\<leftarrow>[0..<B]. of_nat (ust (?R + w) pre (X ! o1)) + of_nat (?u o1) - of_nat (sup1 (X ! o1)))
        = (\<Sum>o1\<leftarrow>[0..<B]. of_int (int (ust (?R + w) pre (X ! o1)) + int (?u o1) - int (sup1 (X ! o1))) :: 'f)"
      by (simp only: of_int_add of_int_diff of_int_of_nat_eq)
    also have "\<dots> = of_int (excess X (level ?R w pre h))"
      by (simp only: of_int_sum int_sum3 excess_def coded_row[OF h] offered_sup book_sum)
    finally show "(\<Sum>o1\<leftarrow>[0..<B]. of_nat (ust (?R + w) pre (X ! o1)) + of_nat (?u o1) - of_nat (sup1 (X ! o1)))
        = (of_int (excess X (level ?R w pre h)) :: 'f)" .
  qed
  have cont: "lrun adv K (rsteps (bd B) (rowf B pl w j x st ?su) (stp w) 0 (\<lambda>d.
       rsrch B pl ws (Suc j) (pre * 2 ^ w + d) (\<lambda>o1. gg pl j x o1 d) (st' pl w j x st d) ?su k)) i q c h
     = lrun adv K (ssteps (bd B) ?Qp (rowf B kpl w j x kst ?ksu) (stp w) 0 (\<lambda>d.
       ssrch p0 xv B kpl ws (Suc j) (pre * 2 ^ w + d) (\<lambda>o1. gg kpl j x o1 d) (st' kpl w j x kst d) ?ksu k')) i q c h" for i q h
  proof (rule steps_sim[where N = "2 ^ w" and z = "\<lambda>h. excess X (level ?R w pre h)", OF K bdB])
    show "rl (of_int (excess X (level ?R w pre h))) (rowf B pl w j x st ?su h) (rowf B kpl w j x kst ?ksu h)
        \<and> \<bar>excess X (level ?R w pre h)\<bar> \<le> bd B" if "h < 2 ^ w" for h using ro[OF that] exb by blast
    show "level ?R w pre h < p0 \<longleftrightarrow> 0 < excess X (level ?R w pre h)" for h by (simp only: sign_threshold)
    show "0 + 2 ^ sum_list (stp w) \<le> (2 :: nat) ^ w" by (simp add: sw)
    show "\<forall>sg\<in>set (fst (dsearch ?Qp (stp w) 0)). \<not> sign_error sg" by (rule sg)
    fix i q h
    show "lrun adv K (rsrch B pl ws (Suc j) (pre * 2 ^ w + ?d) (\<lambda>o1. gg pl j x o1 ?d) (st' pl w j x st ?d) ?su k) i q c h
        = lrun adv K (ssrch p0 xv B kpl ws (Suc j) (pre * 2 ^ w + ?d) (\<lambda>o1. gg kpl j x o1 ?d) (st' kpl w j x kst ?d) ?ksu k') i q c h"
    proof (rule Cons.IH[OF ws _ nx])
      show "Suc j + length ws = length wz" using Cons.prems(2) by simp
      show "\<forall>o1<B. rl (of_nat (uat ?R (pre * 2 ^ w + ?d) (X ! o1))) (gg pl j x o1 ?d) (gg kpl j x o1 ?d)"
      proof (intro allI impI)
        fix o1 assume o1: "o1 < B"
        show "rl (of_nat (uat ?R (pre * 2 ^ w + ?d) (X ! o1))) (gg pl j x o1 ?d) (gg kpl j x o1 ?d)"
          by (rule rl_eq[OF g[OF o1 dlt]]) (simp add: coded_at_next[OF dlt])
      qed
      show "\<forall>o1<B. rl (of_nat (ust ?R (pre * 2 ^ w + ?d) (X ! o1))) (st' pl w j x st ?d o1) (st' kpl w j x kst ?d o1)"
      proof (intro allI impI)
        fix o1 assume o1: "o1 < B"
        show "rl (of_nat (ust ?R (pre * 2 ^ w + ?d) (X ! o1))) (st' pl w j x st ?d o1) (st' kpl w j x kst ?d o1)"
          unfolding st'_def coded_strict_next[OF dlt] of_nat_add by (rule rl_add[OF st0[OF o1] gs[OF o1]])
      qed
      show "0 < Suc j \<or> bts = 0 \<longrightarrow> (\<forall>o1<B. rl (of_nat (sup1 (X ! o1))) (?su o1) (?ksu o1))" using suI by blast
    qed (rule Cons.prems(7))
  qed
  show ?case
  proof (cases "scaled j")
    case False
    then have "x = (\<lambda>_. 0)" by (simp add: x_def)
    then show ?thesis using cont False by (simp add: rreach_def sreach_def)
  next
    case True
    have m: "(\<lambda>o1. if o1 < B then map (\<lambda>o1. xv o1 j) [0..<B] ! o1 else 0) = x" using True by (auto simp add: x_def fun_eq_iff)
    show ?thesis unfolding rsrch.simps ssrch.simps rreach_def sreach_def if_P[OF True]
    proof (rule lrun_Opn_rl[where s = "\<lambda>o1. xv o1 j"])
      show "rl (xv o1 j) (aa o1 - pl (PA o1 j)) (kaa o1 - kpl (PA o1 j))" if "o1 \<in> set [0..<B]" for o1
      proof -
        have o1: "o1 < B" using that by simp
        have "rl (a o1 j) (pl (PA o1 j)) (kpl (PA o1 j))" using pl[of "PA o1 j"] o1 j by simp
        from rl_diff[OF aa0[OF o1] this] show ?thesis
          by (rule rl_eq) (use xa[OF True o1] True o1 in \<open>simp add: x_def algebra_simps\<close>)
      qed
    qed (simp_all only: m cont)
  qed
qed

section \<open>The fills\<close>

lemma prods_rl:
  fixes es :: "('f \<times> 'f poly) list"
  assumes r: "\<And>x. x \<in> set xs \<Longrightarrow> rl (s x) (F x) (G x) \<and> rl (t x) (F' x) (G' x)" and es: "\<And>e. e \<in> set es \<Longrightarrow> zr (snd e)"
    and k: "\<And>Rs q h. length Rs = length xs \<Longrightarrow> \<forall>R\<in>set Rs. zr R \<Longrightarrow>
       lrun adv K (k (map2 up (map (\<lambda>x. s x * t x) xs) Rs) (map fst es)) i q c h = lrun adv K (k' Rs (map fst es)) i q c h"
  shows "lrun adv K (prods (map (\<lambda>x. (F x, F' x)) xs) (map (\<lambda>e. up (fst e) (snd e)) es) k) i q c h
       = lrun adv K (sprods (map (\<lambda>x. (G x, G' x)) xs) (map (\<lambda>e. up (fst e) (snd e)) es) k') i q c h"
proof -
  let ?zs = "map (\<lambda>x. ((s x, G x), (t x, G' x))) xs"
  have a: "map (\<lambda>x. (F x, F' x)) xs = map (\<lambda>z. (up (fst (fst z)) (snd (fst z)), up (fst (snd z)) (snd (snd z)))) ?zs"
    using r by (simp add: rl_def)
  have b: "map (\<lambda>x. (G x, G' x)) xs = map (\<lambda>z. (snd (fst z), snd (snd z))) ?zs" by simp
  have m: "map (\<lambda>z. fst (fst z) * fst (snd z)) ?zs = map (\<lambda>x. s x * t x) xs" by simp
  show ?thesis unfolding a b
  proof (rule prods_sim[OF K _ es])
    show "zr (snd (fst z)) \<and> zr (snd (snd z))" if "z \<in> set ?zs" for z using that r by (auto simp add: rl_def)
    show "lrun adv K (k (map2 up (map (\<lambda>z. fst (fst z) * fst (snd z)) ?zs) Rs) (map fst es)) i (q + length ?zs) c h
        = lrun adv K (k' Rs (map fst es)) i (q + length ?zs) c h" if "length Rs = length ?zs" "\<And>R. R \<in> set Rs \<Longrightarrow> zr R" for Rs h
      unfolding m by (rule k) (use that in simp_all)
  qed
qed

lemma fin_sim:
  assumes "\<And>o1. o1 < B \<Longrightarrow> rl (rslt X o1) (v o1) (kv o1)"
  shows "lrun adv K (rfin B pl p v) i q c h = lrun adv K (sfin zv B kpl p kv) i q c h"
  unfolding rfin_def sfin_def
proof (rule lrun_Opn_rl[where s = zv])
  fix o1 assume "o1 \<in> set [0..<B]"
  then have o1: "o1 < B" by simp
  have "rl (pad o1) (pl (PP o1)) (kpl (PP o1))" using pl[of "PP o1"] o1 by simp
  from rl_add[OF assms[OF o1] this] show "rl (zv o1) (v o1 + pl (PP o1)) (kv o1 + kpl (PP o1))"
    by (rule rl_eq) (simp add: zv[OF o1])
qed simp_all

lemma gts_rl:
  assumes r: "\<And>x. x \<in> set xs \<Longrightarrow> rl (of_int (z x)) (F x) (G x) \<and> \<bar>z x\<bar> \<le> bd B"
    and k: "\<And>Rs i q h. length Rs = length xs \<Longrightarrow> \<forall>R\<in>set Rs. zr R \<Longrightarrow>
       lrun adv K (k (map2 up (map (\<lambda>x. indi (0 < z x)) xs) Rs)) i q c h = lrun adv K (k' Rs) i q c h"
  shows "lrun adv K (gts (bd B) (map F xs) k) i q c h = lrun adv K (sgts (bd B) (map G xs) k') i q c h"
proof -
  have m: "map F xs = map2 up (map of_int (map z xs)) (map G xs)"
    unfolding map_map o_def by (rule rl_maps(1)) (use r in blast)
  show ?thesis unfolding m
  proof (rule gts_sim[OF K bdB])
    show "\<bar>y\<bar> \<le> bd B" if "y \<in> set (map z xs)" for y using that r by auto
    show "zr Y" if "Y \<in> set (map G xs)" for Y using that r by (auto simp add: rl_def)
    fix Rs :: "'f poly list" and q h
    assume l: "length Rs = length (map z xs)" and zR: "\<And>R. R \<in> set Rs \<Longrightarrow> zr R"
    have e: "map (\<lambda>z. indi (0 < z)) (map z xs) = map (\<lambda>x. indi (0 < z x)) xs" by simp
    show "lrun adv K (k (map2 up (map (\<lambda>z. indi (0 < z)) (map z xs)) Rs)) (i + length (map z xs)) q c h
        = lrun adv K (k' Rs) (i + length (map z xs)) q c h"
      unfolding e by (rule k) (use l zR in simp_all)
  qed simp
qed

lemma rl_nth: "length Rs = length xs \<Longrightarrow> \<forall>R\<in>set Rs. zr R \<Longrightarrow> i < length xs \<Longrightarrow> rl (g (xs ! i)) (map2 up (map g xs) Rs ! i) (Rs ! i)"
  by (simp add: rl_def)

lemma lkp_rl:
  "length Rs = length ks \<Longrightarrow> \<forall>R\<in>set Rs. zr R \<Longrightarrow> y \<in> set ks \<Longrightarrow> rl (g y) (lkp ks (map2 up (map g ks) Rs) y) (lkp ks Rs y)"
  unfolding lkp_def
proof (induction ks arbitrary: Rs)
  case (Cons k ks)
  then obtain R Rt where R: "Rs = R # Rt" by (cases Rs) auto
  show ?case
  proof (cases "y = k")
    case True
    then show ?thesis using Cons.prems R by (simp add: rl_def)
  next
    case False
    then have "rl (g y) (the (map_of (zip ks (map2 up (map g ks) Rt)) y)) (the (map_of (zip ks Rt) y))"
      using Cons.prems R by (intro Cons.IH) simp_all
    then show ?thesis using False R by simp
  qed
qed simp

subsection \<open>The clamp\<close>

private abbreviation "xr \<equiv> resid p0 X"

lemma clr0: "strict X p0 \<le> offered X" by (rule price_clears)
lemma eq0: "equilibrium X p0" using price_equilibrium[of X] by blast

interpretation fa: falling xr "2 * B" "csz (2 * B)"
  by unfold_locales (simp_all add: resid_dec csz_pos)

lemma fa_c: "fa.c = cct (2 * B)" by (simp add: fa.c_def cct_def)
lemma xr_bd: "k \<le> 2 * B \<Longrightarrow> \<bar>xr k\<bar> \<le> bd B" using resid_bound[OF clr0, of k] totX by linarith
lemma faR_bd: "q < csz (2 * B) \<Longrightarrow> \<bar>fa.R q\<bar> \<le> bd B"
  using fa.R_place[of q] xr_bd bdB(1) by (auto dest: less_imp_le)

lemma indi_u: "j < cct (2 * B) \<Longrightarrow> indi (0 < xr (j * csz (2 * B))) = of_int (fa.u j)" by (simp add: fa.u_def fa_c indi_def)
lemma indi_v: "indi (0 < fa.R q) = of_int (fa.v q)" by (simp add: fa.v_def indi_def)
lemma u_out: "\<not> j < cct (2 * B) \<Longrightarrow> fa.u j = 0" by (simp add: fa.u_def fa_c)
lemma blk_in: "k < 2 * B \<Longrightarrow> k div csz (2 * B) < cct (2 * B)"
  unfolding cct_iff by (rule le_less_trans[OF div_times_less_eq_dividend])

lemma fill_value:
  assumes o1: "o1 < B"
  shows "of_nat (ust 0 p0 (X ! o1)) + ((of_int (max (xr o1) 0) - of_int (max (xr (Suc o1)) 0))
     + (of_int (max (xr (2 * B - 1 - o1)) 0) - of_int (max (xr (2 * B - o1)) 0))) = (rslt X o1 :: 'f)"
proof -
  have "of_int (int (fillv X o1)) = (of_int (int (ust 0 p0 (X ! o1)) + ((max (xr o1) 0 - max (xr (Suc o1)) 0)
      + (max (xr (2 * B - 1 - o1)) 0 - max (xr (2 * B - o1)) 0))) :: 'f)"
    unfolding fillv_def side_fill_telescoped[OF clr0 o1] by (simp add: ust_def)
  then show ?thesis unfolding rslt_def by (simp only: of_int_of_nat_eq of_int_add of_int_diff)
qed

lemma clamp_sim:
  assumes aa: "\<forall>o1<B. rl (of_nat (uat 0 p0 (X ! o1))) (aa o1) (kaa o1)"
    and st: "\<forall>o1<B. rl (of_nat (ust 0 p0 (X ! o1))) (st o1) (kst o1)"
    and su: "\<forall>o1<B. rl (of_nat (sup1 (X ! o1))) (su o1) (ksu o1)"
    and sel: "\<forall>o1<B. rl (indi (snd (snd (X ! o1)))) (sel o1) (ksel o1)"
    and k: "\<And>x kx i q h. (\<And>o1. o1 < B \<Longrightarrow> rl (rslt X o1) (x o1) (kx o1)) \<Longrightarrow> lrun adv K (k x) i q c h = lrun adv K (k' kx) i q c h"
  shows "lrun adv K (rclamp B sel aa st su k) i q c h = lrun adv K (sclamp B ksel kaa kst ksu k') i q c h"
proof -
  let ?m = "2 * B" and ?s = "csz (2 * B)" and ?c = "cct (2 * B)"
  let ?sl = "\<lambda>o1. of_nat (uat 0 p0 (X ! o1)) * indi (snd (snd (X ! o1))) :: 'f"
  have slv: "?sl o1 = of_nat (msell p0 (X ! o1))" for o1 by (auto simp add: uat_def msell_def indi_def)
  have byv: "of_nat (uat 0 p0 (X ! o1)) - ?sl o1 = of_nat (mbuy p0 (X ! o1))" for o1 by (auto simp add: uat_def mbuy_def indi_def)
  show ?thesis unfolding rclamp_def sclamp_def
  proof (rule prods_rl[where es = "[]", unfolded list.map])
    show "rl (of_nat (uat 0 p0 (X ! o1))) (aa o1) (kaa o1) \<and> rl (indi (snd (snd (X ! o1)))) (sel o1) (ksel o1)"
      if "o1 \<in> set [0..<B]" for o1 using that aa sel by simp
    fix Ss :: "'f poly list" and i q h
    assume S: "length Ss = length [0..<B]" "\<forall>R\<in>set Ss. zr R"
    let ?S = "map2 up (map ?sl [0..<B]) Ss"
    have sl: "rl (of_nat (msell p0 (X ! o1))) (?S ! o1) (Ss ! o1)" if "o1 < B" for o1
      using rl_nth[OF S, of o1 ?sl] that by (simp add: slv)
    have w: "rl (of_nat (wdr p0 X i)) (wrow B aa ?S i) (wrow B kaa Ss i)" if i: "i < ?m" for i
    proof (cases "i < B")
      case True
      have "rl (of_nat (uat 0 p0 (X ! i)) - of_nat (msell p0 (X ! i))) (aa i - ?S ! i) (kaa i - Ss ! i)"
        by (rule rl_diff) (use aa sl True in auto)
      then show ?thesis using True byv[of i] by (simp add: wrow_def wdr_def slv)
    next
      case False
      then have "?m - 1 - i < B" using i by linarith
      from sl[OF this] show ?thesis using False by (simp add: wrow_def wdr_def)
    qed
    let ?x = "rrow B aa st su ?S" and ?kx = "rrow B kaa kst ksu Ss"
    have x: "rl (of_int (xr k)) (?x k) (?kx k)" if k: "k \<le> ?m" for k
    proof (rule rl_eq)
      show "rl ((\<Sum>o2\<leftarrow>[0..<B]. of_nat (sup1 (X ! o2)) - of_nat (ust 0 p0 (X ! o2))) - (\<Sum>i\<leftarrow>[0..<k]. of_nat (wdr p0 X i))) (?x k) (?kx k)"
        unfolding rrow_def by (intro rl_diff rl_sum w) (use st su k in auto)
      have "(\<Sum>o2\<leftarrow>[0..<B]. of_nat (sup1 (X ! o2)) - of_nat (ust 0 p0 (X ! o2))) = (\<Sum>o2\<leftarrow>[0..<B]. of_int (int (sup1 (X ! o2)) + int 0 - int (ust 0 p0 (X ! o2))) :: 'f)"
        by simp
      also have "\<dots> = of_int (int (offered X) - int (strict X p0))"
        unfolding of_int_sum int_sum3 offered_sup coded_last(2)[symmetric] book_sum by simp
      finally have a: "(\<Sum>o2\<leftarrow>[0..<B]. of_nat (sup1 (X ! o2)) - of_nat (ust 0 p0 (X ! o2))) = (of_int (int (offered X) - int (strict X p0)) :: 'f)" .
      have b: "(\<Sum>i\<leftarrow>[0..<k]. of_nat (wdr p0 X i)) = (of_int (\<Sum>i\<leftarrow>[0..<k]. int (wdr p0 X i)) :: 'f)"
        unfolding of_int_sum[symmetric] by simp
      show "(\<Sum>o2\<leftarrow>[0..<B]. of_nat (sup1 (X ! o2)) - of_nat (ust 0 p0 (X ! o2))) - (\<Sum>i\<leftarrow>[0..<k]. of_nat (wdr p0 X i)) = (of_int (xr k) :: 'f)"
        unfolding a b resid_def by simp
    qed
    have hd: "j * ?s \<le> ?m" if "j < ?c" for j using that unfolding cct_iff by simp
    show "lrun adv K (gts (bd B) (map (\<lambda>j. ?x (j * ?s)) [0..<?c]) (\<lambda>us.
          prods (map (\<lambda>i. (erow ?m us (i div ?s), ?x i)) [0..<?m]) [] (\<lambda>pk _.
          gts (bd B) (map (brow ?m pk) [1..<?s]) (\<lambda>vs.
          prods (map (cfac ?m ?x us pk vs) (clst ?m)) [] (\<lambda>ts _. k (frow B st pk ts)))))) i q c h
        = lrun adv K (sgts (bd B) (map (\<lambda>j. ?kx (j * ?s)) [0..<?c]) (\<lambda>us.
          sprods (map (\<lambda>i. (erow ?m us (i div ?s), ?kx i)) [0..<?m]) [] (\<lambda>pk _.
          sgts (bd B) (map (brow ?m pk) [1..<?s]) (\<lambda>vs.
          sprods (map (cfac ?m ?kx us pk vs) (clst ?m)) [] (\<lambda>ts _. k' (frow B kst pk ts)))))) i q c h"
    proof (rule gts_rl[where z = "\<lambda>j. xr (j * ?s)"])
      show "rl (of_int (xr (j * ?s))) (?x (j * ?s)) (?kx (j * ?s)) \<and> \<bar>xr (j * ?s)\<bar> \<le> bd B" if "j \<in> set [0..<?c]" for j
        using x[OF hd] xr_bd[OF hd] that by simp
      fix Us :: "'f poly list" and i q h
      assume U: "length Us = length [0..<?c]" "\<forall>R\<in>set Us. zr R"
      let ?U = "map2 up (map (\<lambda>j. indi (0 < xr (j * ?s))) [0..<?c]) Us"
      have u: "rl (of_int (fa.u j)) (?U ! j) (Us ! j)" if "j < ?c" for j
        using rl_nth[OF U, of j "\<lambda>j. indi (0 < xr (j * ?s))"] that by (simp add: indi_u)
      have e: "rl (of_int (fa.e j)) (erow ?m ?U j) (erow ?m Us j)" if j: "j < ?c" for j
      proof (cases "Suc j < ?c")
        case True
        then show ?thesis unfolding erow_def fa.e_def if_P[OF True] of_int_diff by (intro rl_diff u j)
      next
        case False
        then show ?thesis unfolding erow_def fa.e_def if_not_P[OF False] using u[OF j] u_out[OF False] by simp
      qed
      show "lrun adv K (prods (map (\<lambda>i. (erow ?m ?U (i div ?s), ?x i)) [0..<?m]) [] (\<lambda>pk _.
            gts (bd B) (map (brow ?m pk) [1..<?s]) (\<lambda>vs.
            prods (map (cfac ?m ?x ?U pk vs) (clst ?m)) [] (\<lambda>ts _. k (frow B st pk ts))))) i q c h
          = lrun adv K (sprods (map (\<lambda>i. (erow ?m Us (i div ?s), ?kx i)) [0..<?m]) [] (\<lambda>pk _.
            sgts (bd B) (map (brow ?m pk) [1..<?s]) (\<lambda>vs.
            sprods (map (cfac ?m ?kx Us pk vs) (clst ?m)) [] (\<lambda>ts _. k' (frow B kst pk ts))))) i q c h"
      proof (rule prods_rl[where es = "[]", unfolded list.map])
        show "rl (of_int (fa.e (i div ?s))) (erow ?m ?U (i div ?s)) (erow ?m Us (i div ?s)) \<and> rl (of_int (xr i)) (?x i) (?kx i)"
          if "i \<in> set [0..<?m]" for i using that by (intro conjI e x blk_in) simp_all
        fix Ps :: "'f poly list" and i q h
        assume P: "length Ps = length [0..<?m]" "\<forall>R\<in>set Ps. zr R"
        let ?P = "map2 up (map (\<lambda>i. of_int (fa.e (i div ?s)) * of_int (xr i)) [0..<?m]) Ps"
        have p: "rl (of_int (fa.P i)) (?P ! i) (Ps ! i)" if "i < ?m" for i
          using rl_nth[OF P, of i "\<lambda>i. of_int (fa.e (i div ?s)) * of_int (xr i)"] that by (simp add: fa.P_def)
        have b: "rl (of_int (fa.R q)) (brow ?m ?P q) (brow ?m Ps q)" for q
        proof (rule rl_eq)
          show "rl (\<Sum>j\<leftarrow>[0..<?c]. if j * ?s + q < ?m then of_int (fa.P (j * ?s + q)) else 0) (brow ?m ?P q) (brow ?m Ps q)"
            unfolding brow_def by (rule rl_sum) (auto intro: p rl_0)
          have "(\<Sum>j\<leftarrow>[0..<?c]. if j * ?s + q < ?m then of_int (fa.P (j * ?s + q)) else 0)
              = (\<Sum>j\<leftarrow>[0..<?c]. of_int (if j * ?s + q < ?m then fa.P (j * ?s + q) else 0) :: 'f)"
            by (rule arg_cong[where f = sum_list], rule map_cong[OF refl]) simp
          then show "(\<Sum>j\<leftarrow>[0..<?c]. if j * ?s + q < ?m then of_int (fa.P (j * ?s + q)) else 0) = (of_int (fa.R q) :: 'f)"
            unfolding of_int_sum by (simp add: fa.R_def fa_c sum_list_upt)
        qed
        show "lrun adv K (gts (bd B) (map (brow ?m ?P) [1..<?s]) (\<lambda>vs.
              prods (map (cfac ?m ?x ?U ?P vs) (clst ?m)) [] (\<lambda>ts _. k (frow B st ?P ts)))) i q c h
            = lrun adv K (sgts (bd B) (map (brow ?m Ps) [1..<?s]) (\<lambda>vs.
              sprods (map (cfac ?m ?kx Us Ps vs) (clst ?m)) [] (\<lambda>ts _. k' (frow B kst Ps ts)))) i q c h"
        proof (rule gts_rl[where z = fa.R])
          show "rl (of_int (fa.R q)) (brow ?m ?P q) (brow ?m Ps q) \<and> \<bar>fa.R q\<bar> \<le> bd B" if "q \<in> set [1..<?s]" for q
            using b faR_bd that by simp
          fix Vs :: "'f poly list" and i q h
          assume V: "length Vs = length [1..<?s]" "\<forall>R\<in>set Vs. zr R"
          let ?V = "map2 up (map (\<lambda>q. indi (0 < fa.R q)) [1..<?s]) Vs"
          have v: "rl (of_int (fa.v q)) (?V ! (q - 1)) (Vs ! (q - 1))" if "0 < q" "q < ?s" for q
          proof -
            have "q - 1 < length [1..<?s]" "[1..<?s] ! (q - 1) = q" using that by simp_all
            then show ?thesis using rl_nth[OF V, of "q - 1" "\<lambda>q. indi (0 < fa.R q)"] by (simp only: indi_v)
          qed
          let ?f = "\<lambda>kb. if snd kb then of_int (fa.v (fst kb mod ?s)) else of_int (fa.u (Suc (fst kb div ?s))) :: 'f"
          let ?g = "\<lambda>kb. if snd kb then of_int (fa.P (fst kb)) else of_int (xr (fst kb)) :: 'f"
          show "lrun adv K (prods (map (cfac ?m ?x ?U ?P ?V) (clst ?m)) [] (\<lambda>ts _. k (frow B st ?P ts))) i q c h
              = lrun adv K (sprods (map (cfac ?m ?kx Us Ps Vs) (clst ?m)) [] (\<lambda>ts _. k' (frow B kst Ps ts))) i q c h"
          proof -
            let ?F1 = "\<lambda>kb. fst (cfac ?m ?x ?U ?P ?V kb)" and ?F2 = "\<lambda>kb. snd (cfac ?m ?x ?U ?P ?V kb)"
            let ?G1 = "\<lambda>kb. fst (cfac ?m ?kx Us Ps Vs kb)" and ?G2 = "\<lambda>kb. snd (cfac ?m ?kx Us Ps Vs kb)"
            have "lrun adv K (prods (map (\<lambda>kb. (?F1 kb, ?F2 kb)) (clst ?m)) [] (\<lambda>ts _. k (frow B st ?P ts))) i q c h
                = lrun adv K (sprods (map (\<lambda>kb. (?G1 kb, ?G2 kb)) (clst ?m)) [] (\<lambda>ts _. k' (frow B kst Ps ts))) i q c h"
            proof (rule prods_rl[where es = "[]" and s = ?f and t = ?g, unfolded list.map])
              fix kb assume kb: "kb \<in> set (clst ?m)"
              obtain l b where lb: "kb = (l, b)" by (cases kb)
              have l: "l < ?m" "if b then 0 < l mod ?s else Suc (l div ?s) < ?c" using kb unfolding lb clst_in by simp_all
              have ls: "l mod ?s < ?s" using csz_pos by simp
              show "rl (?f kb) (?F1 kb) (?G1 kb) \<and> rl (?g kb) (?F2 kb) (?G2 kb)"
              proof (cases b)
                case True
                then show ?thesis unfolding lb using l v[OF _ ls] p[OF l(1)] by (simp add: cfac_def)
              next
                case False
                then show ?thesis unfolding lb using l u[of "Suc (l div ?s)"] x[of l] by (simp add: cfac_def)
              qed
            next
              fix Ts :: "'f poly list" and i q h
              assume T: "length Ts = length (clst ?m)" "\<forall>R\<in>set Ts. zr R"
              let ?T = "map2 up (map (\<lambda>kb. ?f kb * ?g kb) (clst ?m)) Ts"
              have t: "rl (?f kb * ?g kb) (lkp (clst ?m) ?T kb) (lkp (clst ?m) Ts kb)" if "kb \<in> set (clst ?m)" for kb
                by (rule lkp_rl[OF T that])
              have M: "rl (of_int (max (xr l) 0)) (mrow ?m ?P ?T l) (mrow ?m Ps Ts l)" if l: "l \<le> ?m" for l
              proof (cases "l < ?m")
                case False
                then have "l = ?m" using l by simp
                then have "max (xr l) 0 = 0" using resid_end[OF eq0] by simp
                then show ?thesis using False by (simp add: mrow_def rl_0)
              next
                case True
                let ?a = "if Suc (l div ?s) < ?c then lkp (clst ?m) ?T (l, False) else 0"
                let ?ka = "if Suc (l div ?s) < ?c then lkp (clst ?m) Ts (l, False) else 0"
                have A: "rl (of_int (fa.u (Suc (l div ?s)) * xr l)) ?a ?ka"
                proof (cases "Suc (l div ?s) < ?c")
                  case True
                  then show ?thesis using t[of "(l, False)"] \<open>l < ?m\<close> by (simp add: clst_in)
                next
                  case False
                  then show ?thesis using u_out[OF False] by (simp add: rl_0)
                qed
                let ?b = "if 0 < l mod ?s then lkp (clst ?m) ?T (l, True) else ?P ! l"
                let ?kb = "if 0 < l mod ?s then lkp (clst ?m) Ts (l, True) else Ps ! l"
                have "rl (of_int (if l mod ?s = 0 then fa.P l else fa.v (l mod ?s) * fa.P l)) ?b ?kb"
                proof (cases "l mod ?s = 0")
                  case True
                  then show ?thesis using p[OF \<open>l < ?m\<close>] by simp
                next
                  case False
                  then show ?thesis using t[of "(l, True)"] \<open>l < ?m\<close> by (simp add: clst_in)
                qed
                from rl_add[OF A this] have "rl (of_int (max (xr l) 0)) (?a + ?b) (?ka + ?kb)"
                  unfolding of_int_add[symmetric] fa.clip[OF True] .
                then show ?thesis unfolding mrow_def if_P[OF True] .
              qed
              show "lrun adv K (k (frow B st ?P ?T)) i q c h = lrun adv K (k' (frow B kst Ps Ts)) i q c h"
              proof (rule k)
                fix o1 assume o1: "o1 < B"
                show "rl (rslt X o1) (frow B st ?P ?T o1) (frow B kst Ps Ts o1)"
                  unfolding frow_def fill_value[OF o1, symmetric]
                  by (intro rl_add rl_diff M) (use st o1 in auto)
              qed
            qed simp
            then show ?thesis by simp
          qed
        qed
      qed simp
    qed
  qed simp
qed

lemma fill_demand:
  assumes o1: "o1 < B"
  shows "demands (X ! o1) p0 (fillv X o1)"
  unfolding fillv_def by (rule side_fills_demand[OF o1])

lemma fill_total: "(\<Sum>o1\<leftarrow>[0..<B]. rslt X o1 - of_nat (sup1 (X ! o1))) = 0"
proof -
  have "map (fillv X) [0..<B] = side_fills p0 (offered X - strict X p0) X"
    by (rule nth_equalityI) (simp_all add: fillv_def)
  then have "(\<Sum>o1\<leftarrow>[0..<B]. fillv X o1) = offered X" using side_aware_at_clearing_price(1)[of X] by simp
  then have "(\<Sum>o1\<leftarrow>[0..<B]. int (fillv X o1) + int 0 - int (sup1 (X ! o1))) = 0"
    unfolding int_sum3 offered_sup by simp
  then have "(\<Sum>o1\<leftarrow>[0..<B]. of_int (int (fillv X o1) + int 0 - int (sup1 (X ! o1)))) = (0 :: 'f)" unfolding of_int_sum by simp
  then show ?thesis by (simp add: rslt_def)
qed

text \<open>A fill of a unit order is all of its units at the price or none.\<close>

lemma unit_argmax:
  assumes "bts = 0" and o1: "o1 < B"
  shows "(rslt X o1 - of_nat (ust 0 p0 (X ! o1))) * (of_nat (uat 0 p0 (X ! o1)) - (rslt X o1 - of_nat (ust 0 p0 (X ! o1)))) = (0 :: 'f)"
proof -
  have q: "fst (snd (X ! o1)) = 1" by (rule unitX[OF assms])
  have "fillv X o1 = ust 0 p0 (X ! o1) \<or> fillv X o1 = ust 0 p0 (X ! o1) + uat 0 p0 (X ! o1)"
    using fill_demand[OF o1] q by (auto simp add: demands_def ust_def uat_def split: if_splits)
  then show ?thesis by (auto simp add: rslt_def)
qed

lemma fill_sim:
  assumes aa: "\<forall>o1<B. rl (of_nat (uat 0 p0 (X ! o1))) (aa o1) (kaa o1)"
    and st: "\<forall>o1<B. rl (of_nat (ust 0 p0 (X ! o1))) (st o1) (kst o1)"
    and su: "\<forall>o1<B. rl (of_nat (sup1 (X ! o1))) (su o1) (ksu o1)"
  shows "lrun adv K (rfill B pl p0 aa st su) i q c h = lrun adv K (sfill zv B kpl p0 kaa kst ksu) i q c h"
  unfolding rfill_def sfill_def
proof (rule clamp_sim[OF aa st su])
  show "\<forall>o1<B. rl (indi (snd (snd (X ! o1)))) (pl (PS o1)) (kpl (PS o1))" using pl[of "PS _"] by simp
  fix x kx i q h assume x: "\<And>o1. o1 < B \<Longrightarrow> rl (rslt X o1) (x o1) (kx o1)"
  show "lrun adv K (if \<not> bit then rfin B pl p0 x else coins nc (\<lambda>co. prods (arg B st aa x) co (\<lambda>tm cv.
         Opn (map (\<lambda>l. acc B (wts cv l) x su tm) [0..<nl]) (\<lambda>ce. if \<forall>y\<in>set ce. y = 0 then rfin B pl p0 x else Fail)))) i q c h
      = lrun adv K (if \<not> bit then sfin zv B kpl p0 kx else scoins nc (\<lambda>co. rnds nc (\<lambda>cs. sprods (arg B kst kaa kx) (map2 up cs co) (\<lambda>tm cv.
         Opn (map (\<lambda>l. up 0 (acc B (wts cv l) kx ksu tm)) [0..<nl]) (\<lambda>_. sfin zv B kpl p0 kx))))) i q c h"
  proof (cases bit)
    case False
    show ?thesis unfolding if_P[OF False] by (rule fin_sim[OF x])
  next
    case True
    then have nn: "\<not> \<not> bit" by blast
    note u = bit[OF True]
    let ?a = "\<lambda>o1. rslt X o1 - of_nat (ust 0 p0 (X ! o1)) :: 'f" and ?at = "\<lambda>o1. of_nat (uat 0 p0 (X ! o1)) :: 'f"
    show ?thesis unfolding if_not_P[OF nn] lrun_coins lrun_scoins lrun_rnds
    proof (rule bind_spmf_cong[OF refl])
      fix cs assume "cs \<in> set_spmf (iid nc U1)"
      then have lc: "length cs = nc" by (rule set_iid_length)
      let ?es = "zip cs (map (\<lambda>x. K (CO x)) [c..<c + nc])"
      have e1: "map2 (\<lambda>x a. up a (K (CO x))) [c..<c + nc] cs = map (\<lambda>e. up (fst e) (snd e)) ?es"
        by (rule nth_equalityI) (simp_all add: lc)
      have e2: "map2 up cs (map (\<lambda>x. K (CO x)) [c..<c + nc]) = map (\<lambda>e. up (fst e) (snd e)) ?es"
        by (rule nth_equalityI) (simp_all add: lc)
      show "lrun adv K (prods (arg B st aa x) (map2 (\<lambda>x a. up a (K (CO x))) [c..<c + nc] cs) (\<lambda>tm cv.
            Opn (map (\<lambda>l. acc B (wts cv l) x su tm) [0..<nl]) (\<lambda>ce. if \<forall>y\<in>set ce. y = 0 then rfin B pl p0 x else Fail))) i q (c + nc) h
          = lrun adv K (sprods (arg B kst kaa kx) (map2 up cs (map (\<lambda>x. K (CO x)) [c..<c + nc])) (\<lambda>tm cv.
            Opn (map (\<lambda>l. up 0 (acc B (wts cv l) kx ksu tm)) [0..<nl]) (\<lambda>_. sfin zv B kpl p0 kx))) i q (c + nc) h"
        unfolding e1 e2 arg_def
      proof (rule prods_rl[where s = ?a and t = "\<lambda>o1. ?at o1 - ?a o1"])
        show "rl (?a o1) (x o1 - st o1) (kx o1 - kst o1) \<and> rl (?at o1 - ?a o1) (aa o1 - (x o1 - st o1)) (kaa o1 - (kx o1 - kst o1))"
          if "o1 \<in> set [0..<B]" for o1
          by (intro conjI rl_diff) (use that aa st x in auto)
        show "zr (snd e)" if e: "e \<in> set ?es" for e
        proof -
          from e have "(fst e, snd e) \<in> set ?es" by simp
          then have "snd e \<in> set (map (\<lambda>x. K (CO x)) [c..<c + nc])" by (rule set_zip_rightD)
          then show ?thesis using K by (auto simp add: wfK_def)
        qed
        fix Ms :: "'f poly list" and q h
        assume M: "length Ms = length [0..<B]" "\<forall>R\<in>set Ms. zr R"
        let ?tm = "map2 up (map (\<lambda>o1. ?a o1 * (?at o1 - ?a o1)) [0..<B]) Ms" and ?cv = "map fst ?es"
        have tm: "rl 0 (?tm ! o1) (Ms ! o1)" if o1: "o1 < B" for o1
          using rl_nth[OF M, of o1 "\<lambda>o1. ?a o1 * (?at o1 - ?a o1)"] o1 unit_argmax[OF u o1] by simp
        have ac: "rl 0 (acc B w x su ?tm) (acc B w kx ksu Ms)" for w
        proof (rule rl_eq)
          show "rl (w 0 * (\<Sum>o1\<leftarrow>[0..<B]. rslt X o1 - of_nat (sup1 (X ! o1))) + (\<Sum>o1\<leftarrow>[0..<B]. w (Suc o1) * 0))
              (acc B w x su ?tm) (acc B w kx ksu Ms)"
            unfolding acc_def by (intro rl_add rl_smult rl_sum rl_diff) (use x su tm in auto)
        qed (simp add: fill_total)
        show "lrun adv K (Opn (map (\<lambda>l. acc B (wts ?cv l) x su ?tm) [0..<nl]) (\<lambda>ce. if \<forall>y\<in>set ce. y = 0 then rfin B pl p0 x else Fail)) i q (c + nc) h
            = lrun adv K (Opn (map (\<lambda>l. up 0 (acc B (wts ?cv l) kx ksu Ms)) [0..<nl]) (\<lambda>_. sfin zv B kpl p0 kx)) i q (c + nc) h"
          by (rule lrun_Opn_rl[where s = "\<lambda>_. 0"]) (simp_all add: ac fin_sim[OF x])
      qed
    qed
  qed
qed

text \<open>The whole clearing.\<close>

theorem clear_sim:
  "lrun adv K (rclr B pl) i q c h = lrun adv K (sclr p0 xv zv B kpl) i q c h"
  unfolding rclr_def sclr_def
proof (rule srch_sim)
  show "0 = p0 div 2 ^ kk" using p0_lt by simp
  show "\<forall>o1<B. rl (of_nat (uat kk 0 (X ! o1))) (at0 cr pl o1) (at0 cz kpl o1)"
  proof (intro allI impI)
    fix o1 assume o1: "o1 < B"
    note q = coded_first[OF limX[OF o1]]
    show "rl (of_nat (uat kk 0 (X ! o1))) (at0 cr pl o1) (at0 cz kpl o1)"
    proof (cases "bts = 0")
      case True
      then have "fst (snd (X ! o1)) = 1" using unitX o1 by blast
      then have "of_nat (uat kk 0 (X ! o1)) = (1 :: 'f)" using q by simp
      then show ?thesis unfolding at0_def if_P[OF True] using rl_c[of 1] by simp
    next
      case False
      show ?thesis unfolding at0_def if_not_P[OF False] using pl[of "PQ o1"] o1 q by simp
    qed
  qed
  show "\<forall>o1<B. rl (of_nat (ust kk 0 (X ! o1))) 0 0"
    using coded_first[OF limX] rl_0 by simp
  show "0 < (0 :: nat) \<or> bts = 0 \<longrightarrow> (\<forall>o1<B. rl (of_nat (sup1 (X ! o1))) (pl (PS o1)) (kpl (PS o1)))"
  proof (intro impI allI)
    fix o1 assume u: "0 < (0 :: nat) \<or> bts = 0" and o1: "o1 < B"
    have "fst (snd (X ! o1)) = 1" using unitX o1 u by blast
    then have "of_nat (sup1 (X ! o1)) = indi (snd (snd (X ! o1)))" by (simp add: sup1_def indi_def)
    then show "rl (of_nat (sup1 (X ! o1))) (pl (PS o1)) (kpl (PS o1))" using pl[of "PS o1"] o1 by simp
  qed
qed (simp_all add: fill_sim)

end

end

end
