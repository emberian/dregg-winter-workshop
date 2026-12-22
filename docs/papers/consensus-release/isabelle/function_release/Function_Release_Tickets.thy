theory Function_Release_Tickets
  imports Function_Release_Stock
begin

text \<open>
  A ticket's rows: what is dealt, what the validators make of it with the owner's string
  (\<open>place_rl\<close>, PROOF.md Lemma 4(a), (b)), what the owner is sent (\<open>apk_rl\<close>), and what it reads in
  the end (\<open>owner_reads_fill\<close>).
\<close>

context rounds
begin

section \<open>Rows of a ticket\<close>

text \<open>The secrets of the free rows, from the ticket's random order m, the scalars a and the pads p.\<close>

fun sm :: "(nat \<Rightarrow> cord) \<Rightarrow> (nat \<times> nat \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> mrow \<Rightarrow> 'f" where
  "sm m a p (MU o1 j h) = indi (fst (m o1) ! j = h)" | "sm m a p (MA o1 j) = a (o1, j)"
| "sm m a p (MT o1 j h) = a (o1, j) * indi (fst (m o1) ! j = h)" | "sm m a p (MB o1) = indi (snd (snd (m o1)))"
| "sm m a p (MR o1 b) = indi (fst (snd (m o1)) ! b)" | "sm m a p (MZ o1) = a (o1, 0) * indi (snd (snd (m o1)))"
| "sm m a p (MP o1) = p o1"

fun mtv :: "nat \<Rightarrow> mrow \<Rightarrow> bool" where
  "mtv Tn (MU o1 j h) = (o1 < Tn \<and> j < length wz \<and> 0 < h \<and> h < 2 ^ (wz ! j))" | "mtv Tn (MA o1 j) = (o1 < Tn \<and> j < length wz)"
| "mtv Tn (MT o1 j h) = (o1 < Tn \<and> j < length wz \<and> 0 < h \<and> h < 2 ^ (wz ! j))" | "mtv Tn (MB o1) = (o1 < Tn)"
| "mtv Tn (MR o1 b) = (o1 < Tn \<and> b < bts)" | "mtv Tn (MZ o1) = (o1 < Tn)" | "mtv Tn (MP o1) = (o1 < Tn)"

text \<open>\<open>Placed::new\<close>: the rows of the i-th live ticket after its string \<open>sg\<close>. The digit's rows are
  rotated by the string's digit, the side and the quantity bits flipped by its bits.\<close>

definition dU where "dU c F o1 j h = (if h = 0 then c 1 - (\<Sum>h\<leftarrow>[1..<2 ^ (wz ! j)]. F (MU o1 j h)) else F (MU o1 j h))"
definition dT where "dT F o1 j h = (if h = 0 then F (MA o1 j) - (\<Sum>h\<leftarrow>[1..<2 ^ (wz ! j)]. F (MT o1 j h)) else F (MT o1 j h))"

fun place :: "('f \<Rightarrow> 'f poly) \<Rightarrow> (mrow \<Rightarrow> 'f poly) \<Rightarrow> nat list \<Rightarrow> (nat \<Rightarrow> cord option) \<Rightarrow> prow \<Rightarrow> 'f poly" where
  "place c F lv sg (PE i j h) = dU c F (lv ! i) j ((h + 2 ^ (wz ! j) - fst (the (sg (lv ! i))) ! j) mod 2 ^ (wz ! j))"
| "place c F lv sg (PT i j h) = dT F (lv ! i) j ((h + 2 ^ (wz ! j) - fst (the (sg (lv ! i))) ! j) mod 2 ^ (wz ! j))"
| "place c F lv sg (PA i j) = F (MA (lv ! i) j)"
| "place c F lv sg (PS i) = (if snd (snd (the (sg (lv ! i)))) then c 1 - F (MB (lv ! i)) else F (MB (lv ! i)))"
| "place c F lv sg (PL i) = (if snd (snd (the (sg (lv ! i)))) then F (MA (lv ! i) 0) - F (MZ (lv ! i)) else F (MZ (lv ! i)))"
| "place c F lv sg (PQ i) = (if bts = 0 then c 1 else (\<Sum>b\<leftarrow>[0..<bts]. smult (2 ^ b)
     (if fst (snd (the (sg (lv ! i)))) ! b then c 1 - F (MR (lv ! i) b) else F (MR (lv ! i) b))))"
| "place c F lv sg (PP i) = F (MP (lv ! i))"

lemma rot: "x < W \<Longrightarrow> d < W \<Longrightarrow> h < W \<Longrightarrow> ((x + d) mod W = h) = (x = (h + W - d) mod (W :: nat))"
  by (simp add: mod_pos mod_neg) linarith

lemma osum: "of_nat (\<Sum>x\<leftarrow>xs. g x) = (\<Sum>x\<leftarrow>xs. of_nat (g x) :: 'f)" by (induction xs) simp_all

lemma place_rl:
  assumes F: "\<And>r. mtv Tn r \<Longrightarrow> rl (sm m a p r) (F r) (K r)"
    and o1: "\<And>i. i < length lv \<Longrightarrow> lv ! i < Tn \<and> wfc (m (lv ! i)) \<and> (\<exists>d. sg (lv ! i) = Some d \<and> wfc d)"
    and X: "\<And>i. i < length lv \<Longrightarrow> X ! i = blk (cadd (m (lv ! i)) (the (sg (lv ! i))))"
    and r: "prok (length lv) r"
  shows "rl (sp X (\<lambda>i j. a (lv ! i, j)) (\<lambda>i. p (lv ! i)) r) (place cr F lv sg r) (place cz K lv sg r)"
proof -
  have g: "lv ! i < Tn" "wfc (m (lv ! i))" "wfc (the (sg (lv ! i)))" if "i < length lv" for i using o1[OF that] by auto
  have s1: "indi (x = 0) = 1 - (\<Sum>h\<leftarrow>[1..<W]. indi (x = h))" if "x < W" for x W :: nat
    unfolding sum_indi[OF distinct_upt] using that by (auto simp add: indi_def)
  have s2: "c * indi (x = 0) = c - (\<Sum>h\<leftarrow>[1..<W]. c * indi (x = h))" if "x < W" for x W :: nat and c
    unfolding sum_list_const_mult sum_indi[OF distinct_upt] using that by (auto simp add: indi_def)
  have U: "rl (indi (fst (m o2) ! j = h)) (dU cr F o2 j h) (dU cz K o2 j h)"
    and V: "rl (a (o2, j) * indi (fst (m o2) ! j = h)) (dT F o2 j h) (dT K o2 j h)"
    if o2: "o2 < Tn" "wfc (m o2)" and j: "j < length wz" and h: "h < 2 ^ (wz ! j)" for o2 j h
  proof -
    have b: "fst (m o2) ! j < 2 ^ (wz ! j)" by (rule wfcD(2)[OF o2(2) j])
    show "rl (indi (fst (m o2) ! j = h)) (dU cr F o2 j h) (dU cz K o2 j h)"
    proof (cases "h = 0")
      case True
      show ?thesis unfolding dU_def if_P[OF True] unfolding True s1[OF b]
        by (intro rl_diff rl_c rl_sum) (use F[of "MU o2 j _"] o2 j in auto)
    next
      case False
      then show ?thesis using F[of "MU o2 j h"] o2 j h by (simp add: dU_def)
    qed
    show "rl (a (o2, j) * indi (fst (m o2) ! j = h)) (dT F o2 j h) (dT K o2 j h)"
    proof (cases "h = 0")
      case True
      show ?thesis unfolding dT_def if_P[OF True] unfolding True s2[OF b]
        by (intro rl_diff rl_sum) (use F[of "MU o2 j _"] F[of "MT o2 j _"] F[of "MA o2 j"] o2 j in auto)
    next
      case False
      then show ?thesis using F[of "MT o2 j h"] o2 j h by (simp add: dT_def)
    qed
  qed
  show ?thesis
  proof (cases r)
    case (PE i j h)
    then have i: "i < length lv" and j: "j < length wz" and h: "h < 2 ^ (wz ! j)" using r by simp_all
    have "(dig (sum_list (drop (Suc j) wz)) (wz ! j) (X ! i) = h) = (fst (m (lv ! i)) ! j = (h + 2 ^ (wz ! j) - fst (the (sg (lv ! i))) ! j) mod 2 ^ (wz ! j))"
      unfolding X[OF i] dig_blk[OF wfc_cadd j] using rot[OF wfcD(2)[OF g(2)[OF i] j] wfcD(2)[OF g(3)[OF i] j] h] j by (simp add: cadd_def)
    then show ?thesis using U[OF g(1,2)[OF i] j, of "(h + 2 ^ (wz ! j) - fst (the (sg (lv ! i))) ! j) mod 2 ^ (wz ! j)"] unfolding PE by simp
  next
    case (PT i j h)
    then have i: "i < length lv" and j: "j < length wz" and h: "h < 2 ^ (wz ! j)" using r by simp_all
    have "(dig (sum_list (drop (Suc j) wz)) (wz ! j) (X ! i) = h) = (fst (m (lv ! i)) ! j = (h + 2 ^ (wz ! j) - fst (the (sg (lv ! i))) ! j) mod 2 ^ (wz ! j))"
      unfolding X[OF i] dig_blk[OF wfc_cadd j] using rot[OF wfcD(2)[OF g(2)[OF i] j] wfcD(2)[OF g(3)[OF i] j] h] j by (simp add: cadd_def)
    then show ?thesis using V[OF g(1,2)[OF i] j, of "(h + 2 ^ (wz ! j) - fst (the (sg (lv ! i))) ! j) mod 2 ^ (wz ! j)"] unfolding PT by simp
  next
    case (PA i j)
    then show ?thesis using r F[of "MA (lv ! i) j"] g(1) by simp
  next
    case (PP i)
    then show ?thesis using r F[of "MP (lv ! i)"] g(1) by simp
  next
    case (PS i)
    then have i: "i < length lv" using r by simp
    have b: "rl (indi (snd (snd (m (lv ! i))))) (F (MB (lv ! i))) (K (MB (lv ! i)))" using F[of "MB (lv ! i)"] g(1)[OF i] by simp
    show ?thesis unfolding PS sp.simps place.simps X[OF i]
      by (rule rl_eq[of "if snd (snd (the (sg (lv ! i)))) then 1 - indi (snd (snd (m (lv ! i)))) else indi (snd (snd (m (lv ! i))))"])
         (use b rl_diff[OF rl_c[of 1] b] in \<open>auto simp add: blk_def cadd_def indi_def\<close>)
  next
    case (PL i)
    then have i: "i < length lv" using r by simp
    have l: "0 < length wz" using wz by simp
    have b: "rl (a (lv ! i, 0) * indi (snd (snd (m (lv ! i))))) (F (MZ (lv ! i))) (K (MZ (lv ! i)))"
      and e: "rl (a (lv ! i, 0)) (F (MA (lv ! i) 0)) (K (MA (lv ! i) 0))" using F[of "MZ (lv ! i)"] F[of "MA (lv ! i) 0"] g(1)[OF i] l by simp_all
    show ?thesis unfolding PL sp.simps place.simps X[OF i]
      by (rule rl_eq[of "if snd (snd (the (sg (lv ! i)))) then a (lv ! i, 0) - a (lv ! i, 0) * indi (snd (snd (m (lv ! i)))) else a (lv ! i, 0) * indi (snd (snd (m (lv ! i))))"])
         (use b rl_diff[OF e b] in \<open>auto simp add: blk_def cadd_def indi_def\<close>)
  next
    case (PQ i)
    then have i: "i < length lv" using r by simp
    show ?thesis
    proof (cases "bts = 0")
      case True
      have "fst (snd (X ! i)) = 1" unfolding X[OF i] blk_def fst_conv snd_conv if_P[OF True] ..
      then show ?thesis unfolding PQ sp.simps place.simps if_P[OF True] using rl_c[of 1] by simp
    next
      case False
      let ?d = "the (sg (lv ! i))"
      let ?q = "\<lambda>b. fst (snd (m (lv ! i))) ! b"
      let ?s = "\<lambda>b. if fst (snd ?d) ! b then 1 - indi (?q b) else indi (?q b)"
      have "rl (\<Sum>b\<leftarrow>[0..<bts]. 2 ^ b * ?s b) (place cr F lv sg (PQ i)) (place cz K lv sg (PQ i))"
        unfolding place.simps if_not_P[OF False]
      proof (rule rl_sum, rule rl_smult)
        fix b assume "b \<in> set [0..<bts]"
        then have "rl (indi (?q b)) (F (MR (lv ! i) b)) (K (MR (lv ! i) b))" using F[of "MR (lv ! i) b"] g(1)[OF i] by simp
        then show "rl (?s b) (if fst (snd ?d) ! b then cr 1 - F (MR (lv ! i) b) else F (MR (lv ! i) b)) (if fst (snd ?d) ! b then cz 1 - K (MR (lv ! i) b) else K (MR (lv ! i) b))"
          using rl_diff[OF rl_c[of 1]] by auto
      qed
      moreover have "(\<Sum>b\<leftarrow>[0..<bts]. 2 ^ b * ?s b) = of_nat (fst (snd (X ! i)))"
      proof -
        have "of_nat (fst (snd (X ! i))) = (\<Sum>b\<leftarrow>[0..<bts]. of_nat (if fst (snd (cadd (m (lv ! i)) ?d)) ! b then 2 ^ b else 0) :: 'f)"
          unfolding X[OF i] blk_def fst_conv snd_conv if_not_P[OF False] by (rule osum)
        also have "\<dots> = (\<Sum>b\<leftarrow>[0..<bts]. 2 ^ b * ?s b)"
          by (rule arg_cong[where f = sum_list], rule map_cong[OF refl]) (auto simp add: cadd_def indi_def)
        finally show ?thesis by simp
      qed
      ultimately show ?thesis unfolding PQ sp.simps by (rule rl_eq)
    qed
  qed
qed

section \<open>What an owner reads\<close>

text \<open>\<open>Mask::answer\<close>: the answer rows pack the ticket's random order; field g goes to row
  \<open>fst (plc g)\<close>, shifted by \<open>snd (plc g)\<close> bits. Fields are the digits, the side, the quantity bits.\<close>

definition apk :: "(nat \<Rightarrow> nat \<times> nat) \<Rightarrow> (mrow \<Rightarrow> 'f poly) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'f poly" where
  "apk plc F o1 e = (\<Sum>j\<leftarrow>[0..<length wz]. if fst (plc j) = e then (\<Sum>h\<leftarrow>[1..<2 ^ (wz ! j)]. smult (of_nat (h * 2 ^ snd (plc j))) (F (MU o1 j h))) else 0)
     + ((if fst (plc (length wz)) = e then smult (of_nat (2 ^ snd (plc (length wz)))) (F (MB o1)) else 0)
     + (\<Sum>b\<leftarrow>[0..<bts]. if fst (plc (Suc (length wz + b))) = e then smult (of_nat (2 ^ snd (plc (Suc (length wz + b))))) (F (MR o1 b)) else 0))"

definition pks :: "(nat \<Rightarrow> nat \<times> nat) \<Rightarrow> cord \<Rightarrow> nat \<Rightarrow> 'f" where
  "pks plc m e = (\<Sum>j\<leftarrow>[0..<length wz]. if fst (plc j) = e then of_nat (fst m ! j * 2 ^ snd (plc j)) else 0)
     + ((if fst (plc (length wz)) = e then of_nat (2 ^ snd (plc (length wz))) * indi (snd (snd m)) else 0)
     + (\<Sum>b\<leftarrow>[0..<bts]. if fst (plc (Suc (length wz + b))) = e then of_nat (2 ^ snd (plc (Suc (length wz + b)))) * indi (fst (snd m) ! b) else 0))"

lemma apk_rl:
  assumes F: "\<And>r. mtv Tn r \<Longrightarrow> rl (sm m a p r) (F r) (K r)" and o1: "o1 < Tn" "wfc (m o1)"
  shows "rl (pks plc (m o1) e) (apk plc F o1 e) (apk plc K o1 e)"
  unfolding pks_def apk_def
proof (intro rl_add rl_sum)
  fix j assume "j \<in> set [0..<length wz]"
  then have j: "j < length wz" by simp
  let ?x = "fst (m o1) ! j" and ?s = "snd (plc j)"
  have b: "?x < 2 ^ (wz ! j)" by (rule wfcD(2)[OF o1(2) j])
  have "rl (\<Sum>h\<leftarrow>[1..<2 ^ (wz ! j)]. of_nat (h * 2 ^ ?s) * indi (?x = h)) (\<Sum>h\<leftarrow>[1..<2 ^ (wz ! j)]. smult (of_nat (h * 2 ^ ?s)) (F (MU o1 j h)))
      (\<Sum>h\<leftarrow>[1..<2 ^ (wz ! j)]. smult (of_nat (h * 2 ^ ?s)) (K (MU o1 j h)))"
    by (intro rl_sum rl_smult) (use F[of "MU o1 j _"] o1 j in auto)
  moreover have "(\<Sum>h\<leftarrow>[1..<2 ^ (wz ! j)]. of_nat (h * 2 ^ ?s) * indi (?x = h)) = (of_nat (?x * 2 ^ ?s) :: 'f)"
  proof -
    have "(\<Sum>h\<leftarrow>[1..<2 ^ (wz ! j)]. of_nat (h * 2 ^ ?s) * indi (?x = h)) = (\<Sum>h\<leftarrow>[1..<2 ^ (wz ! j)]. (2 ^ ?s :: 'f) * (of_nat h * indi (?x = h)))"
      by (rule arg_cong[where f = sum_list], rule map_cong[OF refl]) simp
    also have "\<dots> = 2 ^ ?s * of_nat ?x"
      unfolding sum_list_const_mult sum_indi_w[OF distinct_upt] using b by (cases ?x) auto
    finally show ?thesis by simp
  qed
  ultimately show "rl (if fst (plc j) = e then of_nat (?x * 2 ^ ?s) else 0) (if fst (plc j) = e then \<Sum>h\<leftarrow>[1..<2 ^ (wz ! j)]. smult (of_nat (h * 2 ^ ?s)) (F (MU o1 j h)) else 0)
      (if fst (plc j) = e then \<Sum>h\<leftarrow>[1..<2 ^ (wz ! j)]. smult (of_nat (h * 2 ^ ?s)) (K (MU o1 j h)) else 0)"
    using rl_0 by (auto intro: rl_eq)
next
  show "rl (if fst (plc (length wz)) = e then of_nat (2 ^ snd (plc (length wz))) * indi (snd (snd (m o1))) else 0)
      (if fst (plc (length wz)) = e then smult (of_nat (2 ^ snd (plc (length wz)))) (F (MB o1)) else 0)
      (if fst (plc (length wz)) = e then smult (of_nat (2 ^ snd (plc (length wz)))) (K (MB o1)) else 0)"
    using rl_smult[OF F[of "MB o1"]] rl_0 o1 by simp
  show "rl (if fst (plc (Suc (length wz + b))) = e then of_nat (2 ^ snd (plc (Suc (length wz + b)))) * indi (fst (snd (m o1)) ! b) else 0)
      (if fst (plc (Suc (length wz + b))) = e then smult (of_nat (2 ^ snd (plc (Suc (length wz + b))))) (F (MR o1 b)) else 0)
      (if fst (plc (Suc (length wz + b))) = e then smult (of_nat (2 ^ snd (plc (Suc (length wz + b))))) (K (MR o1 b)) else 0)" if "b \<in> set [0..<bts]" for b
    using rl_smult[OF F[of "MR o1 b"]] rl_0 o1 that by simp
qed

text \<open>\<open>Order::read\<close>.\<close>

definition oread :: "block \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow> nat" where
  "oread b p v = (if bit then num v else if fst (snd b) = 0 then 0 else if p < fst b then fst (snd b)
     else if p = fst b then (let x = num (v * inverse (of_nat (fst (snd b)))) in if P div 2 < x then 0 else min x (fst (snd b))) else 0)"

lemma num_nat: "x < P \<Longrightarrow> num (of_nat x) = x" by (rule num_inj[OF num_lt]) (simp_all add: num_id)

text \<open>Every owner reads the fill of the tie rule.\<close>

theorem owner_reads_fill:
  assumes X: "goodb X" and i: "i < length X"
  shows "oread (X ! i) (price X) (rslt X i) = fills (price X) (offered X - strict X (price X)) X ! i"
proof -
  let ?p = "price X" and ?q = "fst (snd (X ! i))"
  have cl: "int (offered X - strict X ?p) = int (offered X) - int (strict X ?p)" using price_clears[of X] by simp
  note fl = fills_nth[OF i, of ?p "offered X - strict X ?p", unfolded cl turn_def[symmetric]]
  have wf: "wfb (X ! i)" using X i by (simp add: goodb_def)
  have tot: "int (units_total X) \<le> bd (length X)" by (rule total_bd) (use X in \<open>simp add: goodb_def\<close>)
  have tb: "2 * \<bar>turn X i\<bar> + 1 \<le> int P" using turn_bound[of i X] tot X i by (simp add: goodb_def)
  have P1: "1 < P" using X bd1[of "length X"] by (simp add: goodb_def)
  show ?thesis
  proof (cases bit)
    case True
    have q: "?q = 1" using wf bit[OF True] unfolding wfb_def by presburger
    have "int (num (rslt X i)) = int (fills ?p (offered X - strict X ?p) X ! i)"
      unfolding fl rslt_def if_P[OF True] using num_nat[OF P1] num_nat[of 0] P1 by (auto simp add: q ust_def uat_def indi_def)
    then show ?thesis unfolding oread_def if_P[OF True] by (simp only: of_nat_eq_iff)
  next
    case False
    have qP: "?q < P"
    proof -
      have "?q \<le> units_total X" unfolding units_total_def using nth_mem[OF i] by (intro member_le_sum_list) simp_all
      then show ?thesis using tot X by (simp add: goodb_def)
    qed
    consider "?q = 0" | "?q \<noteq> 0" "?p < fst (X ! i)" | "?q \<noteq> 0" "?p = fst (X ! i)" | "?q \<noteq> 0" "fst (X ! i) < ?p" by linarith
    then have "int (oread (X ! i) ?p (rslt X i)) = int (fills ?p (offered X - strict X ?p) X ! i)"
    proof cases
      case 3
      have nz: "(of_nat ?q :: 'f) \<noteq> 0" using num_inj[of ?q 0] qP 3(1) by (metis bot_nat_0.not_eq_extremum less_trans of_nat_0)
      have v: "rslt X i * inverse (of_nat ?q) = of_int (turn X i)" unfolding rslt_def if_not_P[OF False] using nz 3 by (simp add: uat_def)
      have n: "int (num (of_int (turn X i))) = (if turn X i < 0 then turn X i + int P else turn X i)"
        unfolding num_of_int using mod_shift[of "int P" "turn X i"] tb by auto
      have gen: "(P div 2 < N) = (t < 0)" if a: "int N = (if t < 0 then t + int P else t)" "2 * \<bar>t\<bar> + 1 \<le> int P" for N and t :: int
      proof (cases "t < 0")
        case True
        then have "int N = t + int P" using a(1) by simp
        then have "int P < 2 * int N" using a(2) True by linarith
        then have "P < 2 * N" by linarith
        then show ?thesis using True by linarith
      next
        case False
        then have "int N = t" using a(1) by simp
        then have "2 * int N < int P" using a(2) False by linarith
        then have "2 * N < P" by linarith
        then show ?thesis using False by linarith
      qed
      have h: "(P div 2 < num (of_int (turn X i))) = (turn X i < 0)" by (rule gen[OF n tb])
      show ?thesis unfolding fl oread_def Let_def v h if_not_P[OF False] using 3 n tb by (auto simp add: min_def max_def)
    qed (unfold fl oread_def if_not_P[OF False], auto)
    then show ?thesis by (simp only: of_nat_eq_iff)
  qed
qed

end

end
