theory Route_M_Late_RO_Exact
  imports Route_M_Late_RO
begin

text \<open>
  The information-theoretic step for summed release with late corruption.

  The game \<open>g1\<close>, kept only on the outcomes that are good (\<open>okE\<close>), does not depend on the
  hidden bit. An outcome is good when no pad query named the encapsulated secret of an honest
  order at the position of a member that is uncorrupted at the end, no two honest orders
  carry one KEM ciphertext for an honest member, and no order of the batch or honest order
  has the digest of an honest order without its head and ciphertexts.

  The proof cuts the good outcomes by the set T of members corrupted at the end. For one T,
  the oracle may stop as soon as a member outside T is corrupted or a pad query names a
  secret of a member outside T; that oracle does not read the rows of g at those secrets, so
  they can be drawn after stage 1, and then every order's polynomial is shifted along the
  polynomial that is 1 at zero and 0 at the members of T while those rows are translated by
  the same amounts. The cut games for all T add up to the good part of the game, so no factor
  in the number of sets appears (\<open>lro_until_bad\<close>).
\<close>

lemma commute_in:
  "bind_spmf a (\<lambda>x. bind_spmf b (\<lambda>y. bind_spmf (c y) (\<lambda>z. bind_spmf d (\<lambda>w. h x y z w))))
   = bind_spmf b (\<lambda>y. bind_spmf (c y) (\<lambda>z. bind_spmf d (\<lambda>w. bind_spmf a (\<lambda>x. h x y z w))))"
proof -
  have "bind_spmf a (\<lambda>x. bind_spmf b (\<lambda>y. bind_spmf (c y) (\<lambda>z. bind_spmf d (\<lambda>w. h x y z w))))
      = bind_spmf b (\<lambda>y. bind_spmf a (\<lambda>x. bind_spmf (c y) (\<lambda>z. bind_spmf d (\<lambda>w. h x y z w))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf b (\<lambda>y. bind_spmf (c y) (\<lambda>z. bind_spmf d (\<lambda>w. bind_spmf a (\<lambda>x. h x y z w))))"
    by (rule bind_spmf_cong[OF refl]) (rule commute3g)
  finally show ?thesis .
qed

context route_m_ro
begin

section \<open>Reindexing a batch by the honest orders it contains\<close>

lemma hset_reindex:
  fixes f :: "nat \<Rightarrow> 'v::comm_monoid_add"
  assumes acc: "B.accepts bt" and j: "j \<in> set hm" and nc: "\<not> collO os" and ncr: "\<not> crO os bt"
  shows "(\<Sum>k<length bt. if chal os j (B.ct (bt ! k) j) \<and> B.odig (bt ! k) = B.odig (os ! fi os j (B.ct (bt ! k) j))
            then f (fi os j (B.ct (bt ! k) j)) else 0)
       = (\<Sum>i\<in>Hset os bt. f i)"
proof -
  have jn: "j < n" using j by (simp add: set_hm)
  let ?c = "\<lambda>k. B.ct (bt ! k) j"
  let ?i = "\<lambda>k. fi os j (?c k)"
  define KK where "KK = {k \<in> {..<length bt}. chal os j (?c k) \<and> B.odig (bt ! k) = B.odig (os ! ?i k)}"
  have Ksub: "KK \<subseteq> {..<length bt}" by (auto simp add: KK_def)
  have s1: "(\<Sum>k<length bt. if chal os j (?c k) \<and> B.odig (bt ! k) = B.odig (os ! ?i k) then f (?i k) else 0)
      = (\<Sum>k<length bt. if k \<in> KK then f (?i k) else 0)"
    by (rule sum.cong[OF refl]) (simp add: KK_def)
  have s2: "(\<Sum>k<length bt. if k \<in> KK then f (?i k) else 0) = (\<Sum>k\<in>KK. f (?i k))"
    using sum.inter_restrict[where A = "{..<length bt}" and B = KK and g = "\<lambda>k. f (?i k)"] Ksub
    by (simp add: Int_absorb1)
  have inj: "inj_on ?i KK"
  proof (rule inj_onI)
    fix k k' assume k: "k \<in> KK" and k': "k' \<in> KK" and e: "?i k = ?i k'"
    have ck: "chal os j (?c k)" "chal os j (?c k')" using k k' by (simp_all add: KK_def)
    have a: "B.ct (os ! ?i k) j = ?c k" using fi[OF ck(1)] by (rule conjunct2)
    have b: "B.ct (os ! ?i k') j = ?c k'" using fi[OF ck(2)] by (rule conjunct2)
    have ceq: "?c k = ?c k'" using a b e by metis
    have kl: "k < length bt" "k' < length bt" using k k' by (simp_all add: KK_def)
    show "k = k'" by (rule B.ciphertext_once[OF acc jn kl(2) kl(1) ceq])
  qed
  have img: "?i ` KK = Hset os bt"
  proof
    show "?i ` KK \<subseteq> Hset os bt"
    proof
      fix i assume "i \<in> ?i ` KK"
      then obtain k where k: "k \<in> KK" "i = ?i k" by auto
      have ch: "chal os j (?c k)" and kl: "k < length bt" and dg: "B.odig (bt ! k) = B.odig (os ! i)"
        using k by (auto simp add: KK_def)
      have iN: "i < N" using fi[OF ch] k(2) by simp
      have "fst (bt ! k) = fst (os ! i) \<and> fst (snd (bt ! k)) = fst (snd (os ! i))"
        using ncr nth_mem[OF kl] iN dg unfolding crO_def by auto
      then show "i \<in> Hset os bt" using iN kl by (auto simp add: Hset_def intro!: bexI[of _ "bt ! k"])
    qed
    show "Hset os bt \<subseteq> ?i ` KK"
    proof
      fix i assume "i \<in> Hset os bt"
      then obtain od where i: "i < N" and od: "od \<in> set bt" "fst od = fst (os ! i)" "fst (snd od) = fst (snd (os ! i))"
        by (auto simp add: Hset_def)
      obtain k where k: "k < length bt" "bt ! k = od" using od(1) by (auto simp add: in_set_conv_nth)
      have c: "?c k = B.ct (os ! i) j" using k od by (simp add: B.ct_def)
      have ch: "chal os j (?c k)" using c i by (auto simp add: chal_def)
      have ik: "?i k = i"
      proof -
        have f1: "?i k < N" using fi[OF ch] by (rule conjunct1)
        have "B.ct (os ! ?i k) j = ?c k" using fi[OF ch] by (rule conjunct2)
        then have f2: "B.ct (os ! ?i k) j = B.ct (os ! i) j" using c by metis
        show ?thesis using f1 f2 nc i j unfolding collO_def by blast
      qed
      have "B.odig (bt ! k) = B.odig (os ! ?i k)" using k od ik by (simp add: B.odig_def)
      then have "k \<in> KK" using k ch by (simp add: KK_def)
      then show "i \<in> ?i ` KK" using ik by (auto intro!: image_eqI[where x = k])
    qed
  qed
  have s3: "(\<Sum>k\<in>KK. f (?i k)) = (\<Sum>i\<in>Hset os bt. f i)"
    using sum.reindex[OF inj, where g = f] img by (simp add: o_def)
  show ?thesis using s1 s2 s3 by simp
qed

section \<open>The good outcomes\<close>

text \<open>An outcome of \<open>g1\<close> is (seeds, honest coins, (guess, stage-1 output, orders, batch, (corrupted
  set, pad-query record))). \<open>hitE p\<close>: a pad query named the secret of the honest pair p =
  (order, member) at that member's position, and the member is uncorrupted at the end.\<close>

definition hitE where
  "hitE p z \<longleftrightarrow> (snd p, ssf (fst z) (fst (snd z)) p) \<in> snd (rst (snd (snd z))) \<and> snd p \<notin> fst (rst (snd (snd z)))"

definition okE where
  "okE z \<longleftrightarrow> \<not> (\<exists>p\<in>set hp. hitE p z) \<and> \<not> collH (fst z) (fst (snd z))
     \<and> \<not> crO (ros (snd (snd z))) (ros (snd (snd z)) @ rbt (snd (snd z)))"

text \<open>For a final set T: the rows that must stay unread, and the property of the oracle state
  that the cut keeps.\<close>

definition frow :: "nat set \<Rightarrow> (nat \<Rightarrow> 'seed) \<Rightarrow> (nat \<times> nat \<Rightarrow> 'coin) \<Rightarrow> nat \<Rightarrow> 'k \<Rightarrow> bool" where
  "frow T \<sigma> cH j k \<longleftrightarrow> j \<in> set hm \<and> j \<notin> T \<and> (\<exists>i<N. k = ssf \<sigma> cH (i, j))"

definition gdT :: "nat set \<Rightarrow> (nat \<Rightarrow> 'seed) \<Rightarrow> (nat \<times> nat \<Rightarrow> 'coin) \<Rightarrow> nat set \<times> (nat \<times> 'k) set \<Rightarrow> bool" where
  "gdT T \<sigma> cH s \<longleftrightarrow> fst s \<subseteq> T \<and> (\<forall>x\<in>snd s. \<not> frow T \<sigma> cH (fst x) (snd x))"

definition cutF where
  "cutF T \<sigma> cH r = (if fst (rst r) = T \<and> \<not> collH \<sigma> cH \<and> \<not> crO (ros r) (ros r @ rbt r)
     then return_spmf (fst r) else return_pmf None)"

lemma gdT_sticky: "\<not> gdT T \<sigma> cH s \<Longrightarrow> (y, s') \<in> set_spmf (lorc g \<sigma>' ok s q) \<Longrightarrow> \<not> gdT T \<sigma> cH s'"
  by (cases q) (auto simp add: lorc_def gdT_def split: if_split_asm)

lemma stk_gdT: "stk (gdT T \<sigma> cH) (lorc g \<sigma>')"
  unfolding stk_def using gdT_sticky by blast

lemma stp_frozen: "(y, s') \<in> set_spmf (stp gd (lorc g \<sigma>) False s q) \<Longrightarrow> fst s' = fst s"
  by (auto simp add: stp_def keep_def split: if_split_asm dest: lorc_frozen)

lemma gfin_frozen:
  assumes fr: "\<And>s q y s'. (y, s') \<in> set_spmf (Oc False s q) \<Longrightarrow> fst s' = fst s"
    and r: "r \<in> set_spmf (gfin Oc rl A3 ch os z2)"
  shows "fst (rst r) = fst (snd z2)"
proof (cases "valid ch os (fst (fst z2))")
  case True
  let ?A = "A3 (snd (fst z2)) (if B.accepts (fst (fst z2)) then Some (rl ch os (fst (fst z2)) (fst (snd z2))) else None)"
  from r True obtain z3 where z3: "z3 \<in> set_spmf (exec_gpv (Oc False) ?A (snd z2))"
    and re: "r = (fst z3, ch, os, fst (fst z2), snd z3)" by (auto simp add: gfin_def)
  interpret I: callee_invariant_on "Oc False" "\<lambda>s. fst s = fst (snd z2)" \<I>_full
  proof (unfold_locales, goal_cases)
    case (1 s x y s')
    then show ?case using fr[of y s' s x] by simp
  next
    case 2
    show ?case by simp
  qed
  have "(fst z3, snd z3) \<in> set_spmf (exec_gpv (Oc False) ?A (snd z2))" using z3 by simp
  then have "fst (snd z3) = fst (snd z2)" by (rule I.exec_gpv_invariant) simp_all
  then show ?thesis by (simp add: re)
next
  case False
  then show ?thesis using r by (simp add: gfin_def)
qed

lemma okE_T:
  assumes X: "fst (rst r) = T"
  shows "okE (\<sigma>, cH, r) \<longleftrightarrow> gdT T \<sigma> cH (rst r) \<and> \<not> collH \<sigma> cH \<and> \<not> crO (ros r) (ros r @ rbt r)"
proof -
  have h: "(\<exists>p\<in>set hp. hitE p (\<sigma>, cH, r)) \<longleftrightarrow> (\<exists>x\<in>snd (rst r). frow T \<sigma> cH (fst x) (snd x))"
  proof
    assume "\<exists>p\<in>set hp. hitE p (\<sigma>, cH, r)"
    then obtain i j where p: "(i, j) \<in> set hp" and hh: "hitE (i, j) (\<sigma>, cH, r)" by auto
    have m: "(j, ssf \<sigma> cH (i, j)) \<in> snd (rst r)" and jX: "j \<notin> fst (rst r)" using hh by (simp_all add: hitE_def)
    have iN: "i < N" and jh: "j \<in> set hm" using p by (auto simp add: set_hp)
    have "frow T \<sigma> cH j (ssf \<sigma> cH (i, j))" unfolding frow_def using iN jh jX[unfolded X] by blast
    then have "frow T \<sigma> cH (fst (j, ssf \<sigma> cH (i, j))) (snd (j, ssf \<sigma> cH (i, j)))" by simp
    then show "\<exists>x\<in>snd (rst r). frow T \<sigma> cH (fst x) (snd x)" using m by blast
  next
    assume "\<exists>x\<in>snd (rst r). frow T \<sigma> cH (fst x) (snd x)"
    then obtain j k where x: "(j, k) \<in> snd (rst r)" and f: "frow T \<sigma> cH j k" by auto
    from f obtain i where i: "i < N" "k = ssf \<sigma> cH (i, j)" and j: "j \<in> set hm" "j \<notin> T" by (auto simp add: frow_def)
    have p: "(i, j) \<in> set hp" using i j by (simp add: set_hp)
    have "hitE (i, j) (\<sigma>, cH, r)" using x i j X by (simp add: hitE_def)
    then show "\<exists>p\<in>set hp. hitE p (\<sigma>, cH, r)" using p by blast
  qed
  show ?thesis unfolding okE_def gdT_def using h X by simp
qed

lemma cutA:
  "(if okE (\<sigma>, cH, r) \<and> fst (rst r) = T then return_spmf (fst r) else return_pmf None)
   = (if gdT T \<sigma> cH (rst r) then cutF T \<sigma> cH r else return_pmf None)"
proof (cases "fst (rst r) = T")
  case True
  show ?thesis using True okE_T[OF True] by (simp add: cutF_def)
next
  case False
  then show ?thesis by (simp add: cutF_def)
qed

section \<open>The shift\<close>

definition dlt where "dlt ch i = (\<lambda>m. xsel True ch i m - xsel False ch i m)"

definition shT :: "'f poly \<Rightarrow> (nat \<Rightarrow> 'h) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'pk)
    \<Rightarrow> (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list \<Rightarrow> (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list" where
  "shT q ch = (\<lambda>\<omega>s. map (\<lambda>(d, \<omega>). shift q d \<omega>) (zip (map (dlt ch) [0..<N]) \<omega>s))"

definition hdg where
  "hdg \<sigma> cH cC ch \<omega>s i = digest ((fst ch i, masked (xsel False ch i) (\<omega>s ! i)), map (\<lambda>j. fst (encf ch \<sigma> cH cC i j)) [0..<n])"

definition Dlt where
  "Dlt T q \<sigma> cH cC ch \<omega>s j = (\<lambda>x. if j \<in> set hm \<and> j \<notin> T \<and> (\<exists>i<N. fst x = ssf \<sigma> cH (i, j) \<and> snd x = hdg \<sigma> cH cC ch \<omega>s i)
     then (\<lambda>m. dlt ch (LEAST i. i < N \<and> fst x = ssf \<sigma> cH (i, j) \<and> snd x = hdg \<sigma> cH cC ch \<omega>s i) m * poly q (pt j))
     else 0)"

definition trn where
  "trn T q \<sigma> cH cC ch \<omega>s = (\<lambda>a j. if j \<in> set [0..<n] then a j + Dlt T q \<sigma> cH cC ch \<omega>s j else a j)"

definition mgF where
  "mgF T \<sigma> cH a b' = (\<lambda>j. mrg2 (\<lambda>x. frow T \<sigma> cH j (fst x)) (a j) (b' j))"

text \<open>The game from the sealing on, with the oracle that stops for T reading the function \<open>b'\<close>
  and the challenger reading g, cut for T.\<close>

definition jt where
  "jt T \<sigma> cH cC b' A2 A3 ch s1 st1 bb g \<omega>s =
     bind_spmf (exec_gpv (stp (gdT T \<sigma> cH) (lorc b' \<sigma>) True) (A2 s1 (slk bb g \<sigma> cH cC (kR \<sigma> cH cC) ch \<omega>s)) st1)
       (\<lambda>z2. bind_spmf (gfin (stp (gdT T \<sigma> cH) (lorc b' \<sigma>)) (\<lambda>ch os bt X. rlg g (dk1 \<sigma> (kR \<sigma> cH cC ch) os) bt X) A3 ch
                (slk bb g \<sigma> cH cC (kR \<sigma> cH cC) ch \<omega>s) z2) (cutF T \<sigma> cH))"

lemma tail_shift:
  fixes q :: "'f poly"
    and A2 :: "'s1 \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list
      \<Rightarrow> (('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<times> 's2, ('k, 'd) sumq, ('m \<Rightarrow> 'f, 'seed) sumr) gpv"
  assumes T: "T \<in> adm"
    and q: "degree q \<le> t - 1" "coeff q 0 = 1" "\<And>j. j \<in> T \<Longrightarrow> poly q (pt j) = 0"
    and \<omega>s: "\<omega>s \<in> set_spmf (iid N (order_rand (t - 1)))"
  shows "jt T \<sigma> cH cC b' A2 A3 ch s1 st1 True (mgF T \<sigma> cH (trn T q \<sigma> cH cC ch \<omega>s a) b') (shT q ch \<omega>s)
       = jt T \<sigma> cH cC b' A2 A3 ch s1 st1 False (mgF T \<sigma> cH a b') \<omega>s"
proof -
  let ?hd = "hdg \<sigma> cH cC ch \<omega>s" and ?D = "Dlt T q \<sigma> cH cC ch \<omega>s"
  let ?S = "shT q ch \<omega>s"
  let ?gT = "mgF T \<sigma> cH (trn T q \<sigma> cH cC ch \<omega>s a) b'" and ?gF = "mgF T \<sigma> cH a b'"
  let ?osT = "slk True ?gT \<sigma> cH cC (kR \<sigma> cH cC) ch ?S" and ?osF = "slk False ?gF \<sigma> cH cC (kR \<sigma> cH cC) ch \<omega>s"
  let ?Oc = "stp (gdT T \<sigma> cH) (lorc b' \<sigma>)"
  have CT: "C \<subseteq> T" using T by (simp add: adm_def)
  have l: "length \<omega>s = N" using \<omega>s by (rule set_iid_length)
  have d: "length (snd (\<omega>s ! i)) = t - 1" if "i < N" for i
  proof -
    have "\<omega>s ! i \<in> set \<omega>s" using that l by simp
    then have "\<omega>s ! i \<in> set_spmf (order_rand (t - 1))" by (rule set_iid_mem[OF \<omega>s])
    then show ?thesis by (rule set_order_rand)
  qed
  have Sn: "?S ! i = shift q (dlt ch i) (\<omega>s ! i)" if "i < N" for i
    using that l by (simp add: shT_def)
  have sh: "share (shift q dd \<omega>) j = (\<lambda>m. share \<omega> j m - dd m * poly q (pt j))"
    if "length (snd \<omega>) = t - 1" for \<omega> dd j
  proof -
    have "degree q \<le> length (snd \<omega>)" using q(1) that by simp
    from shamir_eval_shift[OF this, where r = "fst \<omega>" and \<delta> = dd and x = "pt j"] show ?thesis
      by (simp add: share_def shift_def)
  qed
  have mk: "masked (xsel True ch i) (?S ! i) = masked (xsel False ch i) (\<omega>s ! i)" if "i < N" for i
    using that by (simp add: Sn masked_def shift_def dlt_def q(2) fun_eq_iff algebra_simps)
  have shA: "share (?S ! i) j = (\<lambda>m. share (\<omega>s ! i) j m - dlt ch i m * poly q (pt j))" if "i < N" for i j
    using that by (simp add: Sn sh d)
  have hmT: "j \<in> set hm" if "j < n" "j \<notin> T" for j using that CT by (auto simp add: set_hm)
  have mgtr: "?gT j x = ?gF j x + ?D j x" if jn: "j < n" for j x
  proof (cases "frow T \<sigma> cH j (fst x)")
    case True
    then show ?thesis using jn by (simp add: mgF_def mrg2_def trn_def)
  next
    case False
    have "?D j x = 0" using False by (auto simp add: Dlt_def frow_def)
    then show ?thesis using False by (simp add: mgF_def mrg2_def)
  qed
  have odT: "B.odig (?osT ! i) = ?hd i" if "i < N" for i
    using that by (simp add: slk_def osg_head mk hdg_def)
  have odF: "B.odig (?osF ! i) = ?hd i" if "i < N" for i
    using that by (simp add: slk_def osg_head hdg_def)
  have lT: "length ?osT = N" and lF: "length ?osF = N" by (simp_all add: slk_def)
  show ?thesis
  proof (cases "collH \<sigma> cH")
    case True
    have "bind_spmf Y (cutF T \<sigma> cH) = return_pmf None" for Y :: "(bool \<times> ((nat \<Rightarrow> 'h) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'pk))
        \<times> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<times> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<times> (nat set \<times> (nat \<times> 'k) set)) spmf"
    proof -
      have "bind_spmf Y (cutF T \<sigma> cH) = bind_spmf Y (\<lambda>_. return_pmf None)"
        by (rule bind_spmf_cong[OF refl]) (simp add: cutF_def True)
      then show ?thesis by simp
    qed
    then show ?thesis by (simp add: jt_def)
  next
    case nc: False
    show ?thesis
    proof (cases "\<exists>j i i'. j \<in> set hm \<and> j \<notin> T \<and> i < N \<and> i' < N \<and> i \<noteq> i' \<and> ?hd i = ?hd i'")
      case True
      then obtain j i i' where w: "j \<in> set hm" "i < N" "i' < N" "i \<noteq> i'" "?hd i = ?hd i'" by blast
      have cr: "crO os (os @ bt)"
        if od: "\<And>i. i < N \<Longrightarrow> B.odig (os ! i) = ?hd i"
          and ct: "\<And>i. i < N \<Longrightarrow> B.ct (os ! i) j = fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (i, j)))"
          and len: "length os = N" for os bt :: "('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list"
      proof -
        have mem: "os ! i' \<in> set (os @ bt)" using w(3) len by simp
        have dg: "B.odig (os ! i') = B.odig (os ! i)" using od[OF w(2)] od[OF w(3)] w(5) by simp
        have ne: "(fst (os ! i'), fst (snd (os ! i'))) \<noteq> (fst (os ! i), fst (snd (os ! i)))"
        proof
          assume "(fst (os ! i'), fst (snd (os ! i'))) = (fst (os ! i), fst (snd (os ! i)))"
          then have "B.ct (os ! i') j = B.ct (os ! i) j" by (simp add: B.ct_def)
          then have "fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (i', j))) = fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (i, j)))"
            using ct[OF w(2)] ct[OF w(3)] by simp
          then have "collH \<sigma> cH" unfolding collH_def using w(1,2,3,4) by blast
          then show False using nc by simp
        qed
        show ?thesis unfolding crO_def using mem dg ne w(2) by blast
      qed
      have none: "bind_spmf (gfin ?Oc rl A3 ch os z2) (cutF T \<sigma> cH) = return_pmf None"
        if c: "\<And>bt. crO os (os @ bt)" for rl os z2
      proof -
        have "bind_spmf (gfin ?Oc rl A3 ch os z2) (cutF T \<sigma> cH) = bind_spmf (gfin ?Oc rl A3 ch os z2) (\<lambda>_. return_pmf None)"
        proof (rule bind_spmf_cong[OF refl])
          fix r assume r: "r \<in> set_spmf (gfin ?Oc rl A3 ch os z2)"
          have "ros r = os" using r by (rule gfin_parts(1))
          then show "cutF T \<sigma> cH r = return_pmf None" using c[of "rbt r"] by (simp add: cutF_def)
        qed
        then show ?thesis by simp
      qed
      have crT: "crO ?osT (?osT @ bt)" for bt by (rule cr[OF odT slk_ct[OF _ w(1)] lT])
      have crF: "crO ?osF (?osF @ bt)" for bt by (rule cr[OF odF slk_ct[OF _ w(1)] lF])
      show ?thesis unfolding jt_def none[OF crT] none[OF crF] by simp
    next
      case dd0: False
      have dd: "i = i'" if "j \<in> set hm" "j \<notin> T" "i < N" "i' < N" "?hd i = ?hd i'" for j i i'
        using dd0 that by blast
      have Dv: "?D j (ssf \<sigma> cH (i, j), ?hd i) = (\<lambda>m. dlt ch i m * poly q (pt j))"
        if j: "j \<in> set hm" "j \<notin> T" and i: "i < N" for i j
      proof -
        have L: "(LEAST i'. i' < N \<and> ssf \<sigma> cH (i, j) = ssf \<sigma> cH (i', j) \<and> ?hd i = ?hd i') = i"
        proof (rule Least_equality)
          show "i < N \<and> ssf \<sigma> cH (i, j) = ssf \<sigma> cH (i, j) \<and> ?hd i = ?hd i" using i by simp
          fix y assume "y < N \<and> ssf \<sigma> cH (i, j) = ssf \<sigma> cH (y, j) \<and> ?hd i = ?hd y"
          then have "i = y" using dd[OF j i] by blast
          then show "i \<le> y" by simp
        qed
        have E: "\<exists>i'<N. ssf \<sigma> cH (i, j) = ssf \<sigma> cH (i', j) \<and> ?hd i = ?hd i'" using i by blast
        show ?thesis using j E L by (simp add: Dlt_def)
      qed
      have pw: "share (?S ! i) j + ?gT j (kR \<sigma> cH cC ch i j, ?hd i) = share (\<omega>s ! i) j + ?gF j (kR \<sigma> cH cC ch i j, ?hd i)"
        if i: "i < N" and jn: "j < n" for i j
      proof (cases "j \<in> T")
        case True
        have "?D j (kR \<sigma> cH cC ch i j, ?hd i) = 0" using True by (simp add: Dlt_def)
        moreover have "share (?S ! i) j = share (\<omega>s ! i) j" using True by (simp add: shA[OF i] q(3))
        ultimately show ?thesis by (simp add: mgtr[OF jn])
      next
        case False
        have j: "j \<in> set hm" using hmT[OF jn False] .
        have "?D j (kR \<sigma> cH cC ch i j, ?hd i) = (\<lambda>m. dlt ch i m * poly q (pt j))"
          unfolding kR_hm[OF j] by (rule Dv[OF j False i])
        then show ?thesis by (simp add: mgtr[OF jn] shA[OF i] fun_eq_iff algebra_simps)
      qed
      have os: "?osT = ?osF"
        unfolding slk_def osg_def
      proof (rule map_cong[OF refl])
        fix i assume "i \<in> set [0..<N]"
        then have i: "i < N" by simp
        show "mko (fst ch i, masked (xsel True ch i) (?S ! i)) (\<lambda>j. fst (encf ch \<sigma> cH cC i j)) (\<lambda>j d. share (?S ! i) j + ?gT j (kR \<sigma> cH cC ch i j, d))
            = mko (fst ch i, masked (xsel False ch i) (\<omega>s ! i)) (\<lambda>j. fst (encf ch \<sigma> cH cC i j)) (\<lambda>j d. share (\<omega>s ! i) j + ?gF j (kR \<sigma> cH cC ch i j, d))"
          unfolding mko_def mk[OF i] by (simp add: pw[OF i, unfolded hdg_def] cong: map_cong)
      qed
      have ncO: "\<not> collO ?osF" using nc by (simp add: collO_def collH_def slk_ct cong: conj_cong)
      show ?thesis unfolding jt_def os
      proof (rule bind_spmf_cong[OF refl])
        fix z2 :: "(('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<times> 's2) \<times> nat set \<times> (nat \<times> 'k) set"
        let ?bt = "fst (fst z2)" and ?X = "fst (snd z2)"
        let ?dk = "dk1 \<sigma> (kR \<sigma> cH cC ch) ?osF"
        show "bind_spmf (gfin ?Oc (\<lambda>ch os bt X. rlg ?gT (dk1 \<sigma> (kR \<sigma> cH cC ch) os) bt X) A3 ch ?osF z2) (cutF T \<sigma> cH)
            = bind_spmf (gfin ?Oc (\<lambda>ch os bt X. rlg ?gF (dk1 \<sigma> (kR \<sigma> cH cC ch) os) bt X) A3 ch ?osF z2) (cutF T \<sigma> cH)"
        proof (rule gfin_cong_cut[where P = "?X = T \<and> \<not> crO ?osF (?osF @ ?bt)"])
          fix r
          assume r: "r \<in> set_spmf (gfin ?Oc (\<lambda>ch os bt X. rlg ?gT (dk1 \<sigma> (kR \<sigma> cH cC ch) os) bt X) A3 ch ?osF z2)
              \<union> set_spmf (gfin ?Oc (\<lambda>ch os bt X. rlg ?gF (dk1 \<sigma> (kR \<sigma> cH cC ch) os) bt X) A3 ch ?osF z2)"
            and np: "\<not> (?X = T \<and> \<not> crO ?osF (?osF @ ?bt))"
          from r obtain rl0 where rr: "r \<in> set_spmf (gfin ?Oc rl0 A3 ch ?osF z2)" by auto
          have p1: "ros r = ?osF" by (rule gfin_parts(1)[OF rr])
          have p2: "rbt r = ?bt" by (rule gfin_parts(2)[OF rr])
          have p3: "fst (rst r) = ?X" by (rule gfin_frozen[OF stp_frozen rr])
          show "cutF T \<sigma> cH r = return_pmf None" using np p1 p2 p3 by (auto simp add: cutF_def)
        next
          assume val: "valid ch ?osF ?bt" and acc: "B.accepts ?bt" and P: "?X = T \<and> \<not> crO ?osF (?osF @ ?bt)"
          have ncr: "\<not> crO ?osF ?bt" using P by (auto simp add: crO_def)
          show "rlg ?gT ?dk ?bt ?X = rlg ?gF ?dk ?bt ?X"
          proof (rule rlg_cong)
            fix j assume j: "j \<in> set hm" and jX: "j \<notin> ?X"
            have jn: "j < n" using j by (simp add: set_hm)
            have jT: "j \<notin> T" using jX P by simp
            let ?c = "\<lambda>k. B.ct (?bt ! k) j"
            have Dk: "?D j (?dk j (?c k), B.odig (?bt ! k))
                = (if chal ?osF j (?c k) \<and> B.odig (?bt ! k) = B.odig (?osF ! fi ?osF j (?c k))
                   then (\<lambda>m. dlt ch (fi ?osF j (?c k)) m * poly q (pt j)) else 0)" if k: "k < length ?bt" for k
            proof (cases "chal ?osF j (?c k) \<and> B.odig (?bt ! k) = B.odig (?osF ! fi ?osF j (?c k))")
              case True
              let ?i = "fi ?osF j (?c k)"
              have ch1: "chal ?osF j (?c k)" using True by simp
              have i: "?i < N" using fi[OF ch1] by simp
              have k1: "?dk j (?c k) = ssf \<sigma> cH (?i, j)" using ch1 by (simp add: dk1_def kR_hm[OF j])
              have k2: "B.odig (?bt ! k) = ?hd ?i" using True odF[OF i] by simp
              show ?thesis unfolding k1 k2 using True Dv[OF j jT i] odF[OF i] by simp
            next
              case False
              have "?D j (?dk j (?c k), B.odig (?bt ! k)) = 0"
              proof (rule ccontr)
                assume nz: "?D j (?dk j (?c k), B.odig (?bt ! k)) \<noteq> 0"
                then obtain i where i: "i < N" and dg: "B.odig (?bt ! k) = ?hd i"
                  by (auto simp add: Dlt_def split: if_split_asm)
                have mem: "?bt ! k \<in> set (?osF @ ?bt)" using k by simp
                have dg': "B.odig (?bt ! k) = B.odig (?osF ! i)" using dg odF[OF i] by simp
                have e: "(fst (?bt ! k), fst (snd (?bt ! k))) = (fst (?osF ! i), fst (snd (?osF ! i)))"
                proof (rule ccontr)
                  assume "(fst (?bt ! k), fst (snd (?bt ! k))) \<noteq> (fst (?osF ! i), fst (snd (?osF ! i)))"
                  then have "crO ?osF (?osF @ ?bt)" unfolding crO_def using mem i dg' by blast
                  then show False using P by simp
                qed
                have ce: "?c k = B.ct (?osF ! i) j" using e by (simp add: B.ct_def)
                have ch': "chal ?osF j (?c k)" unfolding chal_def using ce[symmetric] i by blast
                let ?i0 = "fi ?osF j (?c k)"
                have f1: "?i0 < N" using fi[OF ch'] by (rule conjunct1)
                have "B.ct (?osF ! ?i0) j = ?c k" using fi[OF ch'] by (rule conjunct2)
                then have f2: "B.ct (?osF ! ?i0) j = B.ct (?osF ! i) j" using ce by metis
                have "?i0 = i" using f1 f2 ncO i j unfolding collO_def by blast
                then have "B.odig (?bt ! k) = B.odig (?osF ! ?i0)" using dg' by simp
                then show False using False ch' by simp
              qed
              then show ?thesis unfolding if_not_P[OF False] .
            qed
            have sumD: "(\<Sum>k<length ?bt. ?D j (?dk j (?c k), B.odig (?bt ! k))) = 0"
            proof -
              have "(\<Sum>k<length ?bt. ?D j (?dk j (?c k), B.odig (?bt ! k)))
                  = (\<Sum>k<length ?bt. if chal ?osF j (?c k) \<and> B.odig (?bt ! k) = B.odig (?osF ! fi ?osF j (?c k))
                       then (\<lambda>m. dlt ch (fi ?osF j (?c k)) m * poly q (pt j)) else 0)"
                by (rule sum.cong[OF refl]) (simp add: Dk)
              also have "\<dots> = (\<Sum>i\<in>Hset ?osF ?bt. (\<lambda>m. dlt ch i m * poly q (pt j)))"
                by (rule hset_reindex[where f = "\<lambda>i. (\<lambda>m. dlt ch i m * poly q (pt j))", OF acc j ncO ncr])
              also have "\<dots> = 0"
              proof (rule ext)
                fix m
                have "(\<Sum>i\<in>Hset ?osF ?bt. dlt ch i m) = 0"
                  using val by (simp add: valid_def dlt_def xsel_def sum_subtractf)
                then show "(\<Sum>i\<in>Hset ?osF ?bt. (\<lambda>m. dlt ch i m * poly q (pt j))) m = 0 m"
                  by (simp add: sum_fun_apply sum_distrib_right[symmetric])
              qed
              finally show ?thesis .
            qed
            have "msg ?gT ?dk ?bt j = (\<Sum>k<length ?bt. (wsh (?bt ! k) j - ?gF j (?dk j (?c k), B.odig (?bt ! k)))
                  - ?D j (?dk j (?c k), B.odig (?bt ! k)))"
              unfolding msg_def by (rule sum.cong[OF refl]) (simp add: mgtr[OF jn] algebra_simps)
            also have "\<dots> = msg ?gF ?dk ?bt j - (\<Sum>k<length ?bt. ?D j (?dk j (?c k), B.odig (?bt ! k)))"
              by (simp add: msg_def sum_subtractf)
            finally show "msg ?gT ?dk ?bt j = msg ?gF ?dk ?bt j" by (simp add: sumD)
          qed
        qed
      qed
    qed
  qed
qed

lemma jt_swap:
  assumes T: "T \<in> adm"
  shows "bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s. bind_spmf gsamp (\<lambda>a. jt T \<sigma> cH cC b' A2 A3 ch s1 st1 True (mgF T \<sigma> cH a b') \<omega>s))
       = bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s. bind_spmf gsamp (\<lambda>a. jt T \<sigma> cH cC b' A2 A3 ch s1 st1 False (mgF T \<sigma> cH a b') \<omega>s))"
proof -
  let ?R = "iid N (order_rand (t - 1)) :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list spmf"
  let ?J = "jt T \<sigma> cH cC b' A2 A3 ch s1 st1"
  have Tn: "T \<subseteq> {..<n}" and cT: "card T < t" using T by (simp_all add: adm_def)
  define tl where "tl = filter (\<lambda>j. j \<in> T) [0..<n]"
  have stl: "set tl = T" using Tn by (auto simp add: tl_def)
  have nz: "0 \<notin> set (map pt tl)" using pt_nz by (auto simp add: tl_def)
  obtain q :: "'f poly" where q0: "degree q \<le> length tl" "poly q 0 = 1" "\<forall>z\<in>set (map pt tl). poly q z = 0"
    using vanishing_poly[OF nz] by auto
  have ltl: "length tl = card T"
  proof -
    have "distinct tl" by (simp add: tl_def)
    then show ?thesis using distinct_card[of tl] stl by simp
  qed
  have q: "degree q \<le> t - 1" "coeff q 0 = 1" "\<And>j. j \<in> T \<Longrightarrow> poly q (pt j) = 0"
    using q0 ltl cT stl by (auto simp add: poly_0_coeff_0)
  have inv: "map_spmf (shT q ch) ?R = ?R"
    using iid_map_each[where F = "shift q" and p = "order_rand (t - 1) :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) spmf"
        and \<delta>s = "map (dlt ch) [0..<N]", OF shift_order_rand]
    by (simp add: shT_def)
  have tr: "map_spmf (trn T q \<sigma> cH cC ch \<omega>s) gsamp = gsamp" for \<omega>s
    unfolding gsamp_def trn_def by (rule sampf_translate)
  have "bind_spmf ?R (\<lambda>\<omega>s. bind_spmf gsamp (\<lambda>a. ?J True (mgF T \<sigma> cH a b') \<omega>s))
      = bind_spmf (map_spmf (shT q ch) ?R) (\<lambda>\<omega>s. bind_spmf gsamp (\<lambda>a. ?J True (mgF T \<sigma> cH a b') \<omega>s))"
    by (simp only: inv)
  also have "\<dots> = bind_spmf ?R (\<lambda>\<omega>s. bind_spmf gsamp (\<lambda>a. ?J True (mgF T \<sigma> cH a b') (shT q ch \<omega>s)))"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf ?R (\<lambda>\<omega>s. bind_spmf (map_spmf (trn T q \<sigma> cH cC ch \<omega>s) gsamp) (\<lambda>a. ?J True (mgF T \<sigma> cH a b') (shT q ch \<omega>s)))"
    by (simp only: tr)
  also have "\<dots> = bind_spmf ?R (\<lambda>\<omega>s. bind_spmf gsamp (\<lambda>a. ?J True (mgF T \<sigma> cH (trn T q \<sigma> cH cC ch \<omega>s a) b') (shT q ch \<omega>s)))"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf ?R (\<lambda>\<omega>s. bind_spmf gsamp (\<lambda>a. ?J False (mgF T \<sigma> cH a b') \<omega>s))"
    by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl]) (rule tail_shift[OF T q])
  finally show ?thesis .
qed

section \<open>The game cut for one final set does not depend on the bit\<close>

lemma cutT_form:
  assumes T: "T \<in> adm"
  shows "bind_spmf (g1 b A1 A2 A3) (\<lambda>z. if okE z \<and> fst (rst (snd (snd z))) = T then return_spmf (fst (snd (snd z))) else return_pmf None)
       = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC.
           bind_spmf gsamp (\<lambda>b'. bind_spmf (exec_gpv (stp (gdT T \<sigma> cH) (lorc b' \<sigma>) True) (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) (C, {})) (\<lambda>z1.
             bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s. bind_spmf gsamp (\<lambda>a.
               jt T \<sigma> cH cC b' A2 A3 (fst (fst z1)) (snd (fst z1)) (snd z1) b (mgF T \<sigma> cH a b') \<omega>s)))))))"
proof -
  have CT: "C \<subseteq> T" using T by (simp add: adm_def)
  let ?R = "iid N (order_rand (t - 1)) :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list spmf"
  have g0: "gdT T \<sigma> cH (C, {})" for \<sigma> cH using CT by (simp add: gdT_def)
  have s1: "bind_spmf (g1 b A1 A2 A3) (\<lambda>z. if okE z \<and> fst (rst (snd (snd z))) = T then return_spmf (fst (snd (snd z))) else return_pmf None)
      = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC.
          bind_spmf gsamp (\<lambda>g. bind_spmf (wbody (lorc g \<sigma>) b g \<sigma> cH cC (kR \<sigma> cH cC) A1 A2 A3)
            (\<lambda>r. if gdT T \<sigma> cH (rst r) then cutF T \<sigma> cH r else return_pmf None)))))"
    by (simp add: g1_def bind_spmf_assoc bind_map_spmf o_def cutA cong: if_cong)
  have s2: "bind_spmf (wbody (lorc g \<sigma>) b g \<sigma> cH cC \<kappa> A1 A2 A3) (\<lambda>r. if gdT T \<sigma> cH (rst r) then cutF T \<sigma> cH r else return_pmf None)
      = bind_spmf (wbody (stp (gdT T \<sigma> cH) (lorc g \<sigma>)) b g \<sigma> cH cC \<kappa> A1 A2 A3) (cutF T \<sigma> cH)" for g \<sigma> cH cC \<kappa>
    unfolding wbody_def gbody_cut[OF stk_gdT] using g0 by simp
  have s3: "bind_spmf gsamp V = bind_spmf gsamp (\<lambda>a. bind_spmf gsamp (\<lambda>b'. V (mgF T \<sigma> cH a b')))"
    for V :: "(nat \<Rightarrow> 'k \<times> 'd \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> bool spmf" and \<sigma> cH
    unfolding gsamp_def mgF_def
    by (rule sampf_merge[where F = V and P = "\<lambda>j x. frow T \<sigma> cH j (fst x)", symmetric])
  have s4: "stp (gdT T \<sigma> cH) (lorc (mgF T \<sigma> cH a b') \<sigma>) = stp (gdT T \<sigma> cH) (lorc b' \<sigma>)" for \<sigma> cH a b'
    by (rule stp_lorc_cong) (auto simp add: gdT_def mgF_def mrg2_def)
  have s5: "bind_spmf (wbody (stp (gdT T \<sigma> cH) (lorc b' \<sigma>)) b g \<sigma> cH cC (kR \<sigma> cH cC) A1 A2 A3) (cutF T \<sigma> cH)
      = bind_spmf (exec_gpv (stp (gdT T \<sigma> cH) (lorc b' \<sigma>) True) (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) (C, {})) (\<lambda>z1.
          bind_spmf ?R (\<lambda>\<omega>s. jt T \<sigma> cH cC b' A2 A3 (fst (fst z1)) (snd (fst z1)) (snd z1) b g \<omega>s))" for \<sigma> cH cC b' g
    by (simp add: wbody_def gbody_def gtail_def jt_def bind_spmf_assoc)
  have s6: "bind_spmf gsamp (\<lambda>g. bind_spmf (wbody (stp (gdT T \<sigma> cH) (lorc g \<sigma>)) b g \<sigma> cH cC (kR \<sigma> cH cC) A1 A2 A3) (cutF T \<sigma> cH))
      = bind_spmf gsamp (\<lambda>b'. bind_spmf (exec_gpv (stp (gdT T \<sigma> cH) (lorc b' \<sigma>) True) (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) (C, {})) (\<lambda>z1.
             bind_spmf ?R (\<lambda>\<omega>s. bind_spmf gsamp (\<lambda>a.
               jt T \<sigma> cH cC b' A2 A3 (fst (fst z1)) (snd (fst z1)) (snd z1) b (mgF T \<sigma> cH a b') \<omega>s))))" for \<sigma> cH cC
  proof -
    have "bind_spmf gsamp (\<lambda>g. bind_spmf (wbody (stp (gdT T \<sigma> cH) (lorc g \<sigma>)) b g \<sigma> cH cC (kR \<sigma> cH cC) A1 A2 A3) (cutF T \<sigma> cH))
        = bind_spmf gsamp (\<lambda>a. bind_spmf gsamp (\<lambda>b'. bind_spmf (wbody (stp (gdT T \<sigma> cH) (lorc (mgF T \<sigma> cH a b') \<sigma>)) b (mgF T \<sigma> cH a b') \<sigma> cH cC (kR \<sigma> cH cC) A1 A2 A3) (cutF T \<sigma> cH)))"
      by (rule s3)
    also have "\<dots> = bind_spmf gsamp (\<lambda>a. bind_spmf gsamp (\<lambda>b'. bind_spmf (exec_gpv (stp (gdT T \<sigma> cH) (lorc b' \<sigma>) True) (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) (C, {})) (\<lambda>z1.
          bind_spmf ?R (\<lambda>\<omega>s. jt T \<sigma> cH cC b' A2 A3 (fst (fst z1)) (snd (fst z1)) (snd z1) b (mgF T \<sigma> cH a b') \<omega>s))))"
      by (simp only: s4 s5)
    also have "\<dots> = bind_spmf gsamp (\<lambda>b'. bind_spmf (exec_gpv (stp (gdT T \<sigma> cH) (lorc b' \<sigma>) True) (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) (C, {})) (\<lambda>z1.
             bind_spmf ?R (\<lambda>\<omega>s. bind_spmf gsamp (\<lambda>a.
               jt T \<sigma> cH cC b' A2 A3 (fst (fst z1)) (snd (fst z1)) (snd z1) b (mgF T \<sigma> cH a b') \<omega>s))))"
      by (rule commute_in)
    finally show ?thesis .
  qed
  show ?thesis unfolding s1 by (simp only: s2 s6)
qed

lemma cutT_indep:
  assumes T: "T \<in> adm"
  shows "bind_spmf (g1 True A1 A2 A3) (\<lambda>z. if okE z \<and> fst (rst (snd (snd z))) = T then return_spmf (fst (snd (snd z))) else return_pmf None)
       = bind_spmf (g1 False A1 A2 A3) (\<lambda>z. if okE z \<and> fst (rst (snd (snd z))) = T then return_spmf (fst (snd (snd z))) else return_pmf None)"
  unfolding cutT_form[OF T] by (simp only: jt_swap[OF T])

section \<open>The corrupted set stays admissible\<close>

lemma exec_lorc_adm:
  assumes run: "(a, s') \<in> set_spmf (exec_gpv (lorc g \<sigma> ok) A s)" and s: "fst s \<in> adm"
  shows "fst s' \<in> adm"
proof -
  interpret I: callee_invariant_on "lorc g \<sigma> ok" "\<lambda>s. fst s \<in> adm" \<I>_full
  proof (unfold_locales, goal_cases)
    case (1 s x y s')
    then show ?case using lorc_adm[of y s' g \<sigma> ok s x] by simp
  next
    case 2
    show ?case by simp
  qed
  show ?thesis by (rule I.exec_gpv_invariant[OF run]) (simp_all add: s)
qed

lemma gbody_adm:
  assumes r: "r \<in> set_spmf (gbody (lorc g \<sigma>) sl rl A1 A2 A3 pks)"
  shows "fst (rst r) \<in> adm"
proof -
  from r obtain z1 \<omega>s z2 where z1: "z1 \<in> set_spmf (exec_gpv (lorc g \<sigma> True) (A1 pks) (C, {}))"
    and z2: "z2 \<in> set_spmf (exec_gpv (lorc g \<sigma> True) (A2 (snd (fst z1)) (sl (fst (fst z1)) \<omega>s)) (snd z1))"
    and rr: "r \<in> set_spmf (gfin (lorc g \<sigma>) rl A3 (fst (fst z1)) (sl (fst (fst z1)) \<omega>s) z2)"
    by (auto simp add: gbody_def gtail_def)
  have "(fst z1, snd z1) \<in> set_spmf (exec_gpv (lorc g \<sigma> True) (A1 pks) (C, {}))" using z1 by simp
  then have a1: "fst (snd z1) \<in> adm" by (rule exec_lorc_adm) (simp add: C_adm)
  have "(fst z2, snd z2) \<in> set_spmf (exec_gpv (lorc g \<sigma> True) (A2 (snd (fst z1)) (sl (fst (fst z1)) \<omega>s)) (snd z1))" using z2 by simp
  then have a2: "fst (snd z2) \<in> adm" by (rule exec_lorc_adm) (rule a1)
  have "fst (rst r) = fst (snd z2)" by (rule gfin_frozen[OF lorc_frozen rr])
  then show ?thesis using a2 by simp
qed

lemma g1_adm: "z \<in> set_spmf (g1 b A1 A2 A3) \<Longrightarrow> fst (rst (snd (snd z))) \<in> adm"
  by (auto simp add: g1_def wbody_def dest: gbody_adm)

section \<open>Up to the bad outcomes, the game does not depend on the bit\<close>

text \<open>
  The advantage in \<open>lro_game\<close> is at most twice the probability of a decapsulation failure
  plus, for each bit, the probability that the outcome of \<open>g1\<close> is not good. No term is summed
  over sets of members.
\<close>

theorem lro_until_bad:
  "lro_adv A1 A2 A3 \<le> 2 * fail_prob
     + spmf (map_spmf (\<lambda>z. \<not> okE z) (g1 True A1 A2 A3)) True + spmf (map_spmf (\<lambda>z. \<not> okE z) (g1 False A1 A2 A3)) True"
proof -
  define cut where "cut b = bind_spmf (g1 b A1 A2 A3) (\<lambda>z. if okE z then return_spmf (fst (snd (snd z))) else return_pmf None)" for b
  have split: "spmf (cut b) True = (\<Sum>T\<in>adm. spmf (bind_spmf (g1 b A1 A2 A3)
      (\<lambda>z. if fst (rst (snd (snd z))) = T then (if okE z then return_spmf (fst (snd (snd z))) else return_pmf None) else return_pmf None)) True)" for b
    unfolding cut_def by (rule spmf_bind_split_set[OF finite_adm]) (rule g1_adm)
  have re: "(if fst (rst (snd (snd z))) = T then (if okE z then return_spmf (fst (snd (snd z))) else return_pmf None) else return_pmf None)
      = (if okE z \<and> fst (rst (snd (snd z))) = T then return_spmf (fst (snd (snd z))) else return_pmf None)"
    for z :: "(nat \<Rightarrow> 'seed) \<times> (nat \<times> nat \<Rightarrow> 'coin) \<times> (bool \<times> ((nat \<Rightarrow> 'h) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'pk))
        \<times> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<times> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<times> (nat set \<times> (nat \<times> 'k) set))" and T
    by simp
  have ce: "spmf (cut True) True = spmf (cut False) True"
    unfolding split re by (rule sum.cong[OF refl]) (simp only: cutT_indep)
  have up: "spmf (map_spmf (\<lambda>z. fst (snd (snd z))) (g1 b A1 A2 A3)) True
      \<le> spmf (cut b) True + spmf (map_spmf (\<lambda>z. \<not> okE z) (g1 b A1 A2 A3)) True" for b
    unfolding cut_def by (rule spmf_ok_split)
  have lo: "spmf (cut b) True \<le> spmf (map_spmf (\<lambda>z. fst (snd (snd z))) (g1 b A1 A2 A3)) True" for b
    unfolding cut_def by (rule spmf_ok_le)
  have g: "\<bar>spmf (map_spmf (\<lambda>z. fst (snd (snd z))) (g1 True A1 A2 A3)) True - spmf (map_spmf (\<lambda>z. fst (snd (snd z))) (g1 False A1 A2 A3)) True\<bar>
      \<le> spmf (map_spmf (\<lambda>z. \<not> okE z) (g1 True A1 A2 A3)) True + spmf (map_spmf (\<lambda>z. \<not> okE z) (g1 False A1 A2 A3)) True"
    using up[of True] up[of False] lo[of True] lo[of False] ce by linarith
  show ?thesis unfolding lro_adv_def
    using g hop_fail_ro[of True A1 A2 A3] hop_fail_ro[of False A1 A2 A3] by linarith
qed

end

end
