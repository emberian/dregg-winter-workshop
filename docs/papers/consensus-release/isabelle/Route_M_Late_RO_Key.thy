theory Route_M_Late_RO_Key
  imports Route_M_Late_RO_Bad
begin

text \<open>
  The random-key term, and the theorem.

  When the challenge key of the single-key game is independent of the ciphertext, the
  adversary \<open>D1\<close>, \<open>D2\<close>, \<open>D3\<close> of theory Route_M_Late_RO_Bad outputs True only if the adversary
  of summed release names that key in a pad query at the member's position. Until one of
  three things happens the run does not depend on the key: such a pad query; a KEM ciphertext
  of the batch that is not an honest one and that the member decapsulates to the key; another
  honest order whose encapsulated secret for that member is the key. So the key lies among at
  most (pad queries + batch length + N) values that are independent of it (\<open>rand_key\<close>).

  The adversary's three stages are lossless here, as stage 1 is in theory Secrecy_Adaptive:
  the probability that a run names the key is compared between two games that agree until it
  does.
\<close>

section \<open>Generic steps\<close>

lemma sampf_map_listed:
  assumes m: "\<And>x. map_spmf (\<Phi> x) (f x) = f x"
  shows "map_spmf (\<lambda>a x. if x \<in> set xs then \<Phi> x (a x) else a x) (sampf f xs) = sampf f xs"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  let ?T = "\<lambda>xs a z. if z \<in> set xs then \<Phi> z (a z) else a z"
  have tr: "?T (x # xs) (a(x := y)) = (?T xs a)(x := \<Phi> x y)" for a y
    by (auto simp add: fun_eq_iff)
  have "map_spmf (?T (x # xs)) (sampf f (x # xs))
      = bind_spmf (f x) (\<lambda>y. bind_spmf (sampf f xs) (\<lambda>a. return_spmf (?T (x # xs) (a(x := y)))))"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = bind_spmf (f x) (\<lambda>y. bind_spmf (sampf f xs) (\<lambda>a. return_spmf ((?T xs a)(x := \<Phi> x y))))"
    by (simp only: tr)
  also have "\<dots> = bind_spmf (f x) (\<lambda>y. bind_spmf (map_spmf (?T xs) (sampf f xs)) (\<lambda>a. return_spmf (a(x := \<Phi> x y))))"
    by (simp only: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf (f x) (\<lambda>y. bind_spmf (sampf f xs) (\<lambda>a. return_spmf (a(x := \<Phi> x y))))"
    by (simp only: Cons.IH)
  also have "\<dots> = bind_spmf (map_spmf (\<Phi> x) (f x)) (\<lambda>y. bind_spmf (sampf f xs) (\<lambda>a. return_spmf (a(x := y))))"
    by (simp only: bind_map_spmf o_def)
  also have "\<dots> = sampf f (x # xs)" unfolding m by simp
  finally show ?case .
qed

definition swp :: "'k \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> 'k" where
  "swp k0 k1 k = (if k = k0 then k1 else if k = k1 then k0 else k)"

lemma swp_inv: "swp k0 k1 (swp k0 k1 k) = k"
  by (auto simp add: swp_def)

lemma swp_at: "swp k0 k1 k1 = k0"
  by (simp add: swp_def)

context route_m_ro
begin

text \<open>The row of g at one secret and one position has the same distribution for every
  secret.\<close>

lemma slice_swap:
  assumes jn: "j < n"
  shows "bind_spmf gsamp (\<lambda>a. H (\<lambda>d. a j (k1, d))) = bind_spmf gsamp (\<lambda>a. H (\<lambda>d. a j (k0, d)))"
proof -
  define \<Phi> where "\<Phi> = (\<lambda>j' (f :: 'k \<times> 'd \<Rightarrow> 'm \<Rightarrow> 'f). if j' = j then (\<lambda>x. f (swp k0 k1 (fst x), snd x)) else f)"
  have m: "map_spmf (\<Phi> j') (spmf_of_set UNIV) = spmf_of_set UNIV" for j'
  proof (cases "j' = j")
    case True
    have "map_spmf (\<lambda>f :: 'k \<times> 'd \<Rightarrow> 'm \<Rightarrow> 'f. (\<lambda>x. f (swp k0 k1 (fst x), snd x))) (spmf_of_set UNIV) = spmf_of_set UNIV"
      by (rule uniform_involution) (simp add: swp_inv)
    then show ?thesis using True by (simp add: \<Phi>_def)
  next
    case False
    then show ?thesis by (simp add: \<Phi>_def)
  qed
  define TT where "TT = (\<lambda>(a :: nat \<Rightarrow> 'k \<times> 'd \<Rightarrow> 'm \<Rightarrow> 'f) j'. if j' \<in> set [0..<n] then \<Phi> j' (a j') else a j')"
  have inv: "map_spmf TT gsamp = gsamp" unfolding TT_def gsamp_def by (rule sampf_map_listed) (rule m)
  have sl: "(\<lambda>d. TT a j (k1, d)) = (\<lambda>d. a j (k0, d))" for a
    using jn by (simp add: TT_def \<Phi>_def swp_at)
  have "bind_spmf gsamp (\<lambda>a. H (\<lambda>d. a j (k1, d))) = bind_spmf (map_spmf TT gsamp) (\<lambda>a. H (\<lambda>d. a j (k1, d)))"
    by (simp only: inv)
  also have "\<dots> = bind_spmf gsamp (\<lambda>a. H (\<lambda>d. TT a j (k1, d)))" by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf gsamp (\<lambda>a. H (\<lambda>d. a j (k0, d)))" by (simp only: sl)
  finally show ?thesis .
qed

section \<open>Losslessness and counting\<close>

lemma lossless_gbody:
  assumes Oc: "\<And>ok s q. lossless_spmf (Oc ok s q)"
    and l1: "lossless_gpv \<I>_full (A1 pks)" and l2: "\<And>s os. lossless_gpv \<I>_full (A2 s os)"
    and l3: "\<And>s rr. lossless_gpv \<I>_full (A3 s rr)"
  shows "lossless_spmf (gbody Oc sl rl A1 A2 A3 pks)"
proof -
  have ex: "lossless_spmf (exec_gpv (Oc ok) A s)" if "lossless_gpv \<I>_full A" for ok A s
    by (rule lossless_exec_gpv[where \<I>=\<I>_full]) (simp_all add: that Oc)
  have R: "lossless_spmf (iid k (order_rand d))" for k d
    by (rule lossless_iid) (simp add: order_rand_def pair_spmf_alt_def lossless_iid)
  show ?thesis by (simp add: gbody_def gtail_def gfin_def ex l1 l2 l3 R)
qed

lemma lorc_count:
  assumes "(y, s') \<in> set_spmf (lorc g \<sigma> ok s q)" "finite (snd s)"
  shows "finite (snd s') \<and> card (snd s') \<le> (if is_padq q then Suc (card (snd s)) else card (snd s))"
  using assms by (cases q) (auto simp add: lorc_def card_insert_if split: if_split_asm)

lemma exec_lorc_count:
  assumes run: "(z, s') \<in> set_spmf (exec_gpv (lorc g \<sigma> ok) A s)"
    and bd: "interaction_bounded_by' is_padq A q" and f0: "finite (snd s)"
  shows "finite (snd s') \<and> card (snd s') \<le> q + card (snd s)"
proof -
  interpret ci: callee_invariant_on "lorc g \<sigma> ok" "\<lambda>s. finite (snd s)" \<I>_full
  proof (unfold_locales, goal_cases)
    case (1 s x y s')
    then show ?case using lorc_count[of y s' g \<sigma> ok s x] by simp
  next
    case 2
    show ?case by simp
  qed
  have fin: "finite (snd s')"
    using ci.exec_gpv_invariant[OF run] f0 by simp
  have "card (snd s') \<le> q + card (snd s)"
  proof (rule ci.interaction_bounded_by'_exec_gpv_count[OF bd run, where count="\<lambda>s. card (snd s)"], goal_cases)
    case (1 s x y s')
    then show ?case using lorc_count[of y s' g \<sigma> ok s x] by simp
  next
    case (2 s x y s')
    then show ?case using lorc_count[of y s' g \<sigma> ok s x] by simp
  qed (simp_all add: f0)
  with fin show ?thesis by simp
qed

text \<open>An outcome records at most as many pad queries as the three stages may ask, and its batch
  is at most as long as stage 2's outputs are.\<close>

lemma gbody_counts:
  assumes r: "r \<in> set_spmf (gbody (lorc g \<sigma>) sl rl A1 A2 A3 pks)"
    and b1: "interaction_bounded_by' is_padq (A1 pks) q1"
    and b2: "\<And>s os. interaction_bounded_by' is_padq (A2 s os) q2"
    and b3: "\<And>s rr. interaction_bounded_by' is_padq (A3 s rr) q3"
    and qb: "\<And>s os bt s2. (bt, s2) \<in> results_gpv \<I>_full (A2 s os) \<Longrightarrow> length bt \<le> qb"
  shows "finite (snd (rst r))" "card (snd (rst r)) \<le> q1 + q2 + q3" "length (rbt r) \<le> qb"
proof -
  from r obtain z1 \<omega>s z2 where z1: "z1 \<in> set_spmf (exec_gpv (lorc g \<sigma> True) (A1 pks) (C, {}))"
    and z2: "z2 \<in> set_spmf (exec_gpv (lorc g \<sigma> True) (A2 (snd (fst z1)) (sl (fst (fst z1)) \<omega>s)) (snd z1))"
    and rr: "r \<in> set_spmf (gfin (lorc g \<sigma>) rl A3 (fst (fst z1)) (sl (fst (fst z1)) \<omega>s) z2)"
    by (auto simp add: gbody_def gtail_def)
  have run1: "(fst z1, snd z1) \<in> set_spmf (exec_gpv (lorc g \<sigma> True) (A1 pks) (C, {}))" using z1 by simp
  from exec_lorc_count[OF run1 b1] have c1: "finite (snd (snd z1))" "card (snd (snd z1)) \<le> q1" by simp_all
  have run2: "(fst z2, snd z2) \<in> set_spmf (exec_gpv (lorc g \<sigma> True) (A2 (snd (fst z1)) (sl (fst (fst z1)) \<omega>s)) (snd z1))"
    using z2 by simp
  from exec_lorc_count[OF run2 b2 c1(1)] c1(2) have c2: "finite (snd (snd z2))" "card (snd (snd z2)) \<le> q1 + q2" by simp_all
  have "fst z2 \<in> results_gpv \<I>_full (A2 (snd (fst z1)) (sl (fst (fst z1)) \<omega>s))"
    unfolding results_gpv_\<I>_full by (rule in_set_spmf_exec_gpv_into_results'_gpv[OF run2])
  then have "(fst (fst z2), snd (fst z2)) \<in> results_gpv \<I>_full (A2 (snd (fst z1)) (sl (fst (fst z1)) \<omega>s))" by simp
  from qb[OF this] have lb: "length (fst (fst z2)) \<le> qb" .
  have bt: "rbt r = fst (fst z2)" by (rule gfin_parts(2)[OF rr])
  have c3: "finite (snd (rst r)) \<and> card (snd (rst r)) \<le> q1 + q2 + q3"
  proof (cases "valid (fst (fst z1)) (sl (fst (fst z1)) \<omega>s) (fst (fst z2))")
    case True
    from rr True obtain z3 where z3: "z3 \<in> set_spmf (exec_gpv (lorc g \<sigma> False) (A3 (snd (fst z2))
          (if B.accepts (fst (fst z2)) then Some (rl (fst (fst z1)) (sl (fst (fst z1)) \<omega>s) (fst (fst z2)) (fst (snd z2))) else None)) (snd z2))"
      and re: "rst r = snd z3" by (auto simp add: gfin_def)
    have run3: "(fst z3, snd z3) \<in> set_spmf (exec_gpv (lorc g \<sigma> False) (A3 (snd (fst z2))
          (if B.accepts (fst (fst z2)) then Some (rl (fst (fst z1)) (sl (fst (fst z1)) \<omega>s) (fst (fst z2)) (fst (snd z2))) else None)) (snd z2))"
      using z3 by simp
    from exec_lorc_count[OF run3 b3 c2(1)] c2(2) show ?thesis by (simp add: re)
  next
    case False
    then have "rst r = snd z2" using rr by (simp add: gfin_def)
    then show ?thesis using c2 by simp
  qed
  show "finite (snd (rst r))" using c3 by simp
  show "card (snd (rst r)) \<le> q1 + q2 + q3" using c3 by simp
  show "length (rbt r) \<le> qb" using lb bt by simp
qed

lemma gbody_bind_cong:
  assumes "\<And>ch \<omega>s z2. bind_spmf (gfin Oc rl A3 ch (sl ch \<omega>s) z2) F = bind_spmf (gfin Oc rl' A3 ch (sl ch \<omega>s) z2) F"
  shows "bind_spmf (gbody Oc sl rl A1 A2 A3 pks) F = bind_spmf (gbody Oc sl rl' A1 A2 A3 pks) F"
  by (simp add: gbody_def gtail_def bind_spmf_assoc assms)

section \<open>The game that does not read the key\<close>

text \<open>\<open>mgK\<close>: the rows at position j and secret k from one function, the others from another.
  In the blind game the oracle and the challenger read \<open>b'\<close>; only the pads of the pair p (its
  wrap, and its member's term for the pair's ciphertext) are the row \<open>\<rho>\<close>.\<close>

definition mgK :: "nat \<Rightarrow> 'k \<Rightarrow> (nat \<Rightarrow> 'k \<times> 'd \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'k \<times> 'd \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> nat \<Rightarrow> 'k \<times> 'd \<Rightarrow> 'm \<Rightarrow> 'f" where
  "mgK j k a b' = (\<lambda>j'. mrg2 (\<lambda>x. j' = j \<and> fst x = k) (a j') (b' j'))"

definition slB where
  "slB b b' \<sigma> cH cC p \<rho> = (\<lambda>ch \<omega>s. osg b ch \<omega>s (\<lambda>i j. fst (encf ch \<sigma> cH cC i j))
     (\<lambda>i j d. if (i, j) = p then \<rho> d else b' j (kR \<sigma> cH cC ch i j, d)))"

definition rlB where
  "rlB b' \<sigma> cH cC p \<rho> = (\<lambda>ch os bt X. map (\<lambda>j. (j, \<Sum>k<length bt. wsh (bt ! k) j
       - (if chal os j (B.ct (bt ! k) j) \<and> (fi os j (B.ct (bt ! k) j), j) = p then \<rho> (B.odig (bt ! k))
          else b' j (dk1 \<sigma> (kR \<sigma> cH cC ch) os j (B.ct (bt ! k) j), B.odig (bt ! k))))) (filter (\<lambda>j. j \<notin> X) hm))"

definition qbody where
  "qbody b b' \<sigma> cH cC p \<rho> A1 A2 A3 = gbody (lorc b' \<sigma>) (slB b b' \<sigma> cH cC p \<rho>) (rlB b' \<sigma> cH cC p \<rho>) A1 A2 A3 (\<lambda>j. K.kem_pk (\<sigma> j))"

text \<open>The three events for a key k and a pair p: another honest order has the secret k for p's
  member; the batch has a ciphertext that is not an honest one and that the member
  decapsulates to k; a pad query named k at the member's position.\<close>

definition coinK where
  "coinK \<sigma> cH p k \<longleftrightarrow> (\<exists>i<N. i \<noteq> fst p \<and> ssf \<sigma> cH (i, snd p) = k)"

definition decK where
  "decK \<sigma> p k os bt \<longleftrightarrow> (\<exists>od\<in>set bt. \<not> chal os (snd p) (B.ct od (snd p)) \<and> decaps (K.kem_sk (\<sigma> (snd p))) (B.ct od (snd p)) = k)"

definition gdK :: "nat \<Rightarrow> 'k \<Rightarrow> nat set \<times> (nat \<times> 'k) set \<Rightarrow> bool" where
  "gdK j k s \<longleftrightarrow> (j, k) \<notin> snd s"

definition okK where
  "okK \<sigma> p k r \<longleftrightarrow> gdK (snd p) k (rst r) \<and> \<not> decK \<sigma> p k (ros r) (rbt r)"

lemma gdK_sticky: "\<not> gdK j k s \<Longrightarrow> (y, s') \<in> set_spmf (lorc g \<sigma> ok s q) \<Longrightarrow> \<not> gdK j k s'"
  by (cases q) (auto simp add: lorc_def gdK_def split: if_split_asm)

lemma stk_gdK: "stk (gdK j k) (lorc g \<sigma>)"
  unfolding stk_def using gdK_sticky by blast

lemma blind_until:
  fixes A2 :: "'s1 \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list
      \<Rightarrow> (('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<times> 's2, ('k, 'd) sumq, ('m \<Rightarrow> 'f, 'seed) sumr) gpv"
  assumes p: "p \<in> set hp" and nc: "\<not> coinK \<sigma> cH p k"
  shows "bind_spmf (wbody (lorc (mgK (snd p) k a b') \<sigma>) b (mgK (snd p) k a b') \<sigma> cH cC (kX \<sigma> cH cC p k) A1 A2 A3) (keep (okK \<sigma> p k))
       = bind_spmf (qbody b b' \<sigma> cH cC p (\<lambda>d. a (snd p) (k, d)) A1 A2 A3) (keep (okK \<sigma> p k))"
proof -
  let ?j = "snd p"
  let ?g = "mgK ?j k a b'" and ?\<rho> = "\<lambda>d. a ?j (k, d)"
  let ?F = "\<lambda>r. if \<not> decK \<sigma> p k (ros r) (rbt r) then return_spmf r else return_pmf None"
  let ?rlW = "\<lambda>ch os bt X. rlg ?g (dk1 \<sigma> (kX \<sigma> cH cC p k ch) os) bt X"
  let ?pks = "\<lambda>j. K.kem_pk (\<sigma> j)"
  let ?St = "stp (gdK ?j k) (lorc b' \<sigma>)"
  have j: "?j \<in> set hm" using p by (auto simp add: set_hp)
  have L: "bind_spmf (wbody (lorc ?g \<sigma>) b ?g \<sigma> cH cC (kX \<sigma> cH cC p k) A1 A2 A3) (keep (okK \<sigma> p k))
      = bind_spmf (gbody (stp (gdK ?j k) (lorc ?g \<sigma>)) (slk b ?g \<sigma> cH cC (kX \<sigma> cH cC p k)) ?rlW A1 A2 A3 ?pks) ?F"
  proof -
    have "bind_spmf (wbody (lorc ?g \<sigma>) b ?g \<sigma> cH cC (kX \<sigma> cH cC p k) A1 A2 A3) (keep (okK \<sigma> p k))
        = bind_spmf (gbody (lorc ?g \<sigma>) (slk b ?g \<sigma> cH cC (kX \<sigma> cH cC p k)) ?rlW A1 A2 A3 ?pks)
            (\<lambda>r. if gdK ?j k (rst r) then ?F r else return_pmf None)"
      unfolding wbody_def by (rule bind_spmf_cong[OF refl]) (simp add: keep_def okK_def)
    also have "\<dots> = (if gdK ?j k (C, {}) then bind_spmf (gbody (stp (gdK ?j k) (lorc ?g \<sigma>)) (slk b ?g \<sigma> cH cC (kX \<sigma> cH cC p k)) ?rlW A1 A2 A3 ?pks) ?F
          else return_pmf None)"
      by (rule gbody_cut[OF stk_gdK])
    finally show ?thesis by (simp add: gdK_def)
  qed
  have R: "bind_spmf (qbody b b' \<sigma> cH cC p ?\<rho> A1 A2 A3) (keep (okK \<sigma> p k))
      = bind_spmf (gbody ?St (slB b b' \<sigma> cH cC p ?\<rho>) (rlB b' \<sigma> cH cC p ?\<rho>) A1 A2 A3 ?pks) ?F"
  proof -
    have "bind_spmf (qbody b b' \<sigma> cH cC p ?\<rho> A1 A2 A3) (keep (okK \<sigma> p k))
        = bind_spmf (gbody (lorc b' \<sigma>) (slB b b' \<sigma> cH cC p ?\<rho>) (rlB b' \<sigma> cH cC p ?\<rho>) A1 A2 A3 ?pks)
            (\<lambda>r. if gdK ?j k (rst r) then ?F r else return_pmf None)"
      unfolding qbody_def by (rule bind_spmf_cong[OF refl]) (simp add: keep_def okK_def)
    also have "\<dots> = (if gdK ?j k (C, {}) then bind_spmf (gbody ?St (slB b b' \<sigma> cH cC p ?\<rho>) (rlB b' \<sigma> cH cC p ?\<rho>) A1 A2 A3 ?pks) ?F
          else return_pmf None)"
      by (rule gbody_cut[OF stk_gdK])
    finally show ?thesis by (simp add: gdK_def)
  qed
  have st: "stp (gdK ?j k) (lorc ?g \<sigma>) = ?St"
    by (rule stp_lorc_cong) (auto simp add: gdK_def mgK_def mrg2_def)
  have pd: "?g j' (kX \<sigma> cH cC p k ch i j', d) = (if (i, j') = p then a ?j (k, d) else b' j' (kR \<sigma> cH cC ch i j', d))"
    if i: "i < N" for ch i j' d
  proof (cases "(i, j') = p")
    case True
    then have "j' = ?j" by auto
    then show ?thesis using True by (simp add: kX_def mgK_def mrg2_def)
  next
    case False
    have "\<not> (j' = ?j \<and> kR \<sigma> cH cC ch i j' = k)"
    proof
      assume e: "j' = ?j \<and> kR \<sigma> cH cC ch i j' = k"
      from e have e1: "j' = ?j" by (rule conjunct1)
      from e have e2: "kR \<sigma> cH cC ch i j' = k" by (rule conjunct2)
      have "i \<noteq> fst p" using False e1 by (cases p) auto
      moreover have "ssf \<sigma> cH (i, ?j) = k" using e2 unfolding e1 kR_hm[OF j] .
      ultimately have "coinK \<sigma> cH p k" unfolding coinK_def using i by blast
      then show False using nc by simp
    qed
    then show ?thesis using False by (auto simp add: kX_def mgK_def mrg2_def)
  qed
  have sl: "slk b ?g \<sigma> cH cC (kX \<sigma> cH cC p k) = slB b b' \<sigma> cH cC p ?\<rho>"
  proof (intro ext)
    fix ch \<omega>s
    show "slk b ?g \<sigma> cH cC (kX \<sigma> cH cC p k) ch \<omega>s = slB b b' \<sigma> cH cC p ?\<rho> ch \<omega>s"
      unfolding slk_def slB_def osg_def by (rule map_cong[OF refl]) (simp add: pd)
  qed
  have M: "bind_spmf (gbody ?St (slB b b' \<sigma> cH cC p ?\<rho>) ?rlW A1 A2 A3 ?pks) ?F
      = bind_spmf (gbody ?St (slB b b' \<sigma> cH cC p ?\<rho>) (rlB b' \<sigma> cH cC p ?\<rho>) A1 A2 A3 ?pks) ?F"
  proof (rule gbody_bind_cong)
    fix ch \<omega>s and z2 :: "(('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<times> 's2) \<times> nat set \<times> (nat \<times> 'k) set"
    let ?os = "slB b b' \<sigma> cH cC p ?\<rho> ch \<omega>s" and ?bt = "fst (fst z2)"
    show "bind_spmf (gfin ?St ?rlW A3 ch ?os z2) ?F = bind_spmf (gfin ?St (rlB b' \<sigma> cH cC p ?\<rho>) A3 ch ?os z2) ?F"
    proof (rule gfin_cong_cut[where P = "\<not> decK \<sigma> p k ?os ?bt"])
      fix r
      assume r: "r \<in> set_spmf (gfin ?St ?rlW A3 ch ?os z2) \<union> set_spmf (gfin ?St (rlB b' \<sigma> cH cC p ?\<rho>) A3 ch ?os z2)"
        and np: "\<not> \<not> decK \<sigma> p k ?os ?bt"
      from r obtain rl0 where rr: "r \<in> set_spmf (gfin ?St rl0 A3 ch ?os z2)" by auto
      have p1: "ros r = ?os" by (rule gfin_parts(1)[OF rr])
      have p2: "rbt r = ?bt" by (rule gfin_parts(2)[OF rr])
      show "?F r = return_pmf None" using np p1 p2 by simp
    next
      assume P: "\<not> decK \<sigma> p k ?os ?bt"
      have tm: "?g j' (dk1 \<sigma> (kX \<sigma> cH cC p k ch) ?os j' (B.ct (?bt ! k') j'), d)
          = (if chal ?os j' (B.ct (?bt ! k') j') \<and> (fi ?os j' (B.ct (?bt ! k') j'), j') = p then a ?j (k, d)
             else b' j' (dk1 \<sigma> (kR \<sigma> cH cC ch) ?os j' (B.ct (?bt ! k') j'), d))"
        if k': "k' < length ?bt" for j' k' d
      proof (cases "chal ?os j' (B.ct (?bt ! k') j')")
        case True
        have i: "fi ?os j' (B.ct (?bt ! k') j') < N" using fi[OF True] by simp
        show ?thesis using True pd[OF i, of j' ch d] by (simp add: dk1_def)
      next
        case False
        have "\<not> (j' = ?j \<and> decaps (K.kem_sk (\<sigma> j')) (B.ct (?bt ! k') j') = k)"
        proof
          assume e: "j' = ?j \<and> decaps (K.kem_sk (\<sigma> j')) (B.ct (?bt ! k') j') = k"
          have "?bt ! k' \<in> set ?bt" using k' by simp
          then have "decK \<sigma> p k ?os ?bt" unfolding decK_def using e False by auto
          then show False using P by simp
        qed
        then show ?thesis using False by (auto simp add: dk1_def mgK_def mrg2_def)
      qed
      show "?rlW ch ?os ?bt (fst (snd z2)) = rlB b' \<sigma> cH cC p ?\<rho> ch ?os ?bt (fst (snd z2))"
        unfolding rlg_def msg_def rlB_def
        by (rule map_cong[OF refl]) (auto intro!: sum.cong simp add: tm)
    qed
  qed
  have "bind_spmf (wbody (lorc ?g \<sigma>) b ?g \<sigma> cH cC (kX \<sigma> cH cC p k) A1 A2 A3) (keep (okK \<sigma> p k))
      = bind_spmf (gbody (stp (gdK ?j k) (lorc ?g \<sigma>)) (slk b ?g \<sigma> cH cC (kX \<sigma> cH cC p k)) ?rlW A1 A2 A3 ?pks) ?F"
    by (rule L)
  also have "\<dots> = bind_spmf (gbody ?St (slB b b' \<sigma> cH cC p ?\<rho>) ?rlW A1 A2 A3 ?pks) ?F"
    by (simp only: st sl)
  also have "\<dots> = bind_spmf (gbody ?St (slB b b' \<sigma> cH cC p ?\<rho>) (rlB b' \<sigma> cH cC p ?\<rho>) A1 A2 A3 ?pks) ?F"
    by (rule M)
  also have "\<dots> = bind_spmf (qbody b b' \<sigma> cH cC p ?\<rho> A1 A2 A3) (keep (okK \<sigma> p k))"
    by (rule R[symmetric])
  finally show ?thesis .
qed

section \<open>A key the adversary has no information about\<close>

lemma rand_core:
  fixes A3 :: "'s2 \<Rightarrow> (nat \<times> ('m \<Rightarrow> 'f)) list option \<Rightarrow> (bool, ('k, 'd) sumq, ('m \<Rightarrow> 'f, 'seed) sumr) gpv"
  assumes p: "p \<in> set hp"
    and l1: "\<And>pks. lossless_gpv \<I>_full (A1 pks)" and l2: "\<And>s os. lossless_gpv \<I>_full (A2 s os)"
    and l3: "\<And>s rr. lossless_gpv \<I>_full (A3 s rr)"
    and b1: "\<And>pks. interaction_bounded_by' is_padq (A1 pks) q1"
    and b2: "\<And>s os. interaction_bounded_by' is_padq (A2 s os) q2"
    and b3: "\<And>s rr. interaction_bounded_by' is_padq (A3 s rr) q3"
    and qb: "\<And>s os bt s2. (bt, s2) \<in> results_gpv \<I>_full (A2 s os) \<Longrightarrow> length bt \<le> qb"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "spmf (bind_spmf gsamp (\<lambda>g. bind_spmf kem_key_gen (\<lambda>k. map_spmf (\<lambda>res. (snd p, k) \<in> snd (rst res))
           (wbody (lorc g \<sigma>) b g \<sigma> cH cC (kX \<sigma> cH cC p k) A1 A2 A3)))) True
       \<le> real (q1 + q2 + q3 + qb + N) * \<delta>"
proof -
  let ?j = "snd p"
  have j: "?j \<in> set hm" using p by (auto simp add: set_hp)
  have jn: "?j < n" using j by (simp add: set_hm)
  define c where "c = real (q1 + q2 + q3 + qb + N) * \<delta>"
  have d0: "0 \<le> \<delta>" by (rule order_trans[OF pmf_nonneg \<delta>])
  have c0: "0 \<le> c" unfolding c_def using d0 by simp
  define k0 :: 'k where "k0 = undefined"
  define V where "V = (\<lambda>g k. map_spmf (\<lambda>res. (?j, k) \<in> snd (rst res)) (wbody (lorc g \<sigma>) b g \<sigma> cH cC (kX \<sigma> cH cC p k) A1 A2 A3))"
  define PP where "PP = (\<lambda>k a b'. wbody (lorc (mgK ?j k a b') \<sigma>) b (mgK ?j k a b') \<sigma> cH cC (kX \<sigma> cH cC p k) A1 A2 A3)"
  define QQ where "QQ = (\<lambda>b' \<rho>. qbody b b' \<sigma> cH cC p \<rho> A1 A2 A3)"
  define EK where "EK = (\<lambda>k (r :: bool \<times> ((nat \<Rightarrow> 'h) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'pk))
      \<times> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<times> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<times> (nat set \<times> (nat \<times> 'k) set)).
      coinK \<sigma> cH p k \<or> \<not> okK \<sigma> p k r)"
  have VP: "V (mgK ?j k a b') k = map_spmf (\<lambda>res. (?j, k) \<in> snd (rst res)) (PP k a b')" for k a b'
    by (simp add: V_def PP_def)
  have lP: "lossless_spmf (PP k a b')" for k a b'
    unfolding PP_def wbody_def by (rule lossless_gbody) (simp_all add: lossless_lorc l1 l2 l3)
  have lQ: "lossless_spmf (QQ b' \<rho>)" for b' \<rho>
    unfolding QQ_def qbody_def by (rule lossless_gbody) (simp_all add: lossless_lorc l1 l2 l3)
  have pw: "spmf (map_spmf (\<lambda>res. (?j, k) \<in> snd (rst res)) (PP k a b')) True
      \<le> spmf (map_spmf (EK k) (QQ b' (\<lambda>d. a ?j (k, d)))) True" for k a b'
  proof (cases "coinK \<sigma> cH p k")
    case True
    have "spmf (map_spmf (EK k) (QQ b' (\<lambda>d. a ?j (k, d)))) True = 1"
      by (rule prob_all[OF lQ]) (simp add: EK_def True)
    then show ?thesis by (simp add: pmf_le_1)
  next
    case False
    have eq: "bind_spmf (PP k a b') (keep (okK \<sigma> p k)) = bind_spmf (QQ b' (\<lambda>d. a ?j (k, d))) (keep (okK \<sigma> p k))"
      unfolding PP_def QQ_def by (rule blind_until[OF p False])
    have ce: "spmf (map_spmf (\<lambda>r. \<not> okK \<sigma> p k r) (PP k a b')) True = spmf (map_spmf (\<lambda>r. \<not> okK \<sigma> p k r) (QQ b' (\<lambda>d. a ?j (k, d)))) True"
      by (rule compl_eq[OF eq lP lQ])
    have "spmf (map_spmf (\<lambda>res. (?j, k) \<in> snd (rst res)) (PP k a b')) True \<le> spmf (map_spmf (\<lambda>r. \<not> okK \<sigma> p k r) (PP k a b')) True"
      by (rule spmf_map_pred_mono) (simp add: okK_def gdK_def)
    also have "\<dots> = spmf (map_spmf (\<lambda>r. \<not> okK \<sigma> p k r) (QQ b' (\<lambda>d. a ?j (k, d)))) True" by (rule ce)
    also have "\<dots> \<le> spmf (map_spmf (EK k) (QQ b' (\<lambda>d. a ?j (k, d)))) True"
      by (rule spmf_map_pred_mono) (simp add: EK_def)
    finally show ?thesis .
  qed
  have mg: "bind_spmf gsamp (\<lambda>g. V g k) = bind_spmf gsamp (\<lambda>a. bind_spmf gsamp (\<lambda>b'. V (mgK ?j k a b') k))" for k
    unfolding gsamp_def mgK_def
    by (rule sampf_merge[where F = "\<lambda>g. V g k" and P = "\<lambda>j' x. j' = ?j \<and> fst x = k", symmetric])
  have sw: "bind_spmf gsamp (\<lambda>a. bind_spmf gsamp (\<lambda>b'. map_spmf (EK k) (QQ b' (\<lambda>d. a ?j (k, d)))))
      = bind_spmf gsamp (\<lambda>a. bind_spmf gsamp (\<lambda>b'. map_spmf (EK k) (QQ b' (\<lambda>d. a ?j (k0, d)))))" for k
    by (rule slice_swap[OF jn, where H = "\<lambda>\<rho>. bind_spmf gsamp (\<lambda>b'. map_spmf (EK k) (QQ b' \<rho>))"])
  have pt: "spmf (map_spmf (\<lambda>k. EK k r) kem_key_gen) True \<le> c" if r: "r \<in> set_spmf (QQ b' \<rho>)" for r b' \<rho>
  proof -
    have r': "r \<in> set_spmf (gbody (lorc b' \<sigma>) (slB b b' \<sigma> cH cC p \<rho>) (rlB b' \<sigma> cH cC p \<rho>) A1 A2 A3 (\<lambda>j. K.kem_pk (\<sigma> j)))"
      using r by (simp add: QQ_def qbody_def)
    have cnt1: "finite (snd (rst r))" by (rule gbody_counts(1)[OF r' b1 b2 b3]) (rule qb)
    have cnt2: "card (snd (rst r)) \<le> q1 + q2 + q3" by (rule gbody_counts(2)[OF r' b1 b2 b3]) (rule qb)
    have cnt3: "length (rbt r) \<le> qb" by (rule gbody_counts(3)[OF r' b1 b2 b3]) (rule qb)
    define S1 where "S1 = (\<lambda>i. ssf \<sigma> cH (i, ?j)) ` {..<N}"
    define S2 where "S2 = snd ` snd (rst r)"
    define S3 where "S3 = (\<lambda>od. decaps (K.kem_sk (\<sigma> ?j)) (B.ct od ?j)) ` set (rbt r)"
    have f: "finite S1" "finite S2" "finite S3" using cnt1 by (simp_all add: S1_def S2_def S3_def)
    have a1: "card S1 \<le> N" unfolding S1_def using card_image_le[of "{..<N}" "\<lambda>i. ssf \<sigma> cH (i, ?j)"] by simp
    have a2: "card S2 \<le> q1 + q2 + q3" unfolding S2_def using card_image_le[OF cnt1, of snd] cnt2 by linarith
    have a3: "card S3 \<le> qb"
    proof -
      have "card S3 \<le> card (set (rbt r))" unfolding S3_def by (rule card_image_le) simp
      also have "\<dots> \<le> length (rbt r)" by (rule card_length)
      also have "\<dots> \<le> qb" by (rule cnt3)
      finally show ?thesis .
    qed
    have fS: "finite (S1 \<union> S2 \<union> S3)" using f by simp
    have cS: "card (S1 \<union> S2 \<union> S3) \<le> q1 + q2 + q3 + qb + N"
      using card_Un_le[of "S1 \<union> S2" S3] card_Un_le[of S1 S2] a1 a2 a3 by linarith
    have sub: "k \<in> S1 \<union> S2 \<union> S3" if e: "EK k r" for k
    proof -
      consider (c) "coinK \<sigma> cH p k" | (g) "(?j, k) \<in> snd (rst r)" | (d) "decK \<sigma> p k (ros r) (rbt r)"
        using e by (auto simp add: EK_def okK_def gdK_def)
      then show ?thesis
      proof cases
        case c
        then obtain i where "i < N" "ssf \<sigma> cH (i, ?j) = k" by (auto simp add: coinK_def)
        then have "k \<in> S1" unfolding S1_def by auto
        then show ?thesis by simp
      next
        case g
        then have "k \<in> S2" unfolding S2_def by (rule rev_image_eqI) simp
        then show ?thesis by simp
      next
        case d
        then obtain od where "od \<in> set (rbt r)" "decaps (K.kem_sk (\<sigma> ?j)) (B.ct od ?j) = k" by (auto simp add: decK_def)
        then have "k \<in> S3" unfolding S3_def by auto
        then show ?thesis by simp
      qed
    qed
    have "spmf (map_spmf (\<lambda>k. EK k r) kem_key_gen) True \<le> spmf (map_spmf (\<lambda>k. k \<in> S1 \<union> S2 \<union> S3) kem_key_gen) True"
      by (rule spmf_map_pred_mono) (rule sub)
    also have "\<dots> \<le> real (q1 + q2 + q3 + qb + N) * \<delta>" by (rule point_bound[OF fS cS \<delta>])
    finally show ?thesis by (simp add: c_def)
  qed
  have "spmf (bind_spmf gsamp (\<lambda>g. bind_spmf kem_key_gen (\<lambda>k. V g k))) True
      = spmf (bind_spmf kem_key_gen (\<lambda>k. bind_spmf gsamp (\<lambda>a. bind_spmf gsamp (\<lambda>b'. V (mgK ?j k a b') k)))) True"
  proof -
    have "bind_spmf gsamp (\<lambda>g. bind_spmf kem_key_gen (\<lambda>k. V g k)) = bind_spmf kem_key_gen (\<lambda>k. bind_spmf gsamp (\<lambda>g. V g k))"
      by (rule bind_commute_spmf)
    then show ?thesis by (simp only: mg)
  qed
  also have "\<dots> \<le> spmf (bind_spmf kem_key_gen (\<lambda>k. bind_spmf gsamp (\<lambda>a. bind_spmf gsamp (\<lambda>b'. map_spmf (EK k) (QQ b' (\<lambda>d. a ?j (k, d))))))) True"
    by (rule spmf_bind_mono, rule spmf_bind_mono, rule spmf_bind_mono) (simp only: VP pw)
  also have "\<dots> = spmf (bind_spmf kem_key_gen (\<lambda>k. bind_spmf gsamp (\<lambda>a. bind_spmf gsamp (\<lambda>b'. map_spmf (EK k) (QQ b' (\<lambda>d. a ?j (k0, d))))))) True"
    by (simp only: sw)
  also have "\<dots> = spmf (bind_spmf gsamp (\<lambda>a. bind_spmf gsamp (\<lambda>b'. bind_spmf (QQ b' (\<lambda>d. a ?j (k0, d))) (\<lambda>r. map_spmf (\<lambda>k. EK k r) kem_key_gen)))) True"
  proof -
    have i: "bind_spmf kem_key_gen (\<lambda>k. map_spmf (EK k) Y) = bind_spmf Y (\<lambda>r. map_spmf (\<lambda>k. EK k r) kem_key_gen)" for Y
      unfolding map_spmf_conv_bind_spmf by (rule bind_commute_spmf)
    have "bind_spmf kem_key_gen (\<lambda>k. bind_spmf gsamp (\<lambda>a. bind_spmf gsamp (\<lambda>b'. map_spmf (EK k) (QQ b' (\<lambda>d. a ?j (k0, d))))))
        = bind_spmf gsamp (\<lambda>a. bind_spmf gsamp (\<lambda>b'. bind_spmf kem_key_gen (\<lambda>k. map_spmf (EK k) (QQ b' (\<lambda>d. a ?j (k0, d))))))"
      by (rule commute3g)
    then show ?thesis by (simp only: i)
  qed
  also have "\<dots> \<le> c"
    by (rule spmf_bind_le_const[OF _ c0], rule spmf_bind_le_const[OF _ c0], rule spmf_bind_le_const[OF _ c0]) (rule pt)
  finally show ?thesis by (simp add: V_def c_def)
qed

text \<open>\<open>hgame\<close> with the member's seed and the pair's coins put back.\<close>

lemma hgame_flat:
  assumes h: "h < length hp"
  shows "hgame h b wr A1 A2 A3 = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
     bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. bind_spmf kem_key_gen (\<lambda>k1.
       hrun h b A1 A2 A3 g \<sigma> cH cC (if wr then ssf \<sigma> cH (hp ! h) else k1))))))"
proof -
  let ?p = "hp ! h" and ?j = "snd (hp ! h)"
  have p: "?p \<in> set hp" using h by simp
  have j: "?j \<in> set hm" using p by (auto simp add: set_hp)
  define W where "W = (\<lambda>\<sigma> cH cC g. bind_spmf kem_key_gen (\<lambda>k1. hrun h b A1 A2 A3 g \<sigma> cH cC (if wr then ssf \<sigma> cH ?p else k1)))"
  have i1: "bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g.
        bind_spmf coin_gen (\<lambda>r. W \<sigma>' (cH(?p := r)) cC g))))
      = bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. W \<sigma>' cH cC g)))" for \<sigma>'
  proof -
    have "bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g.
        bind_spmf coin_gen (\<lambda>r. W \<sigma>' (cH(?p := r)) cC g))))
        = bind_spmf coin_gen (\<lambda>r. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g.
            W \<sigma>' (cH(?p := r)) cC g))))"
      by (rule commute_in[symmetric])
    also have "\<dots> = bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. W \<sigma>' cH cC g)))"
      by (rule sampf_update_bind[where f = "\<lambda>_. coin_gen" and j = "hp ! h"
            and G = "\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. W \<sigma>' cH cC g))", OF ll_coin p, symmetric])
    finally show ?thesis .
  qed
  have "hgame h b wr A1 A2 A3 = bind_spmf seed_gen (\<lambda>s. bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
      bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. bind_spmf coin_gen (\<lambda>r. W (\<sigma>(?j := s)) (cH(?p := r)) cC g))))))"
    by (simp add: hgame_def W_def)
  also have "\<dots> = bind_spmf seed_gen (\<lambda>s. bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
      bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. W (\<sigma>(?j := s)) cH cC g)))))"
    by (simp only: i1)
  also have "\<dots> = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
      bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. W \<sigma> cH cC g))))"
    by (rule sampf_update_bind[where f = "\<lambda>_. seed_gen" and j = "snd (hp ! h)"
          and G = "\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. W \<sigma> cH cC g)))",
          OF ll_seed j, symmetric])
  finally show ?thesis by (simp add: W_def)
qed

lemma rand_key:
  fixes A3 :: "'s2 \<Rightarrow> (nat \<times> ('m \<Rightarrow> 'f)) list option \<Rightarrow> (bool, ('k, 'd) sumq, ('m \<Rightarrow> 'f, 'seed) sumr) gpv"
  assumes h: "h < length hp"
    and l1: "\<And>pks. lossless_gpv \<I>_full (A1 pks)" and l2: "\<And>s os. lossless_gpv \<I>_full (A2 s os)"
    and l3: "\<And>s rr. lossless_gpv \<I>_full (A3 s rr)"
    and b1: "\<And>pks. interaction_bounded_by' is_padq (A1 pks) q1"
    and b2: "\<And>s os. interaction_bounded_by' is_padq (A2 s os) q2"
    and b3: "\<And>s rr. interaction_bounded_by' is_padq (A3 s rr) q3"
    and qb: "\<And>s os bt s2. (bt, s2) \<in> results_gpv \<I>_full (A2 s os) \<Longrightarrow> length bt \<le> qb"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "spmf (hgame h b False A1 A2 A3) True \<le> real (q1 + q2 + q3 + qb + N) * \<delta>"
proof -
  let ?p = "hp ! h" and ?j = "snd (hp ! h)"
  have p: "?p \<in> set hp" using h by simp
  have j: "?j \<in> set hm" using p by (auto simp add: set_hp)
  have jC: "?j \<notin> C" using j by (simp add: set_hm)
  have c0: "0 \<le> real (q1 + q2 + q3 + qb + N) * \<delta>" using order_trans[OF pmf_nonneg \<delta>] by simp
  have e: "hrun h b A1 A2 A3 g \<sigma> cH cC k = bind_spmf (wbody (lorc g \<sigma>) b g \<sigma> cH cC (kX \<sigma> cH cC ?p k) A1 A2 A3)
      (\<lambda>r. if gdj ?j (rst r) then return_spmf ((?j, k) \<in> snd (rst r)) else return_pmf None)" for g \<sigma> cH cC k
    unfolding hrun_def wbody_def gbody_cut[OF stk_gdj]
    using jC by (simp add: gdj_def map_spmf_conv_bind_spmf)
  have le: "spmf (hrun h b A1 A2 A3 g \<sigma> cH cC k) True
      \<le> spmf (map_spmf (\<lambda>res. (?j, k) \<in> snd (rst res)) (wbody (lorc g \<sigma>) b g \<sigma> cH cC (kX \<sigma> cH cC ?p k) A1 A2 A3)) True" for g \<sigma> cH cC k
    unfolding e map_spmf_conv_bind_spmf by (rule spmf_bind_mono) simp
  have core: "spmf (bind_spmf gsamp (\<lambda>g. bind_spmf kem_key_gen (\<lambda>k1. hrun h b A1 A2 A3 g \<sigma> cH cC k1))) True
      \<le> real (q1 + q2 + q3 + qb + N) * \<delta>" for \<sigma> cH cC
  proof -
    have "spmf (bind_spmf gsamp (\<lambda>g. bind_spmf kem_key_gen (\<lambda>k1. hrun h b A1 A2 A3 g \<sigma> cH cC k1))) True
        \<le> spmf (bind_spmf gsamp (\<lambda>g. bind_spmf kem_key_gen (\<lambda>k. map_spmf (\<lambda>res. (?j, k) \<in> snd (rst res))
             (wbody (lorc g \<sigma>) b g \<sigma> cH cC (kX \<sigma> cH cC ?p k) A1 A2 A3)))) True"
      by (rule spmf_bind_mono, rule spmf_bind_mono) (rule le)
    also have "\<dots> \<le> real (q1 + q2 + q3 + qb + N) * \<delta>"
      by (rule rand_core[OF p l1 l2 l3 b1 b2 b3 _ \<delta>]) (rule qb)
    finally show ?thesis .
  qed
  show ?thesis unfolding hgame_flat[OF h]
    by (simp only: if_False)
       (rule spmf_bind_le_const[OF _ c0], rule spmf_bind_le_const[OF _ c0], rule spmf_bind_le_const[OF _ c0], rule core)
qed

section \<open>The theorem\<close>

text \<open>
  Summed release against corruption up to the batch, the pad a random oracle.

  The adversary's three stages are lossless; they ask at most q1, q2 and q3 pad queries; a
  batch that stage 2 outputs has at most qb orders; no KEM key has probability above \<open>\<delta>\<close>
  under \<open>kem_key_gen\<close>. Then the advantage is at most: per honest pair (order, member) twice the
  probability of a decapsulation failure, the advantage of one explicit adversary against
  single-key IND-CCA for each challenge bit, and twice (q1 + q2 + q3 + qb + N)\<open>\<delta>\<close>; per pair
  of honest orders and honest member twice the probability of equal KEM ciphertexts; and two
  collision advantages against the order digest. No term is summed over sets of members.
\<close>

theorem lro_secure:
  fixes A3 :: "'s2 \<Rightarrow> (nat \<times> ('m \<Rightarrow> 'f)) list option \<Rightarrow> (bool, ('k, 'd) sumq, ('m \<Rightarrow> 'f, 'seed) sumr) gpv"
  assumes l1: "\<And>pks. lossless_gpv \<I>_full (A1 pks)" and l2: "\<And>s os. lossless_gpv \<I>_full (A2 s os)"
    and l3: "\<And>s rr. lossless_gpv \<I>_full (A3 s rr)"
    and b1: "\<And>pks. interaction_bounded_by' is_padq (A1 pks) q1"
    and b2: "\<And>s os. interaction_bounded_by' is_padq (A2 s os) q2"
    and b3: "\<And>s rr. interaction_bounded_by' is_padq (A3 s rr) q3"
    and qb: "\<And>s os bt s2. (bt, s2) \<in> results_gpv \<I>_full (A2 s os) \<Longrightarrow> length bt \<le> qb"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "lro_adv A1 A2 A3 \<le> 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + cr_adv digest (lroR True A1 A2 A3) + cr_adv digest (lroR False A1 A2 A3)
     + (\<Sum>h<length hp. K.pcca_adv (D1 h A1) (D2 h True A2) (D3 h A3))
     + (\<Sum>h<length hp. K.pcca_adv (D1 h A1) (D2 h False A2) (D3 h A3))
     + 2 * (real (length hp) * (real (q1 + q2 + q3 + qb + N) * \<delta>))"
proof -
  have r: "spmf (K.pcca_game False (D1 h A1) (D2 h b A2) (D3 h A3)) True \<le> real (q1 + q2 + q3 + qb + N) * \<delta>"
    if "h < length hp" for h b
    unfolding pcca_hgame[OF that] by (rule rand_key[OF that l1 l2 l3 b1 b2 b3 _ \<delta>]) (rule qb)
  have s: "(\<Sum>h<length hp. hterm h b A1 A2 A3)
      \<le> (\<Sum>h<length hp. K.pcca_adv (D1 h A1) (D2 h b A2) (D3 h A3)) + real (length hp) * (real (q1 + q2 + q3 + qb + N) * \<delta>)" for b
  proof -
    have "(\<Sum>h<length hp. hterm h b A1 A2 A3)
        \<le> (\<Sum>h<length hp. K.pcca_adv (D1 h A1) (D2 h b A2) (D3 h A3) + real (q1 + q2 + q3 + qb + N) * \<delta>)"
      by (rule sum_mono) (use r in \<open>simp add: hterm_def\<close>)
    then show ?thesis by (simp add: sum.distrib)
  qed
  show ?thesis using lro_secure_hterm[of A1 A2 A3] s[of True] s[of False] by linarith
qed

end

end
