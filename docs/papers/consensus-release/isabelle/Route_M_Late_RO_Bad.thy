theory Route_M_Late_RO_Bad
  imports Route_M_Late_RO_Exact
begin

text \<open>
  The bad outcomes of summed release with late corruption.

  An outcome of \<open>g1\<close> is not good in one of three ways: two honest orders carry one KEM
  ciphertext for an honest member (a probability of the KEM alone); two orders with one digest
  and different heads or ciphertexts (a collision of the order digest, found by \<open>lroR\<close>); or,
  for one honest pair (order, member), a pad query named the pair's encapsulated secret at the
  member's position while the member stayed uncorrupted to the end (\<open>hitE\<close>).

  The last event is the output of an adversary against the single-key game \<open>pcca_game\<close> of
  theory Route_M_CCA on the real key: \<open>D1\<close>, \<open>D2\<close>, \<open>D3\<close> hold every seed but the pair's
  member's, whose public key is the challenger's; they stop when that member is corrupted;
  they put the challenge into the pair's wrap; they ask the member's decapsulations of the
  batch in one list; and they output whether the challenge key was named in a pad query at the
  member's position (\<open>pcca_hgame\<close>, \<open>hit_hgame\<close>).
\<close>

lemma spmf_or_le:
  "spmf (map_spmf (\<lambda>x. A x \<or> B x) p) True \<le> spmf (map_spmf A p) True + spmf (map_spmf B p) True"
proof -
  have "spmf (map_spmf (\<lambda>x. A x \<or> B x) p) True \<le> spmf (map_spmf A p) True + (\<Sum>i<(1::nat). spmf (map_spmf B p) True)"
    by (rule spmf_map_pred_union[where R = "\<lambda>i. B"]) auto
  then show ?thesis by simp
qed

lemma spmf_bind_eqI:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) y = spmf (g x) y"
  shows "spmf (bind_spmf p f) y = spmf (bind_spmf p g) y"
proof (rule order_antisym)
  show "spmf (bind_spmf p f) y \<le> spmf (bind_spmf p g) y" by (rule spmf_bind_mono) (simp add: assms)
  show "spmf (bind_spmf p g) y \<le> spmf (bind_spmf p f) y" by (rule spmf_bind_mono) (simp add: assms)
qed

context route_m_ro
begin

section \<open>The three ways to be bad\<close>

lemma bad_union:
  "spmf (map_spmf (\<lambda>z. \<not> okE z) (g1 b A1 A2 A3)) True
   \<le> spmf (map_spmf (\<lambda>z. collH (fst z) (fst (snd z))) (g1 b A1 A2 A3)) True
     + spmf (map_spmf (\<lambda>z. crO (ros (snd (snd z))) (ros (snd (snd z)) @ rbt (snd (snd z)))) (g1 b A1 A2 A3)) True
     + (\<Sum>h<length hp. spmf (map_spmf (hitE (hp ! h)) (g1 b A1 A2 A3)) True)"
proof -
  have "spmf (map_spmf (\<lambda>z. \<not> okE z) (g1 b A1 A2 A3)) True
      \<le> spmf (map_spmf (\<lambda>z. collH (fst z) (fst (snd z)) \<or> crO (ros (snd (snd z))) (ros (snd (snd z)) @ rbt (snd (snd z)))) (g1 b A1 A2 A3)) True
        + (\<Sum>h<length hp. spmf (map_spmf (hitE (hp ! h)) (g1 b A1 A2 A3)) True)"
  proof (rule spmf_map_pred_union)
    fix z assume "z \<in> set_spmf (g1 b A1 A2 A3)" and nk: "\<not> okE z"
    show "(collH (fst z) (fst (snd z)) \<or> crO (ros (snd (snd z))) (ros (snd (snd z)) @ rbt (snd (snd z))))
        \<or> (\<exists>h<length hp. hitE (hp ! h) z)"
    proof (cases "\<exists>p\<in>set hp. hitE p z")
      case True
      then obtain p where p: "p \<in> set hp" "hitE p z" by blast
      from p(1) obtain h where "h < length hp" "hp ! h = p" by (auto simp add: in_set_conv_nth)
      then show ?thesis using p(2) by blast
    next
      case False
      then show ?thesis using nk by (auto simp add: okE_def)
    qed
  qed
  moreover have "spmf (map_spmf (\<lambda>z. collH (fst z) (fst (snd z)) \<or> crO (ros (snd (snd z))) (ros (snd (snd z)) @ rbt (snd (snd z)))) (g1 b A1 A2 A3)) True
      \<le> spmf (map_spmf (\<lambda>z. collH (fst z) (fst (snd z))) (g1 b A1 A2 A3)) True
        + spmf (map_spmf (\<lambda>z. crO (ros (snd (snd z))) (ros (snd (snd z)) @ rbt (snd (snd z)))) (g1 b A1 A2 A3)) True"
    by (rule spmf_or_le)
  ultimately show ?thesis by linarith
qed

lemma bad_coll: "spmf (map_spmf (\<lambda>z. collH (fst z) (fst (snd z))) (g1 b A1 A2 A3)) True \<le> coll_prob"
proof -
  define R where "R = (\<lambda>\<sigma> cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g.
      wbody (lorc g \<sigma>) b g \<sigma> cH cC (kR \<sigma> cH cC) A1 A2 A3)))"
  have e: "map_spmf (\<lambda>z. collH (fst z) (fst (snd z))) (g1 b A1 A2 A3)
      = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. map_spmf (\<lambda>_. collH \<sigma> cH) (R \<sigma> cH)))"
    by (simp add: g1_def R_def map_bind_spmf o_def spmf.map_comp)
  show ?thesis unfolding e coll_prob_def by (rule marg2_le) simp
qed

text \<open>The collision finder: it plays \<open>g1\<close> and looks for two orders, among the honest ones and
  the batch, with one digest and different heads or ciphertexts.\<close>

definition lroR where
  "lroR b A1 A2 A3 = bind_spmf (g1 b A1 A2 A3) (\<lambda>z. return_pmf (crwit (ros (snd (snd z))) (ros (snd (snd z)) @ rbt (snd (snd z)))))"

lemma bad_cr:
  "spmf (map_spmf (\<lambda>z. crO (ros (snd (snd z))) (ros (snd (snd z)) @ rbt (snd (snd z)))) (g1 b A1 A2 A3)) True
   \<le> cr_adv digest (lroR b A1 A2 A3)"
proof -
  have "spmf (map_spmf (\<lambda>z. crO (ros (snd (snd z))) (ros (snd (snd z)) @ rbt (snd (snd z)))) (g1 b A1 A2 A3)) True
      \<le> spmf (map_spmf (\<lambda>(x, y). x \<noteq> y \<and> digest x = digest y)
          (bind_spmf (g1 b A1 A2 A3) (\<lambda>z. return_pmf (crwit (ros (snd (snd z))) (ros (snd (snd z)) @ rbt (snd (snd z))))))) True"
  proof (rule spmf_map_pred_le_bind_option)
    fix z assume "z \<in> set_spmf (g1 b A1 A2 A3)" and c: "crO (ros (snd (snd z))) (ros (snd (snd z)) @ rbt (snd (snd z)))"
    show "\<exists>y. crwit (ros (snd (snd z))) (ros (snd (snd z)) @ rbt (snd (snd z))) = Some y \<and> (\<lambda>(x, y). x \<noteq> y \<and> digest x = digest y) y"
      by (rule crwit_some[OF c])
  qed
  then show ?thesis by (simp add: cr_adv_def cr_game_def lroR_def)
qed

section \<open>One pair: the game that stops when the pair's member is corrupted\<close>

definition gdj :: "nat \<Rightarrow> nat set \<times> (nat \<times> 'k) set \<Rightarrow> bool" where "gdj j s \<longleftrightarrow> j \<notin> fst s"

lemma gdj_sticky: "\<not> gdj j s \<Longrightarrow> (y, s') \<in> set_spmf (lorc g \<sigma> ok s q) \<Longrightarrow> \<not> gdj j s'"
  by (cases q) (auto simp add: lorc_def gdj_def split: if_split_asm)

lemma stk_gdj: "stk (gdj j) (lorc g \<sigma>)"
  unfolding stk_def using gdj_sticky by blast

text \<open>\<open>kX\<close>: the secrets of the sealing, with the secret of pair p replaced by k. \<open>hrun\<close>: the
  game with that sealing and the oracle that stops when p's member is corrupted; its output
  is whether k was named in a pad query at that member's position. \<open>hgame\<close>: the seed of p's
  member and the coins of p drawn apart, and k the encapsulated secret (\<open>wr\<close>) or an
  independent key.\<close>

definition kX where
  "kX \<sigma> cH cC p k = (\<lambda>ch i j. if (i, j) = p then k else kR \<sigma> cH cC ch i j)"

definition hrun where
  "hrun h b A1 A2 A3 g \<sigma> cH cC k = map_spmf (\<lambda>res. (snd (hp ! h), k) \<in> snd (rst res))
     (wbody (stp (gdj (snd (hp ! h))) (lorc g \<sigma>)) b g \<sigma> cH cC (kX \<sigma> cH cC (hp ! h) k) A1 A2 A3)"

definition hgame where
  "hgame h b wr A1 A2 A3 = bind_spmf seed_gen (\<lambda>s. bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
     bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. bind_spmf coin_gen (\<lambda>r. bind_spmf kem_key_gen (\<lambda>k1.
       hrun h b A1 A2 A3 g (\<sigma>(snd (hp ! h) := s)) (cH(hp ! h := r)) cC
         (if wr then ssf (\<sigma>(snd (hp ! h) := s)) (cH(hp ! h := r)) (hp ! h) else k1))))))))"

lemma kX_real:
  assumes j: "snd p \<in> set hm"
  shows "kX \<sigma> cH cC p (ssf \<sigma> cH p) = kR \<sigma> cH cC"
proof (intro ext)
  fix ch i j'
  show "kX \<sigma> cH cC p (ssf \<sigma> cH p) ch i j' = kR \<sigma> cH cC ch i j'"
  proof (cases "(i, j') = p")
    case True
    have "kR \<sigma> cH cC ch (fst p) (snd p) = ssf \<sigma> cH (fst p, snd p)" by (rule kR_hm[OF j])
    moreover have "fst p = i" "snd p = j'" using True by auto
    ultimately show ?thesis using True by (simp add: kX_def)
  next
    case False
    then show ?thesis by (simp add: kX_def)
  qed
qed

lemma hit_hgame:
  assumes h: "h < length hp"
  shows "spmf (map_spmf (hitE (hp ! h)) (g1 b A1 A2 A3)) True = spmf (hgame h b True A1 A2 A3) True"
proof -
  let ?p = "hp ! h" and ?j = "snd (hp ! h)"
  have p: "?p \<in> set hp" using h by simp
  have j: "?j \<in> set hm" using p by (auto simp add: set_hp)
  have jC: "?j \<notin> C" using j by (simp add: set_hm)
  define Hf where "Hf = (\<lambda>\<sigma> cH cC g. hrun h b A1 A2 A3 g \<sigma> cH cC (ssf \<sigma> cH ?p))"
  have c1: "spmf (map_spmf (hitE ?p) (g1 b A1 A2 A3)) True
      = spmf (bind_spmf (g1 b A1 A2 A3) (\<lambda>z. if gdj ?j (rst (snd (snd z)))
          then return_spmf ((?j, ssf (fst z) (fst (snd z)) ?p) \<in> snd (rst (snd (snd z)))) else return_pmf None)) True"
    unfolding map_spmf_conv_bind_spmf by (rule spmf_bind_eqI) (auto simp add: hitE_def gdj_def)
  have cut: "bind_spmf (wbody (lorc g \<sigma>) b g \<sigma> cH cC (kR \<sigma> cH cC) A1 A2 A3)
        (\<lambda>r. if gdj ?j (rst r) then return_spmf ((?j, ssf \<sigma> cH ?p) \<in> snd (rst r)) else return_pmf None)
      = Hf \<sigma> cH cC g" for g \<sigma> cH cC
    unfolding Hf_def hrun_def kX_real[OF j] wbody_def gbody_cut[OF stk_gdj]
    using jC by (simp add: gdj_def map_spmf_conv_bind_spmf)
  have c2: "bind_spmf (g1 b A1 A2 A3) (\<lambda>z. if gdj ?j (rst (snd (snd z)))
          then return_spmf ((?j, ssf (fst z) (fst (snd z)) ?p) \<in> snd (rst (snd (snd z)))) else return_pmf None)
      = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
          bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. Hf \<sigma> cH cC g))))"
    by (simp add: g1_def bind_spmf_assoc bind_map_spmf o_def cut cong: if_cong)
  have c3: "bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
          bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. Hf \<sigma> cH cC g))))
      = bind_spmf seed_gen (\<lambda>s. bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf coin_gen (\<lambda>r. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
          bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. Hf (\<sigma>(?j := s)) (cH(?p := r)) cC g))))))"
  proof -
    have "bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
          bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. Hf \<sigma> cH cC g))))
        = bind_spmf seed_gen (\<lambda>s. bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
          bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. Hf (\<sigma>(?j := s)) cH cC g)))))"
      by (rule sampf_update_bind[where f = "\<lambda>_. seed_gen" and j = "snd (hp ! h)", OF ll_seed j])
    also have "\<dots> = bind_spmf seed_gen (\<lambda>s. bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf coin_gen (\<lambda>r. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
          bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. Hf (\<sigma>(?j := s)) (cH(?p := r)) cC g))))))"
      by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl],
          rule sampf_update_bind[where f = "\<lambda>_. coin_gen" and j = "hp ! h", OF ll_coin p])
    finally show ?thesis .
  qed
  have c4: "hgame h b True A1 A2 A3
      = bind_spmf seed_gen (\<lambda>s. bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
          bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. bind_spmf coin_gen (\<lambda>r. Hf (\<sigma>(?j := s)) (cH(?p := r)) cC g))))))"
    by (simp add: hgame_def Hf_def bind_spmf_const lossless_weight_spmfD[OF ll_key])
  have c5: "bind_spmf coin_gen (\<lambda>r. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
          bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g. Hf \<sigma>' (cH(?p := r)) cC g))))
      = bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g.
          bind_spmf coin_gen (\<lambda>r. Hf \<sigma>' (cH(?p := r)) cC g))))" for \<sigma>'
    by (rule commute_in)
  show ?thesis unfolding c1 c2 c3 c4 by (simp only: c5)
qed

section \<open>The adversary against the single-key game\<close>

text \<open>Encapsulations from public keys; the sealing and the members' secrets when the pair p
  carries the challenge \<open>ck\<close> = (ciphertext, key); the answers of the decapsulation oracle.\<close>

definition encX where
  "encX ch pks cH cC i j = encaps_det (if j \<in> C then snd (snd (snd ch)) j else pks j) (if j \<in> C then cC (i, j) else cH (i, j))"

definition slX where
  "slX b g pks cH cC p ck = (\<lambda>ch \<omega>s. osg b ch \<omega>s (\<lambda>i j. if (i, j) = p then fst ck else fst (encX ch pks cH cC i j))
     (\<lambda>i j d. g j (if (i, j) = p then snd ck else snd (encX ch pks cH cC i j), d)))"

definition dkX where
  "dkX \<sigma> pks cH cC p ck dans ch os = (\<lambda>j c. if chal os j c
     then (if (fi os j c, j) = p then snd ck else snd (encX ch pks cH cC (fi os j c) j))
     else if j = snd p then (case dans c of Some k \<Rightarrow> k | None \<Rightarrow> snd ck) else decaps (K.kem_sk (\<sigma> j)) c)"

definition dansF where
  "dansF s cst jx bt = (\<lambda>c. if c \<in> set (map (\<lambda>od. B.ct od jx) bt) \<and> c \<noteq> cst then Some (decaps (K.kem_sk s) c) else None)"

definition D1 where
  "D1 h A1 = (\<lambda>pk. bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
     bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g.
       bind_spmf (exec_gpv (stp (gdj (snd (hp ! h))) (lorc g \<sigma>) True) (A1 (pkx h pk \<sigma>)) (C, {}))
         (\<lambda>z1. return_spmf (pk, \<sigma>, cH, cC, g, z1)))))))"

definition D2 where
  "D2 h b A2 = (\<lambda>st ck. bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s.
     bind_spmf (exec_gpv (stp (gdj (snd (hp ! h))) (lorc (fst (snd (snd (snd (snd st))))) (fst (snd st))) True)
         (A2 (snd (fst (snd (snd (snd (snd (snd st)))))))
            (slX b (fst (snd (snd (snd (snd st))))) (pkx h (fst st) (fst (snd st))) (fst (snd (snd st))) (fst (snd (snd (snd st)))) (hp ! h) ck
               (fst (fst (snd (snd (snd (snd (snd st))))))) \<omega>s))
         (snd (snd (snd (snd (snd (snd st)))))))
       (\<lambda>z2. return_spmf (map (\<lambda>od. B.ct od (snd (hp ! h))) (fst (fst z2)),
          (st, ck, slX b (fst (snd (snd (snd (snd st))))) (pkx h (fst st) (fst (snd st))) (fst (snd (snd st))) (fst (snd (snd (snd st)))) (hp ! h) ck
               (fst (fst (snd (snd (snd (snd (snd st))))))) \<omega>s, z2)))))"

definition D3 where
  "D3 h A3 = (\<lambda>st2 dans. map_spmf (\<lambda>res. (snd (hp ! h), snd (fst (snd st2))) \<in> snd (rst res))
     (gfin (stp (gdj (snd (hp ! h))) (lorc (fst (snd (snd (snd (snd (fst st2)))))) (fst (snd (fst st2)))))
        (\<lambda>ch os bt X. rlg (fst (snd (snd (snd (snd (fst st2)))))) (dkX (fst (snd (fst st2))) (pkx h (fst (fst st2)) (fst (snd (fst st2))))
            (fst (snd (snd (fst st2)))) (fst (snd (snd (snd (fst st2))))) (hp ! h) (fst (snd st2)) dans ch os) bt X)
        A3 (fst (fst (snd (snd (snd (snd (snd (fst st2)))))))) (fst (snd (snd st2))) (snd (snd (snd st2)))))"

text \<open>The state of \<open>D1\<close> is (pk, seeds, honest coins, corrupted coins, g, result of stage 1); \<open>D2\<close>
  adds the challenge, the sealed orders and the result of stage 2.\<close>

lemma pcca_hgame:
  assumes h: "h < length hp"
  shows "K.pcca_game wr (D1 h A1) (D2 h b A2) (D3 h A3) = hgame h b wr A1 A2 A3"
proof -
  let ?p = "hp ! h" and ?j = "snd (hp ! h)"
  have p: "?p \<in> set hp" using h by simp
  have j: "?j \<in> set hm" and iN: "fst ?p < N" using p by (auto simp add: set_hp)
  have jC: "?j \<notin> C" and jn: "?j < n" using j by (simp_all add: set_hm)
  define TL where "TL = (\<lambda>s \<sigma> cH cC g z1 r k1. map_spmf (\<lambda>res. (?j, if wr then snd (encaps_det (K.kem_pk s) r) else k1) \<in> snd (rst res))
     (gtail (stp (gdj ?j) (lorc g \<sigma>))
        (slX b g (pkx h (K.kem_pk s) \<sigma>) cH cC ?p (fst (encaps_det (K.kem_pk s) r), if wr then snd (encaps_det (K.kem_pk s) r) else k1))
        (\<lambda>ch os bt X. rlg g (dkX \<sigma> (pkx h (K.kem_pk s) \<sigma>) cH cC ?p (fst (encaps_det (K.kem_pk s) r), if wr then snd (encaps_det (K.kem_pk s) r) else k1)
            (dansF s (fst (encaps_det (K.kem_pk s) r)) ?j bt) ch os) bt X)
        A2 A3 z1))"
  have P1: "K.pcca_game wr (D1 h A1) (D2 h b A2) (D3 h A3)
      = bind_spmf seed_gen (\<lambda>s. bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
          bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g.
            bind_spmf (exec_gpv (stp (gdj ?j) (lorc g \<sigma>) True) (A1 (pkx h (K.kem_pk s) \<sigma>)) (C, {})) (\<lambda>z1.
              bind_spmf coin_gen (\<lambda>r. bind_spmf kem_key_gen (\<lambda>k1. TL s \<sigma> cH cC g z1 r k1))))))))"
    by (simp add: K.pcca_game_def D1_def D2_def D3_def TL_def gtail_def gfin_def dansF_def bind_spmf_assoc split_def
        map_bind_spmf o_def spmf.map_comp cong: if_cong)
  have P2: "bind_spmf (exec_gpv (stp (gdj ?j) (lorc g \<sigma>) True) (A1 (pkx h (K.kem_pk s) \<sigma>)) (C, {})) (\<lambda>z1.
              bind_spmf coin_gen (\<lambda>r. bind_spmf kem_key_gen (\<lambda>k1. TL s \<sigma> cH cC g z1 r k1)))
      = bind_spmf coin_gen (\<lambda>r. bind_spmf kem_key_gen (\<lambda>k1.
          bind_spmf (exec_gpv (stp (gdj ?j) (lorc g \<sigma>) True) (A1 (pkx h (K.kem_pk s) \<sigma>)) (C, {})) (\<lambda>z1. TL s \<sigma> cH cC g z1 r k1)))"
    for s \<sigma> cH cC g
    by (rule commute3g)
  have P3: "bind_spmf (exec_gpv (stp (gdj ?j) (lorc g \<sigma>) True) (A1 (pkx h (K.kem_pk s) \<sigma>)) (C, {})) (\<lambda>z1. TL s \<sigma> cH cC g z1 r k1)
      = hrun h b A1 A2 A3 g (\<sigma>(?j := s)) (cH(?p := r)) cC (if wr then ssf (\<sigma>(?j := s)) (cH(?p := r)) ?p else k1)"
    for s \<sigma> cH cC g r k1
  proof -
    let ?\<sigma>' = "\<sigma>(?j := s)" and ?cH' = "cH(?p := r)"
    let ?pk = "K.kem_pk s"
    let ?cst = "fst (encaps_det ?pk r)"
    let ?k = "if wr then snd (encaps_det ?pk r) else k1"
    let ?pks = "pkx h ?pk \<sigma>"
    have kk: "(if wr then ssf ?\<sigma>' ?cH' ?p else k1) = ?k" by (simp add: ssf_def)
    have f1: "?pks = (\<lambda>j'. K.kem_pk (?\<sigma>' j'))" by (auto simp add: pkx_def fun_eq_iff)
    have f2: "stp (gdj ?j) (lorc g \<sigma>) = stp (gdj ?j) (lorc g ?\<sigma>')"
      by (rule stp_lorc_cong) (auto simp add: gdj_def)
    have encp: "encf ch ?\<sigma>' ?cH' cC (fst ?p) ?j = encaps_det ?pk r" for ch
      using jC by (simp add: encf_def pkof_def)
    have encn: "encX ch ?pks cH cC i j' = encf ch ?\<sigma>' ?cH' cC i j'" if "(i, j') \<noteq> ?p" for ch i j'
      using that by (auto simp add: encX_def encf_def pkof_def f1)
    have enc1: "(if (i, j') = ?p then ?cst else fst (encX ch ?pks cH cC i j')) = fst (encf ch ?\<sigma>' ?cH' cC i j')" for ch i j'
    proof (cases "(i, j') = ?p")
      case True
      have ij: "hp ! h = (i, j')" using True by simp
      show ?thesis using encp[of ch] by (simp add: ij)
    next
      case False
      then show ?thesis by (simp add: encn)
    qed
    have enc2: "(if (i, j') = ?p then ?k else snd (encX ch ?pks cH cC i j')) = kX ?\<sigma>' ?cH' cC ?p ?k ch i j'" for ch i j'
      by (cases "(i, j') = ?p") (simp_all add: kX_def kR_def encn)
    have f3: "slX b g ?pks cH cC ?p (?cst, ?k) = slk b g ?\<sigma>' ?cH' cC (kX ?\<sigma>' ?cH' cC ?p ?k)"
    proof (intro ext)
      fix ch \<omega>s
      have a: "(\<lambda>i j'. if (i, j') = ?p then fst (?cst, ?k) else fst (encX ch ?pks cH cC i j')) = (\<lambda>i j'. fst (encf ch ?\<sigma>' ?cH' cC i j'))"
        by (intro ext) (unfold fst_conv enc1, rule refl)
      have b: "(\<lambda>i j' d. g j' (if (i, j') = ?p then snd (?cst, ?k) else snd (encX ch ?pks cH cC i j'), d))
          = (\<lambda>i j' d. g j' (kX ?\<sigma>' ?cH' cC ?p ?k ch i j', d))"
        by (intro ext) (unfold snd_conv enc2, rule refl)
      show "slX b g ?pks cH cC ?p (?cst, ?k) ch \<omega>s = slk b g ?\<sigma>' ?cH' cC (kX ?\<sigma>' ?cH' cC ?p ?k) ch \<omega>s"
        unfolding slX_def slk_def a b ..
    qed
    have f4: "rlg g (dkX \<sigma> ?pks cH cC ?p (?cst, ?k) (dansF s ?cst ?j bt) ch (slk b g ?\<sigma>' ?cH' cC (kX ?\<sigma>' ?cH' cC ?p ?k) ch \<omega>s)) bt X
        = rlg g (dk1 ?\<sigma>' (kX ?\<sigma>' ?cH' cC ?p ?k ch) (slk b g ?\<sigma>' ?cH' cC (kX ?\<sigma>' ?cH' cC ?p ?k) ch \<omega>s)) bt X" for ch \<omega>s bt X
    proof (rule rlg_cong, rule msg_cong)
      fix j' k' assume j': "j' \<in> set hm" and k': "k' < length bt"
      let ?os = "slk b g ?\<sigma>' ?cH' cC (kX ?\<sigma>' ?cH' cC ?p ?k) ch \<omega>s"
      let ?c = "B.ct (bt ! k') j'"
      have "dkX \<sigma> ?pks cH cC ?p (?cst, ?k) (dansF s ?cst ?j bt) ch ?os j' ?c = dk1 ?\<sigma>' (kX ?\<sigma>' ?cH' cC ?p ?k ch) ?os j' ?c"
      proof (cases "chal ?os j' ?c")
        case True
        have "dkX \<sigma> ?pks cH cC ?p (?cst, ?k) (dansF s ?cst ?j bt) ch ?os j' ?c
            = (if (fi ?os j' ?c, j') = ?p then ?k else snd (encX ch ?pks cH cC (fi ?os j' ?c) j'))"
          unfolding dkX_def if_P[OF True] snd_conv ..
        also have "\<dots> = kX ?\<sigma>' ?cH' cC ?p ?k ch (fi ?os j' ?c) j'" by (rule enc2)
        also have "\<dots> = dk1 ?\<sigma>' (kX ?\<sigma>' ?cH' cC ?p ?k ch) ?os j' ?c"
          unfolding dk1_def if_P[OF True] ..
        finally show ?thesis .
      next
        case False
        show ?thesis
        proof (cases "j' = ?j")
          case e: True
          have "B.ct (?os ! fst ?p) ?j = ?cst" using slk_ct[OF iN j, of b g ?\<sigma>' ?cH' cC "kX ?\<sigma>' ?cH' cC ?p ?k" ch \<omega>s] by simp
          then have "chal ?os ?j ?cst" unfolding chal_def using iN by blast
          then have ne: "?c \<noteq> ?cst" using False e by auto
          have mem: "?c \<in> set (map (\<lambda>od. B.ct od ?j) bt)" using k' e by (auto intro!: image_eqI[where x = "bt ! k'"])
          show ?thesis using False e ne mem by (simp add: dkX_def dk1_def dansF_def)
        next
          case ne: False
          then show ?thesis using False by (simp add: dkX_def dk1_def)
        qed
      qed
      then show "g j' (dkX \<sigma> ?pks cH cC ?p (?cst, ?k) (dansF s ?cst ?j bt) ch ?os j' ?c, B.odig (bt ! k'))
          = g j' (dk1 ?\<sigma>' (kX ?\<sigma>' ?cH' cC ?p ?k ch) ?os j' ?c, B.odig (bt ! k'))" by simp
    qed
    have "bind_spmf (exec_gpv (stp (gdj ?j) (lorc g \<sigma>) True) (A1 ?pks) (C, {})) (\<lambda>z1. TL s \<sigma> cH cC g z1 r k1)
        = map_spmf (\<lambda>res. (?j, ?k) \<in> snd (rst res)) (gbody (stp (gdj ?j) (lorc g \<sigma>)) (slX b g ?pks cH cC ?p (?cst, ?k))
            (\<lambda>ch os bt X. rlg g (dkX \<sigma> ?pks cH cC ?p (?cst, ?k) (dansF s ?cst ?j bt) ch os) bt X) A1 A2 A3 ?pks)"
      by (simp add: TL_def gbody_def map_bind_spmf o_def)
    also have "\<dots> = map_spmf (\<lambda>res. (?j, ?k) \<in> snd (rst res)) (gbody (stp (gdj ?j) (lorc g ?\<sigma>')) (slk b g ?\<sigma>' ?cH' cC (kX ?\<sigma>' ?cH' cC ?p ?k))
            (\<lambda>ch os bt X. rlg g (dkX \<sigma> ?pks cH cC ?p (?cst, ?k) (dansF s ?cst ?j bt) ch os) bt X) A1 A2 A3 (\<lambda>j'. K.kem_pk (?\<sigma>' j')))"
      unfolding f2 f3 by (simp only: f1)
    also have "\<dots> = map_spmf (\<lambda>res. (?j, ?k) \<in> snd (rst res)) (gbody (stp (gdj ?j) (lorc g ?\<sigma>')) (slk b g ?\<sigma>' ?cH' cC (kX ?\<sigma>' ?cH' cC ?p ?k))
            (\<lambda>ch os bt X. rlg g (dk1 ?\<sigma>' (kX ?\<sigma>' ?cH' cC ?p ?k ch) os) bt X) A1 A2 A3 (\<lambda>j'. K.kem_pk (?\<sigma>' j')))"
      by (rule arg_cong[where f = "map_spmf (\<lambda>res. (?j, ?k) \<in> snd (rst res))"], rule gbody_cong_rl) (rule f4)
    also have "\<dots> = hrun h b A1 A2 A3 g ?\<sigma>' ?cH' cC (if wr then ssf ?\<sigma>' ?cH' ?p else k1)"
      unfolding kk by (simp add: hrun_def wbody_def)
    finally show ?thesis .
  qed
  show ?thesis unfolding P1 hgame_def by (simp only: P2 P3)
qed

section \<open>Summed release against late corruption, up to the random-key term\<close>

text \<open>The term of one honest pair for challenge bit b: the advantage of the adversary above in
  the single-key game, and the probability that it outputs True when the challenge key is
  independent of the ciphertext.\<close>

definition hterm where
  "hterm h b A1 A2 A3 = K.pcca_adv (D1 h A1) (D2 h b A2) (D3 h A3) + spmf (K.pcca_game False (D1 h A1) (D2 h b A2) (D3 h A3)) True"

lemma hit_le:
  assumes h: "h < length hp"
  shows "spmf (map_spmf (hitE (hp ! h)) (g1 b A1 A2 A3)) True \<le> hterm h b A1 A2 A3"
proof -
  have "spmf (map_spmf (hitE (hp ! h)) (g1 b A1 A2 A3)) True = spmf (K.pcca_game True (D1 h A1) (D2 h b A2) (D3 h A3)) True"
    by (simp only: hit_hgame[OF h] pcca_hgame[OF h])
  then show ?thesis unfolding hterm_def K.pcca_adv_def by linarith
qed

theorem lro_secure_hterm:
  "lro_adv A1 A2 A3 \<le> 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + cr_adv digest (lroR True A1 A2 A3) + cr_adv digest (lroR False A1 A2 A3)
     + (\<Sum>h<length hp. hterm h True A1 A2 A3) + (\<Sum>h<length hp. hterm h False A1 A2 A3)"
proof -
  have bd: "spmf (map_spmf (\<lambda>z. \<not> okE z) (g1 b A1 A2 A3)) True
      \<le> coll_prob + cr_adv digest (lroR b A1 A2 A3) + (\<Sum>h<length hp. hterm h b A1 A2 A3)" for b
  proof -
    have "(\<Sum>h<length hp. spmf (map_spmf (hitE (hp ! h)) (g1 b A1 A2 A3)) True) \<le> (\<Sum>h<length hp. hterm h b A1 A2 A3)"
      by (rule sum_mono) (simp add: hit_le)
    then show ?thesis using bad_union[of b A1 A2 A3] bad_coll[of b A1 A2 A3] bad_cr[of b A1 A2 A3] by linarith
  qed
  show ?thesis
    using lro_until_bad[of A1 A2 A3] bd[of True] bd[of False] fail_prob_bound coll_prob_bound by linarith
qed

end

end
