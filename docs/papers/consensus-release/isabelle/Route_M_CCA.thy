theory Route_M_CCA
  imports Route_M
begin

text \<open>
  The multi-user game \<open>mcca_game\<close> of theory Route_M from single-key IND-CCA, by a hybrid over
  the honest encapsulations. The single-key game \<open>pcca_game\<close>: a key pair from a fresh seed,
  one real-or-random challenge, then one list of decapsulation queries asked together, refused
  on the challenge ciphertext. No query before the challenge and no second round. This is the
  parallel chosen-ciphertext attack (not CCA1, which has its queries before the challenge);
  any IND-CCA adversary bound covers it.
\<close>

context Primitives.kem
begin

definition pcca_game :: "bool \<Rightarrow> ('pk \<Rightarrow> 'a spmf) \<Rightarrow> ('a \<Rightarrow> 'kc \<times> 'k \<Rightarrow> ('kc list \<times> 'b) spmf)
    \<Rightarrow> ('b \<Rightarrow> ('kc \<Rightarrow> 'k option) \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "pcca_game b D1 D2 D3 = do {
     \<sigma> \<leftarrow> seed_gen;
     a \<leftarrow> D1 (kem_pk \<sigma>);
     r \<leftarrow> coin_gen;
     k1 \<leftarrow> kem_key_gen;
     (qs, a') \<leftarrow> D2 a (fst (encaps_det (kem_pk \<sigma>) r), if b then snd (encaps_det (kem_pk \<sigma>) r) else k1);
     D3 a' (\<lambda>c. if c \<in> set qs \<and> c \<noteq> fst (encaps_det (kem_pk \<sigma>) r) then Some (decaps (kem_sk \<sigma>) c) else None)
   }"

definition pcca_adv where
  "pcca_adv D1 D2 D3 = \<bar>spmf (pcca_game True D1 D2 D3) True - spmf (pcca_game False D1 D2 D3) True\<bar>"

end

context route_m
begin

section \<open>The hybrids\<close>

text \<open>\<open>\<beta> p\<close> says whether the challenge at position p carries the encapsulated secret. In hybrid h
  the first h positions of \<open>hp\<close> carry independent keys.\<close>

definition chlg where
  "chlg \<beta> \<sigma> cH kr = (\<lambda>p. (fst (encaps_det (K.kem_pk (\<sigma> (snd p))) (cH p)),
     if \<beta> p then snd (encaps_det (K.kem_pk (\<sigma> (snd p))) (cH p)) else kr p))"

definition hyb where
  "hyb \<beta> B1 B2 B3 = do {
     \<sigma> \<leftarrow> sampf (\<lambda>_. seed_gen) hm;
     bind_spmf (B1 (\<lambda>j. K.kem_pk (\<sigma> j))) (\<lambda>a. do {
       cH \<leftarrow> sampf (\<lambda>_. coin_gen) hp;
       kr \<leftarrow> sampf (\<lambda>_. kem_key_gen) hp;
       (qs, a') \<leftarrow> (B2 a (chlg \<beta> \<sigma> cH kr) :: _ spmf);
       (B3 a' (ansf \<sigma> (chlg \<beta> \<sigma> cH kr) qs) :: bool spmf) })
   }"

definition bh :: "nat \<Rightarrow> nat \<times> nat \<Rightarrow> bool" where
  "bh h p \<longleftrightarrow> p \<notin> set (take h hp)"

lemma chlf_chlg: "chlf b \<sigma> cH kr = chlg (\<lambda>p. b \<or> p \<notin> set hp) \<sigma> cH kr"
  by (simp add: chlf_def chlg_def)

lemma bh_0: "bh 0 = (\<lambda>p. True)"
  by (simp add: bh_def fun_eq_iff)

lemma bh_len: "bh (length hp) = (\<lambda>p. p \<notin> set hp)"
  by (simp add: bh_def fun_eq_iff)

lemma distinct_hp: "distinct hp"
proof -
  have "hp = List.product [0..<N] hm" by (simp add: hp_def product_concat_map)
  moreover have "distinct hm" by (simp add: hm_def)
  ultimately show ?thesis by (simp add: distinct_product)
qed

lemma bh_Suc: "h < length hp \<Longrightarrow> bh (Suc h) p \<longleftrightarrow> bh h p \<and> p \<noteq> hp ! h"
  by (auto simp add: bh_def take_Suc_conv_app_nth)

lemma bh_at:
  assumes h: "h < length hp"
  shows "bh h (hp ! h)"
proof -
  have "hp ! h \<notin> set (take h hp)"
  proof
    assume "hp ! h \<in> set (take h hp)"
    then obtain i where i: "i < h" "i < length hp" "hp ! i = hp ! h" by (auto simp add: in_set_conv_nth)
    then show False using nth_eq_iff_index_eq[OF distinct_hp i(2) h] by simp
  qed
  then show ?thesis by (simp add: bh_def)
qed

section \<open>The reduction for one position\<close>

text \<open>It holds every honest member's seed except that of the member at position h, whose public
  key is the challenger's. The challenge goes to position h; the other positions it makes
  itself. Decapsulations for that member go to the oracle.\<close>

definition pkx :: "nat \<Rightarrow> 'pk \<Rightarrow> (nat \<Rightarrow> 'seed) \<Rightarrow> nat \<Rightarrow> 'pk" where
  "pkx h pk \<sigma> = (\<lambda>j. if j = snd (hp ! h) then pk else K.kem_pk (\<sigma> j))"

definition chlx where
  "chlx h pk \<sigma> cH kr ck = (\<lambda>p. if p = hp ! h then ck else
     (fst (encaps_det (pkx h pk \<sigma> (snd p)) (cH p)),
      if bh h p then snd (encaps_det (pkx h pk \<sigma> (snd p)) (cH p)) else kr p))"

definition ansx where
  "ansx h \<sigma> chl qs dans = (\<lambda>q. if q \<in> set qs \<and> fst q \<in> set hm \<and> (\<forall>i<N. snd q \<noteq> fst (chl (i, fst q)))
     then (if fst q = snd (hp ! h) then dans (snd q) else Some (decaps (K.kem_sk (\<sigma> (fst q))) (snd q)))
     else None)"

definition E1 where
  "E1 h B1 = (\<lambda>pk. do {
     \<sigma> \<leftarrow> sampf (\<lambda>_. seed_gen) hm;
     bind_spmf (B1 (pkx h pk \<sigma>)) (\<lambda>a. return_spmf (pk, \<sigma>, a))
   })"

definition E2 where
  "E2 h B2 = (\<lambda>(pk, \<sigma>, a) ck. do {
     cH \<leftarrow> sampf (\<lambda>_. coin_gen) hp;
     kr \<leftarrow> sampf (\<lambda>_. kem_key_gen) hp;
     (qs, a') \<leftarrow> (B2 a (chlx h pk \<sigma> cH kr ck) :: _ spmf);
     return_spmf (map snd (filter (\<lambda>q. fst q = snd (hp ! h)) qs), (\<sigma>, chlx h pk \<sigma> cH kr ck, qs, a'))
   })"

definition E3 where
  "E3 h B3 = (\<lambda>(\<sigma>, chl, qs, a') dans. B3 a' (ansx h \<sigma> chl qs dans))"

lemma hyb_step:
  assumes h: "h < length hp"
  shows "hyb (\<lambda>p. if b then bh h p else bh (Suc h) p) B1 B2 B3 = K.pcca_game b (E1 h B1) (E2 h B2) (E3 h B3)"
proof -
  let ?p = "hp ! h" and ?j = "snd (hp ! h)"
  let ?\<beta> = "\<lambda>p. if b then bh h p else bh (Suc h) p"
  have p: "?p \<in> set hp" using h by simp
  have j: "?j \<in> set hm" and iN: "fst ?p < N" using p by (auto simp add: set_hp)
  define W where "W = (\<lambda>\<sigma> a cH kr. bind_spmf (B2 a (chlg ?\<beta> \<sigma> cH kr)) (\<lambda>(qs, a'). B3 a' (ansf \<sigma> (chlg ?\<beta> \<sigma> cH kr) qs)))"
  define V where "V = (\<lambda>s \<sigma> a r k1 cH kr.
     bind_spmf (B2 a (chlx h (K.kem_pk s) \<sigma> cH kr (fst (encaps_det (K.kem_pk s) r), if b then snd (encaps_det (K.kem_pk s) r) else k1)))
       (\<lambda>(qs, a'). B3 a' (ansx h \<sigma> (chlx h (K.kem_pk s) \<sigma> cH kr (fst (encaps_det (K.kem_pk s) r), if b then snd (encaps_det (K.kem_pk s) r) else k1)) qs
          (\<lambda>c. if c \<in> set (map snd (filter (\<lambda>q. fst q = ?j) qs)) \<and> c \<noteq> fst (encaps_det (K.kem_pk s) r)
             then Some (decaps (K.kem_sk s) c) else None))))"
  have pk: "(\<lambda>j'. K.kem_pk ((\<sigma>(?j := s)) j')) = pkx h (K.kem_pk s) \<sigma>" for \<sigma> s
    by (auto simp add: pkx_def fun_eq_iff)
  have chl: "chlg ?\<beta> (\<sigma>(?j := s)) (cH(?p := r)) (kr(?p := k1))
      = chlx h (K.kem_pk s) \<sigma> cH kr (fst (encaps_det (K.kem_pk s) r), if b then snd (encaps_det (K.kem_pk s) r) else k1)"
    for \<sigma> s cH r kr k1
  proof
    fix q
    show "chlg ?\<beta> (\<sigma>(?j := s)) (cH(?p := r)) (kr(?p := k1)) q
        = chlx h (K.kem_pk s) \<sigma> cH kr (fst (encaps_det (K.kem_pk s) r), if b then snd (encaps_det (K.kem_pk s) r) else k1) q"
    proof (cases "q = ?p")
      case True
      have "bh h ?p" "\<not> bh (Suc h) ?p" using bh_at[OF h] bh_Suc[OF h, of ?p] by simp_all
      then show ?thesis using True by (simp add: chlg_def chlx_def)
    next
      case False
      have "bh (Suc h) q = bh h q" using bh_Suc[OF h, of q] False by simp
      then show ?thesis using False by (simp add: chlg_def chlx_def pkx_def)
    qed
  qed
  have ans: "ansf (\<sigma>(?j := s)) CHL qs = ansx h \<sigma> CHL qs
      (\<lambda>c. if c \<in> set (map snd (filter (\<lambda>q. fst q = ?j) qs)) \<and> c \<noteq> cstar then Some (decaps (K.kem_sk s) c) else None)"
    if CHL: "fst (CHL ?p) = cstar" for \<sigma> s CHL qs cstar
  proof
    fix q
    show "ansf (\<sigma>(?j := s)) CHL qs q = ansx h \<sigma> CHL qs
      (\<lambda>c. if c \<in> set (map snd (filter (\<lambda>q. fst q = ?j) qs)) \<and> c \<noteq> cstar then Some (decaps (K.kem_sk s) c) else None) q"
    proof (cases "q \<in> set qs \<and> fst q \<in> set hm \<and> (\<forall>i<N. snd q \<noteq> fst (CHL (i, fst q)))")
      case True
      show ?thesis
      proof (cases "fst q = ?j")
        case eq: True
        have "(fst ?p, fst q) = ?p" using eq by simp
        moreover have "snd q \<noteq> fst (CHL (fst ?p, fst q))" using True iN by blast
        ultimately have ne: "snd q \<noteq> cstar" using CHL by simp
        have "q \<in> set (filter (\<lambda>q. fst q = ?j) qs)" using True eq by simp
        then have mem: "snd q \<in> set (map snd (filter (\<lambda>q. fst q = ?j) qs))" by force
        have l: "ansf (\<sigma>(?j := s)) CHL qs q = Some (decaps (K.kem_sk s) (snd q))"
          using True eq by (simp add: ansf_def)
        have r: "ansx h \<sigma> CHL qs
            (\<lambda>c. if c \<in> set (map snd (filter (\<lambda>q. fst q = ?j) qs)) \<and> c \<noteq> cstar then Some (decaps (K.kem_sk s) c) else None) q
            = Some (decaps (K.kem_sk s) (snd q))"
          unfolding ansx_def using True eq ne mem by simp
        show ?thesis unfolding l r by (rule refl)
      next
        case False
        then show ?thesis using True by (simp add: ansf_def ansx_def)
      qed
    next
      case False
      then show ?thesis by (auto simp add: ansf_def ansx_def)
    qed
  qed
  have ansc: "ansf (\<sigma>(?j := s)) (chlx h pk \<sigma>' cH kr (cstar, kb)) qs = ansx h \<sigma> (chlx h pk \<sigma>' cH kr (cstar, kb)) qs
      (\<lambda>c. if c \<in> set (map snd (filter (\<lambda>q. fst q = ?j) qs)) \<and> c \<noteq> cstar then Some (decaps (K.kem_sk s) c) else None)"
    for \<sigma> s pk \<sigma>' cH kr qs cstar kb
    by (rule ans) (simp add: chlx_def)
  have WV: "W (\<sigma>(?j := s)) a (cH(?p := r)) (kr(?p := k1)) = V s \<sigma> a r k1 cH kr" for \<sigma> s a cH r kr k1
    unfolding W_def V_def chl ansc by (rule refl)
  have up2: "bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. F cH kr))
      = bind_spmf coin_gen (\<lambda>r. bind_spmf kem_key_gen (\<lambda>k1. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
          bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. F (cH(?p := r)) (kr(?p := k1))))))"
    for F :: "(nat \<times> nat \<Rightarrow> 'coin) \<Rightarrow> (nat \<times> nat \<Rightarrow> 'k) \<Rightarrow> bool spmf"
  proof -
    have "bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. F cH kr))
        = bind_spmf coin_gen (\<lambda>r. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
            bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. F (cH(?p := r)) kr)))"
      by (rule sampf_update_bind[where f = "\<lambda>_. coin_gen" and j = "hp ! h", OF ll_coin p])
    also have "\<dots> = bind_spmf coin_gen (\<lambda>r. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
            bind_spmf kem_key_gen (\<lambda>k1. bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. F (cH(?p := r)) (kr(?p := k1))))))"
      by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl],
          rule sampf_update_bind[where f = "\<lambda>_. kem_key_gen" and j = "hp ! h", OF ll_key p])
    also have "\<dots> = bind_spmf coin_gen (\<lambda>r. bind_spmf kem_key_gen (\<lambda>k1. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
            bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. F (cH(?p := r)) (kr(?p := k1))))))"
      by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
    finally show ?thesis .
  qed
  have inner: "bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. W (\<sigma>(?j := s)) a cH kr))
      = bind_spmf coin_gen (\<lambda>r. bind_spmf kem_key_gen (\<lambda>k1. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
          bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. V s \<sigma> a r k1 cH kr))))" for \<sigma> s a
    unfolding WV[symmetric] by (rule up2)
  have "hyb ?\<beta> B1 B2 B3 = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (B1 (\<lambda>j'. K.kem_pk (\<sigma> j'))) (\<lambda>a.
      bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. W \<sigma> a cH kr))))"
    by (simp add: hyb_def W_def)
  also have "\<dots> = bind_spmf seed_gen (\<lambda>s. bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>.
      bind_spmf (B1 (\<lambda>j'. K.kem_pk ((\<sigma>(?j := s)) j'))) (\<lambda>a.
      bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. W (\<sigma>(?j := s)) a cH kr)))))"
    by (rule sampf_update_bind[where f = "\<lambda>_. seed_gen" and j = "snd (hp ! h)", OF ll_seed j])
  also have "\<dots> = bind_spmf seed_gen (\<lambda>s. bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>.
      bind_spmf (B1 (pkx h (K.kem_pk s) \<sigma>)) (\<lambda>a.
      bind_spmf coin_gen (\<lambda>r. bind_spmf kem_key_gen (\<lambda>k1. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
          bind_spmf (sampf (\<lambda>_. kem_key_gen) hp) (\<lambda>kr. V s \<sigma> a r k1 cH kr)))))))"
    unfolding pk inner by (rule refl)
  also have "\<dots> = K.pcca_game b (E1 h B1) (E2 h B2) (E3 h B3)"
    by (simp add: K.pcca_game_def E1_def E2_def E3_def V_def bind_spmf_assoc split_def cong: if_cong)
  finally show ?thesis .
qed

section \<open>The sum over the positions\<close>

lemma hyb_chain:
  "m \<le> length hp \<Longrightarrow> \<bar>spmf (hyb (bh 0) B1 B2 B3) True - spmf (hyb (bh m) B1 B2 B3) True\<bar>
     \<le> (\<Sum>h<m. K.pcca_adv (E1 h B1) (E2 h B2) (E3 h B3))"
proof (induction m)
  case 0
  show ?case by simp
next
  case (Suc m)
  then have m: "m < length hp" by simp
  have t: "hyb (bh m) B1 B2 B3 = K.pcca_game True (E1 m B1) (E2 m B2) (E3 m B3)"
    using hyb_step[OF m, where b = True and ?B1.0 = B1 and ?B2.0 = B2 and ?B3.0 = B3] by simp
  have f: "hyb (bh (Suc m)) B1 B2 B3 = K.pcca_game False (E1 m B1) (E2 m B2) (E3 m B3)"
    using hyb_step[OF m, where b = False and ?B1.0 = B1 and ?B2.0 = B2 and ?B3.0 = B3] by simp
  have IH: "\<bar>spmf (hyb (bh 0) B1 B2 B3) True - spmf (hyb (bh m) B1 B2 B3) True\<bar>
      \<le> (\<Sum>h<m. K.pcca_adv (E1 h B1) (E2 h B2) (E3 h B3))"
    using Suc.IH m by simp
  have s: "\<bar>spmf (hyb (bh m) B1 B2 B3) True - spmf (hyb (bh (Suc m)) B1 B2 B3) True\<bar>
      = K.pcca_adv (E1 m B1) (E2 m B2) (E3 m B3)"
    by (simp only: K.pcca_adv_def t f)
  show ?case unfolding sum.lessThan_Suc using IH s by linarith
qed

text \<open>The multi-user advantage is at most the sum, over the honest encapsulations, of
  single-key IND-CCA advantages.\<close>

theorem mcca_le_pcca:
  "mcca_adv B1 B2 B3 \<le> (\<Sum>h<length hp. K.pcca_adv (E1 h B1) (E2 h B2) (E3 h B3))"
proof -
  have T: "mcca_game True B1 B2 B3 = hyb (bh 0) B1 B2 B3"
    by (simp add: mcca_game_def hyb_def chlf_chlg bh_0)
  have F: "mcca_game False B1 B2 B3 = hyb (bh (length hp)) B1 B2 B3"
    by (simp add: mcca_game_def hyb_def chlf_chlg bh_len)
  show ?thesis unfolding mcca_adv_def T F by (rule hyb_chain) simp
qed

section \<open>Route M under single-key IND-CCA\<close>

text \<open>
  The batch release reveals only the sum. For the adversary of theory Route_M (honest keys
  seen, vectors and corrupted keys chosen, the batch chosen after seeing the honest orders,
  every honest member's sum seen): the advantage is at most, for each challenge bit, one
  single-key IND-CCA advantage per honest encapsulation, one advantage against the pad
  generator as a two-query PRF and one collision of the order digest; plus the two KEM
  probabilities per honest encapsulation (a decapsulation failure) and per pair of them to one
  member (equal ciphertexts).
\<close>

theorem route_m_ind_cca:
  "rm_adv A1 A2 A3 \<le> 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + (\<Sum>h<length hp. K.pcca_adv (E1 h A1) (E2 h (rB2 True A2)) (E3 h (rB3 A3)))
     + (\<Sum>h<length hp. K.pcca_adv (E1 h A1) (E2 h (rB2 False A2)) (E3 h (rB3 A3)))
     + prf_adv (rD1 True A1) (rD2 True A2) (rD3 A3) + prf_adv (rD1 False A1) (rD2 False A2) (rD3 A3)
     + cr_adv digest (rR3 True A1 A2) + cr_adv digest (rR3 False A1 A2)"
proof -
  have a: "mcca_adv A1 (rB2 True A2) (rB3 A3) \<le> (\<Sum>h<length hp. K.pcca_adv (E1 h A1) (E2 h (rB2 True A2)) (E3 h (rB3 A3)))"
    by (rule mcca_le_pcca)
  have b: "mcca_adv A1 (rB2 False A2) (rB3 A3) \<le> (\<Sum>h<length hp. K.pcca_adv (E1 h A1) (E2 h (rB2 False A2)) (E3 h (rB3 A3)))"
    by (rule mcca_le_pcca)
  have c: "rm_adv A1 A2 A3 \<le> 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + mcca_adv A1 (rB2 True A2) (rB3 A3) + mcca_adv A1 (rB2 False A2) (rB3 A3)
     + prf_adv (rD1 True A1) (rD2 True A2) (rD3 A3) + prf_adv (rD1 False A1) (rD2 False A2) (rD3 A3)
     + cr_adv digest (rR3 True A1 A2) + cr_adv digest (rR3 False A1 A2)"
    by (rule route_m_secure_kem)
  show ?thesis using a b c by linarith
qed

lemma length_hp: "length hp = N * (n - card C)"
proof -
  have d: "distinct hm" by (simp add: hm_def)
  have s: "set hm = {..<n} - C" by (auto simp add: set_hm)
  have "length hm = card ({..<n} - C)" using distinct_card[OF d] s by simp
  also have "\<dots> = n - card C" using C_sub by (simp add: card_Diff_subset finite_subset[OF C_sub])
  finally have "length hm = n - card C" .
  moreover have "length hp = N * length hm" by (simp add: hp_def length_concat o_def sum_list_triv)
  ultimately show ?thesis by simp
qed

end

end
