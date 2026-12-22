theory Recipient_CCA
  imports Modes Leaf_Hiding
begin

text \<open>
  Release to a recipient (pqtr-sched, src/envelope.rs, \<open>encrypt_to\<close> and \<open>decrypt_as\<close>) against an
  adversary that also has the recipient decrypt ciphertexts of its choice.

  The recipient's key is long-lived. \<open>decrypt_as\<close> takes any ciphertext: it decapsulates the
  recipient ciphertext c with the recipient's key, derives the body key from the message key
  and digest x and that secret, and opens the body. Whatever the caller does with the result
  (the plaintext, or which error) is outside the library, so here the adversary gets the whole
  result, for every query, before and after the challenge, except for the challenge itself.
  A query is (x, aad, c, body): x is free, although in the code it is fixed by the wraps and
  the releases; that only gives the adversary more.

  Theorem \<open>recipient_secrecy\<close> of theory Modes is the same statement without the oracle, under
  IND-CPA. With the oracle the assumptions are IND-CCA of the KEM, \<open>combine\<close> keyed by the KEM
  secret as a pseudorandom function, one-time IND-CCA of the body, and the probability of a
  decapsulation failure.

  A mixer of a cascade (src/mint.rs, \<open>Mixer::peel\<close>) is the same construction with x the KEM
  ciphertext and a fixed aad, and its key opens one batch; an adversary against it is an
  adversary here that asks all its queries at once.
\<close>

section \<open>Deterministic oracles and one-query converters\<close>

definition detO :: "('q \<Rightarrow> 'r) \<Rightarrow> 's \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf" where
  "detO f s q = return_spmf (f q, s)"

lemma det_state:
  fixes s :: 's and s' :: 't
  shows "map_spmf fst (exec_gpv (detO f) A s) = map_spmf fst (exec_gpv (detO f) A s')"
proof -
  have "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> True) (exec_gpv (detO f) A s) (exec_gpv (detO f) A s')"
    by (rule exec_gpv_oracle_bisim'[where X = "\<lambda>_ _. True"]) (simp_all add: detO_def)
  then have "rel_spmf (=) (map_spmf fst (exec_gpv (detO f) A s)) (map_spmf fst (exec_gpv (detO f) A s'))"
    unfolding spmf_rel_map by (rule rel_spmf_mono) auto
  then show ?thesis by (simp add: spmf_rel_eq)
qed

text \<open>A converter answers a query itself (Inl), or asks one query and maps the answer (Inr).\<close>

definition cnv :: "('q \<Rightarrow> 'r + 'q2 \<times> ('r2 \<Rightarrow> 'r)) \<Rightarrow> unit \<Rightarrow> 'q \<Rightarrow> ('r \<times> unit, 'q2, 'r2) gpv" where
  "cnv cq s q = (case cq q of Inl v \<Rightarrow> Done (v, s) | Inr qh \<Rightarrow> Pause (fst qh) (\<lambda>r. Done (snd qh r, s)))"

definition ans :: "('q \<Rightarrow> 'r + 'q2 \<times> ('r2 \<Rightarrow> 'r)) \<Rightarrow> ('q2 \<Rightarrow> 'r2) \<Rightarrow> 'q \<Rightarrow> 'r" where
  "ans cq g q = (case cq q of Inl v \<Rightarrow> v | Inr qh \<Rightarrow> snd qh (g (fst qh)))"

definition via :: "('q \<Rightarrow> 'r + 'q2 \<times> ('r2 \<Rightarrow> 'r)) \<Rightarrow> ('a, 'q, 'r) gpv \<Rightarrow> ('a, 'q2, 'r2) gpv" where
  "via cq A = map_gpv fst id (inline (cnv cq) A ())"

lemma exec_via:
  "map_spmf fst (exec_gpv (detO g) (via cq A) (u :: unit)) = map_spmf fst (exec_gpv (detO (ans cq g)) A ())"
proof -
  have o: "(\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv (detO g) (cnv cq s' y) s)) = detO (ans cq g)"
    by (auto simp add: fun_eq_iff detO_def cnv_def ans_def split: sum.split)
  have "map_spmf fst (exec_gpv (detO g) (via cq A) u) = map_spmf fst (exec_gpv (detO (ans cq g)) A ((), u))"
    unfolding via_def exec_gpv_map_gpv_id exec_gpv_inline o by (simp add: spmf.map_comp o_def split_def)
  also have "\<dots> = map_spmf fst (exec_gpv (detO (ans cq g)) A ())" by (rule det_state)
  finally show ?thesis .
qed

section \<open>IND-CCA of the KEM\<close>

text \<open>Key pair from a fresh seed; decapsulation queries before the challenge; one challenge with
  fresh coins, its key real or random; decapsulation queries after it, refused on the challenge
  ciphertext.\<close>

context kem
begin

definition cca_game :: "bool \<Rightarrow> ('pk \<Rightarrow> ('s, 'kc, 'k) gpv) \<Rightarrow> ('s \<Rightarrow> 'kc \<Rightarrow> 'k \<Rightarrow> (bool, 'kc, 'k option) gpv) \<Rightarrow> bool spmf" where
  "cca_game b \<B>1 \<B>2 = bind_spmf seed_gen (\<lambda>\<sigma>.
     bind_spmf (map_spmf fst (exec_gpv (detO (decaps (kem_sk \<sigma>))) (\<B>1 (kem_pk \<sigma>)) ())) (\<lambda>s.
     bind_spmf coin_gen (\<lambda>r.
     bind_spmf kem_key_gen (\<lambda>k1.
       map_spmf fst (exec_gpv
         (detO (\<lambda>c. if c = fst (encaps_det (kem_pk \<sigma>) r) then None else Some (decaps (kem_sk \<sigma>) c)))
         (\<B>2 s (fst (encaps_det (kem_pk \<sigma>) r)) (if b then snd (encaps_det (kem_pk \<sigma>) r) else k1)) ())))))"

definition cca_adv where
  "cca_adv \<B>1 \<B>2 = \<bar>spmf (cca_game True \<B>1 \<B>2) True - spmf (cca_game False \<B>1 \<B>2) True\<bar>"

text \<open>The probability that a fresh key pair does not decapsulate a fresh encapsulation to it.\<close>

definition fail_prob :: real where
  "fail_prob = spmf (bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf coin_gen (\<lambda>r. return_spmf (fails \<sigma> r)))) True"

end

section \<open>The recipient with a decryption oracle\<close>

locale recipient_cca =
  recipient seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen combine aead_enc bk_gen valid_msgs
  for seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and combine :: "'x::finite \<Rightarrow> 'k \<Rightarrow> 'bk::finite"
    and aead_enc :: "'bk \<Rightarrow> 'aad \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
  +
  fixes aead_dec :: "'bk \<Rightarrow> 'aad \<Rightarrow> 'body \<Rightarrow> 'res"
  assumes bk_uniform: "bk_gen = spmf_of_set UNIV"
begin

text \<open>What \<open>decrypt_as\<close> returns for the query (x, aad, c, body).\<close>

definition dec :: "'sk \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body \<Rightarrow> 'res" where
  "dec sk q = aead_dec (combine (fst q) (decaps sk (fst (snd (snd q))))) (fst (snd q)) (snd (snd (snd q)))"

text \<open>The same with the body-key function kf in place of the recipient's secret at the
  ciphertext c.\<close>

definition decK :: "'sk \<Rightarrow> 'kc \<Rightarrow> ('x \<Rightarrow> 'bk) \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body \<Rightarrow> 'res" where
  "decK sk c kf q = aead_dec (if fst (snd (snd q)) = c then kf (fst q) else combine (fst q) (decaps sk (fst (snd (snd q)))))
     (fst (snd q)) (snd (snd (snd q)))"

definition pco :: "'sk \<Rightarrow> 'kc \<Rightarrow> ('x \<Rightarrow> 'bk) \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body \<Rightarrow> 'res option" where
  "pco sk c kf qc q = (if q = qc then None else Some (decK sk c kf q))"

text \<open>
  The game. Stage 1 sees the recipient's public key and has the oracle. The sender encapsulates
  with fresh coins. Stage 2 sees the recipient ciphertext and names x, the associated data and
  two messages; it has no oracle, since in the code the recipient ciphertext and the body leave
  the sender together. Stage 3 sees the body and has the oracle, which refuses the challenge.
\<close>

definition pre where
  "pre \<A>1 \<A>2 = bind_spmf seed_gen (\<lambda>\<sigma>.
     bind_spmf (map_spmf fst (exec_gpv (detO (dec (K.kem_sk \<sigma>))) (\<A>1 (K.kem_pk \<sigma>)) ())) (\<lambda>s1.
     bind_spmf coin_gen (\<lambda>r.
     bind_spmf (\<A>2 s1 (fst (encaps_det (K.kem_pk \<sigma>) r))) (\<lambda>y. return_spmf (\<sigma>, r, y)))))"

definition fin0 where
  "fin0 b \<A>3 w = (case w of (\<sigma>, r, y) \<Rightarrow>
     if valid_msgs (fst (snd (snd (fst y)))) (snd (snd (snd (fst y)))) then
       map_spmf fst (exec_gpv
         (detO (\<lambda>q. if q = (fst (fst y), fst (snd (fst y)), fst (encaps_det (K.kem_pk \<sigma>) r),
               aead_enc (combine (fst (fst y)) (snd (encaps_det (K.kem_pk \<sigma>) r))) (fst (snd (fst y)))
                 (if b then fst (snd (snd (fst y))) else snd (snd (snd (fst y)))))
             then None else Some (dec (K.kem_sk \<sigma>) q)))
         (\<A>3 (snd y) (aead_enc (combine (fst (fst y)) (snd (encaps_det (K.kem_pk \<sigma>) r))) (fst (snd (fst y)))
                 (if b then fst (snd (snd (fst y))) else snd (snd (snd (fst y)))))) ())
     else return_pmf None)"

definition rcca_game where "rcca_game b \<A>1 \<A>2 \<A>3 = bind_spmf (pre \<A>1 \<A>2) (fin0 b \<A>3)"

definition rcca_adv where
  "rcca_adv \<A>1 \<A>2 \<A>3 = \<bar>spmf (rcca_game True \<A>1 \<A>2 \<A>3) True - spmf (rcca_game False \<A>1 \<A>2 \<A>3) True\<bar>"

text \<open>The last stage with the body-key function kf at the challenge ciphertext.\<close>

definition finK where
  "finK b \<A>3 kf w = (case w of (\<sigma>, r, y) \<Rightarrow>
     if valid_msgs (fst (snd (snd (fst y)))) (snd (snd (snd (fst y)))) then
       map_spmf fst (exec_gpv
         (detO (pco (K.kem_sk \<sigma>) (fst (encaps_det (K.kem_pk \<sigma>) r)) kf
            (fst (fst y), fst (snd (fst y)), fst (encaps_det (K.kem_pk \<sigma>) r),
               aead_enc (kf (fst (fst y))) (fst (snd (fst y))) (if b then fst (snd (snd (fst y))) else snd (snd (snd (fst y)))))))
         (\<A>3 (snd y) (aead_enc (kf (fst (fst y))) (fst (snd (fst y))) (if b then fst (snd (snd (fst y))) else snd (snd (snd (fst y)))))) ())
     else return_pmf None)"

definition hk where "hk b \<A>1 \<A>2 \<A>3 kfS = bind_spmf (pre \<A>1 \<A>2) (\<lambda>w. bind_spmf kfS (\<lambda>kf. finK b \<A>3 kf w))"

subsection \<open>The assumptions on \<open>combine\<close> and the body, as games\<close>

text \<open>\<open>combine\<close> keyed by a uniform KEM secret against a uniformly random function.\<close>

definition prf_game :: "bool \<Rightarrow> (bool, 'x, 'bk) gpv \<Rightarrow> bool spmf" where
  "prf_game b \<D> = (if b then bind_spmf kem_key_gen (\<lambda>k. map_spmf fst (exec_gpv (detO (\<lambda>x. combine x k)) \<D> ()))
     else bind_spmf (spmf_of_set UNIV) (\<lambda>F. map_spmf fst (exec_gpv (detO F) \<D> ())))"

definition prf_adv where "prf_adv \<D> = \<bar>spmf (prf_game True \<D>) True - spmf (prf_game False \<D>) True\<bar>"

text \<open>One-time IND-CCA of the body: one encryption under a fresh key, then decryption queries
  under that key, refused on the challenge.\<close>

definition dem_game :: "bool \<Rightarrow> (('aad \<times> 'msg \<times> 'msg) \<times> 's) spmf \<Rightarrow> ('s \<Rightarrow> 'body \<Rightarrow> (bool, 'aad \<times> 'body, 'res option) gpv) \<Rightarrow> bool spmf" where
  "dem_game b \<E>1 \<E>2 = bind_spmf \<E>1 (\<lambda>z. bind_spmf bk_gen (\<lambda>bk.
     if valid_msgs (fst (snd (fst z))) (snd (snd (fst z))) then
       map_spmf fst (exec_gpv
         (detO (\<lambda>q. if q = (fst (fst z), aead_enc bk (fst (fst z)) (if b then fst (snd (fst z)) else snd (snd (fst z))))
                    then None else Some (aead_dec bk (fst q) (snd q))))
         (\<E>2 (snd z) (aead_enc bk (fst (fst z)) (if b then fst (snd (fst z)) else snd (snd (fst z))))) ())
     else return_pmf None))"

definition dem_adv where "dem_adv \<E>1 \<E>2 = \<bar>spmf (dem_game True \<E>1 \<E>2) True - spmf (dem_game False \<E>1 \<E>2) True\<bar>"

subsection \<open>Decapsulation failure\<close>

lemma fin0_finK:
  assumes "\<not> K.fails \<sigma> r"
  shows "fin0 b \<A>3 (\<sigma>, r, y) = finK b \<A>3 (\<lambda>x. combine x (snd (encaps_det (K.kem_pk \<sigma>) r))) (\<sigma>, r, y)"
proof -
  have d: "decaps (K.kem_sk \<sigma>) (fst (encaps_det (K.kem_pk \<sigma>) r)) = snd (encaps_det (K.kem_pk \<sigma>) r)"
    using assms by (simp add: K.fails_def split_def)
  have e: "decK (K.kem_sk \<sigma>) (fst (encaps_det (K.kem_pk \<sigma>) r)) (\<lambda>x. combine x (snd (encaps_det (K.kem_pk \<sigma>) r))) q
      = dec (K.kem_sk \<sigma>) q" for q
    by (simp add: dec_def decK_def d)
  show ?thesis by (simp add: fin0_def finK_def pco_def[abs_def] e cong: if_cong)
qed

lemma drop_bind: "spmf (bind_spmf p (\<lambda>_. q)) x \<le> spmf q x"
  by (rule spmf_bind_le_const) simp_all

lemma hop_fail:
  "\<bar>spmf (rcca_game b \<A>1 \<A>2 \<A>3) True
     - spmf (bind_spmf (pre \<A>1 \<A>2) (\<lambda>w. finK b \<A>3 (\<lambda>x. combine x (snd (encaps_det (K.kem_pk (fst w)) (fst (snd w))))) w)) True\<bar>
   \<le> K.fail_prob"
proof -
  have "\<bar>spmf (rcca_game b \<A>1 \<A>2 \<A>3) True
     - spmf (bind_spmf (pre \<A>1 \<A>2) (\<lambda>w. finK b \<A>3 (\<lambda>x. combine x (snd (encaps_det (K.kem_pk (fst w)) (fst (snd w))))) w)) True\<bar>
     \<le> spmf (bind_spmf (pre \<A>1 \<A>2) (\<lambda>w. return_spmf (K.fails (fst w) (fst (snd w))))) True"
    unfolding rcca_game_def
  proof (rule abs_bind_le)
    fix w
    show "\<bar>spmf (fin0 b \<A>3 w) True - spmf (finK b \<A>3 (\<lambda>x. combine x (snd (encaps_det (K.kem_pk (fst w)) (fst (snd w))))) w) True\<bar>
        \<le> spmf (return_spmf (K.fails (fst w) (fst (snd w)))) True"
    proof (cases "K.fails (fst w) (fst (snd w))")
      case True
      have "\<bar>spmf X True - spmf Y True\<bar> \<le> 1" for X Y :: "bool spmf"
        using pmf_le_1[of X "Some True"] pmf_le_1[of Y "Some True"] pmf_nonneg[of X "Some True"] pmf_nonneg[of Y "Some True"]
        by linarith
      then show ?thesis using True by simp
    next
      case False
      obtain \<sigma> r y where w: "w = (\<sigma>, r, y)" by (cases w) auto
      show ?thesis using False fin0_finK[of \<sigma> r b \<A>3 y] by (simp add: w)
    qed
  qed
  also have "\<dots> \<le> K.fail_prob"
    unfolding pre_def K.fail_prob_def bind_spmf_assoc return_bind_spmf fst_conv snd_conv
    apply (rule spmf_bind_mono)
    apply (rule spmf_bind_le_const)
     apply (rule spmf_bind_mono)
     apply (rule drop_bind)
    apply simp
    done
  finally show ?thesis .
qed

subsection \<open>The reductions\<close>

text \<open>Against IND-CCA of the KEM: the recipient's decryptions through the decapsulation oracle,
  the challenge key in place of the recipient's secret at the challenge ciphertext.\<close>

definition cq1 :: "'x \<times> 'aad \<times> 'kc \<times> 'body \<Rightarrow> 'res + 'kc \<times> ('k \<Rightarrow> 'res)" where
  "cq1 q = Inr (fst (snd (snd q)), \<lambda>k. aead_dec (combine (fst q) k) (fst (snd q)) (snd (snd (snd q))))"

definition cq2 :: "'kc \<Rightarrow> 'k \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body \<Rightarrow> 'res option + 'kc \<times> ('k option \<Rightarrow> 'res option)" where
  "cq2 c k qc q = (if q = qc then Inl None
     else if fst (snd (snd q)) = c then Inl (Some (aead_dec (combine (fst q) k) (fst (snd q)) (snd (snd (snd q)))))
     else Inr (fst (snd (snd q)), \<lambda>r. Some (aead_dec (combine (fst q) (the r)) (fst (snd q)) (snd (snd (snd q))))))"

definition kB1 where "kB1 \<A>1 pk = via cq1 (\<A>1 pk)"

definition kB2 where
  "kB2 b \<A>2 \<A>3 s c k = bind_gpv (lift_spmf (\<A>2 s c)) (\<lambda>y.
     if valid_msgs (fst (snd (snd (fst y)))) (snd (snd (snd (fst y)))) then
       via (cq2 c k (fst (fst y), fst (snd (fst y)), c,
              aead_enc (combine (fst (fst y)) k) (fst (snd (fst y))) (if b then fst (snd (snd (fst y))) else snd (snd (snd (fst y))))))
         (\<A>3 (snd y) (aead_enc (combine (fst (fst y)) k) (fst (snd (fst y))) (if b then fst (snd (snd (fst y))) else snd (snd (snd (fst y))))))
     else Fail)"

lemma ans_cq1: "ans cq1 (decaps sk) = dec sk"
  by (rule ext) (simp add: ans_def cq1_def dec_def)

lemma ans_cq2:
  "ans (cq2 c k qc) (\<lambda>c'. if c' = c then None else Some (decaps sk c')) = pco sk c (\<lambda>x. combine x k) qc"
  by (rule ext) (simp add: ans_def cq2_def pco_def decK_def)

lemma exec_kB2:
  "map_spmf fst (exec_gpv (detO (\<lambda>c'. if c' = fst (encaps_det (K.kem_pk \<sigma>) r) then None else Some (decaps (K.kem_sk \<sigma>) c')))
       (kB2 b \<A>2 \<A>3 s (fst (encaps_det (K.kem_pk \<sigma>) r)) k) ())
   = bind_spmf (\<A>2 s (fst (encaps_det (K.kem_pk \<sigma>) r))) (\<lambda>y. finK b \<A>3 (\<lambda>x. combine x k) (\<sigma>, r, y))"
  unfolding kB2_def exec_gpv_bind_lift_spmf map_bind_spmf o_def
  by (rule bind_spmf_cong[OF refl]) (simp add: finK_def exec_via ans_cq2)

lemma cca_real:
  "K.cca_game True (kB1 \<A>1) (kB2 b \<A>2 \<A>3)
     = bind_spmf (pre \<A>1 \<A>2) (\<lambda>w. finK b \<A>3 (\<lambda>x. combine x (snd (encaps_det (K.kem_pk (fst w)) (fst (snd w))))) w)"
  unfolding K.cca_game_def kB1_def exec_via ans_cq1 pre_def bind_spmf_assoc return_bind_spmf fst_conv snd_conv if_True exec_kB2
  by (simp add: bind_spmf_const lossless_weight_spmfD[OF lossless_kem_key_gen])

lemma cca_ideal:
  "K.cca_game False (kB1 \<A>1) (kB2 b \<A>2 \<A>3) = hk b \<A>1 \<A>2 \<A>3 (map_spmf (\<lambda>k x. combine x k) kem_key_gen)"
  unfolding K.cca_game_def kB1_def exec_via ans_cq1 hk_def pre_def bind_spmf_assoc return_bind_spmf if_False exec_kB2 bind_map_spmf o_def
  by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule bind_commute_spmf)

text \<open>Against the pseudorandom function: the body keys at the challenge ciphertext come from
  the oracle.\<close>

definition cq3 :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body \<Rightarrow> 'res option + 'x \<times> ('bk \<Rightarrow> 'res option)" where
  "cq3 sk c qc q = (if q = qc then Inl None
     else if fst (snd (snd q)) = c then Inr (fst q, \<lambda>bk. Some (aead_dec bk (fst (snd q)) (snd (snd (snd q)))))
     else Inl (Some (dec sk q)))"

definition pD where
  "pD b \<A>1 \<A>2 \<A>3 = bind_gpv (lift_spmf (pre \<A>1 \<A>2)) (\<lambda>w.
     if valid_msgs (fst (snd (snd (fst (snd (snd w)))))) (snd (snd (snd (fst (snd (snd w)))))) then
       bind_gpv (Pause (fst (fst (snd (snd w)))) Done) (\<lambda>bk.
         via (cq3 (K.kem_sk (fst w)) (fst (encaps_det (K.kem_pk (fst w)) (fst (snd w))))
               (fst (fst (snd (snd w))), fst (snd (fst (snd (snd w)))), fst (encaps_det (K.kem_pk (fst w)) (fst (snd w))),
                aead_enc bk (fst (snd (fst (snd (snd w))))) (if b then fst (snd (snd (fst (snd (snd w))))) else snd (snd (snd (fst (snd (snd w))))))))
           (\<A>3 (snd (snd (snd w))) (aead_enc bk (fst (snd (fst (snd (snd w))))) (if b then fst (snd (snd (fst (snd (snd w))))) else snd (snd (snd (fst (snd (snd w)))))))))
     else Fail)"

lemma ans_cq3: "ans (cq3 sk c qc) kf = pco sk c kf qc"
  by (rule ext) (auto simp add: ans_def cq3_def pco_def decK_def dec_def)

lemma exec_pD:
  "map_spmf fst (exec_gpv (detO kf) (pD b \<A>1 \<A>2 \<A>3) ()) = bind_spmf (pre \<A>1 \<A>2) (\<lambda>w. finK b \<A>3 kf w)"
  unfolding pD_def exec_gpv_bind_lift_spmf map_bind_spmf o_def
  by (rule bind_spmf_cong[OF refl])
     (simp add: finK_def split_def exec_gpv_bind detO_def map_bind_spmf o_def exec_via ans_cq3)

lemma prf_real: "prf_game True (pD b \<A>1 \<A>2 \<A>3) = hk b \<A>1 \<A>2 \<A>3 (map_spmf (\<lambda>k x. combine x k) kem_key_gen)"
  unfolding prf_game_def if_True exec_pD hk_def bind_map_spmf o_def by (rule bind_commute_spmf)

lemma prf_ideal: "prf_game False (pD b \<A>1 \<A>2 \<A>3) = hk b \<A>1 \<A>2 \<A>3 (spmf_of_set UNIV)"
  unfolding prf_game_def if_False exec_pD hk_def by (rule bind_commute_spmf)

text \<open>Against the body: the body key at (challenge ciphertext, x) is the game's; every other
  body key at the challenge ciphertext comes from a random function the reduction draws.\<close>

definition cq4 :: "'sk \<Rightarrow> 'kc \<Rightarrow> ('x \<Rightarrow> 'bk) \<Rightarrow> 'x \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body
    \<Rightarrow> 'res option + ('aad \<times> 'body) \<times> ('res option \<Rightarrow> 'res option)" where
  "cq4 sk c F x qc q = (if q = qc then Inl None
     else if fst (snd (snd q)) = c \<and> fst q = x then Inr ((fst (snd q), snd (snd (snd q))), \<lambda>r. r)
     else Inl (Some (decK sk c F q)))"

definition dE1 where
  "dE1 \<A>1 \<A>2 = bind_spmf (pre \<A>1 \<A>2) (\<lambda>w. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
     return_spmf ((fst (snd (fst (snd (snd w)))), snd (snd (fst (snd (snd w))))), (F, w))))"

definition dE2 where
  "dE2 \<A>3 s body = via (cq4 (K.kem_sk (fst (snd s))) (fst (encaps_det (K.kem_pk (fst (snd s))) (fst (snd (snd s))))) (fst s)
       (fst (fst (snd (snd (snd s)))))
       (fst (fst (snd (snd (snd s)))), fst (snd (fst (snd (snd (snd s))))), fst (encaps_det (K.kem_pk (fst (snd s))) (fst (snd (snd s)))), body))
     (\<A>3 (snd (snd (snd (snd s)))) body)"

lemma ans_cq4:
  "ans (cq4 sk c F x (x, aad, c, body)) (\<lambda>q. if q = (aad, body) then None else Some (aead_dec bk (fst q) (snd q)))
     = pco sk c (F(x := bk)) (x, aad, c, body)"
  by (rule ext) (auto simp add: ans_def cq4_def pco_def decK_def prod_eq_iff)

lemma dem_form:
  "dem_game b (dE1 \<A>1 \<A>2) (dE2 \<A>3)
     = bind_spmf (pre \<A>1 \<A>2) (\<lambda>w. bind_spmf (spmf_of_set UNIV) (\<lambda>bk. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
         finK b \<A>3 (F(fst (fst (snd (snd w))) := bk)) w)))"
proof -
  have "dem_game b (dE1 \<A>1 \<A>2) (dE2 \<A>3)
     = bind_spmf (pre \<A>1 \<A>2) (\<lambda>w. bind_spmf (spmf_of_set UNIV) (\<lambda>F. bind_spmf (spmf_of_set UNIV) (\<lambda>bk.
         finK b \<A>3 (F(fst (fst (snd (snd w))) := bk)) w)))"
    unfolding dem_game_def dE1_def bind_spmf_assoc return_bind_spmf
    unfolding bk_uniform
    by (intro bind_spmf_cong refl) (simp add: finK_def split_def dE2_def exec_via ans_cq4)
  also have "\<dots> = bind_spmf (pre \<A>1 \<A>2) (\<lambda>w. bind_spmf (spmf_of_set UNIV) (\<lambda>bk. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
         finK b \<A>3 (F(fst (fst (snd (snd w))) := bk)) w)))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  finally show ?thesis .
qed

lemma dem_hop: "hk b \<A>1 \<A>2 \<A>3 (spmf_of_set UNIV) = dem_game b (dE1 \<A>1 \<A>2) (dE2 \<A>3)"
  unfolding dem_form hk_def
  by (rule bind_spmf_cong[OF refl]) (rule fun_resample)

subsection \<open>The theorem\<close>

text \<open>
  Whoever lacks the recipient's secret key cannot tell which of two messages a recipient
  ciphertext holds, even with every member's seed, a message key of its own choice, and the
  recipient's decryption of every other ciphertext before and after. The advantage is at most
  twice the probability of a decapsulation failure plus, for each challenge bit, one IND-CCA
  advantage against the KEM and one advantage against \<open>combine\<close> as a pseudorandom function, plus
  one one-time IND-CCA advantage against the body. Every reduction is a definition.
\<close>

theorem recipient_cca_secrecy:
  "rcca_adv \<A>1 \<A>2 \<A>3 \<le> 2 * K.fail_prob
     + K.cca_adv (kB1 \<A>1) (kB2 True \<A>2 \<A>3) + K.cca_adv (kB1 \<A>1) (kB2 False \<A>2 \<A>3)
     + prf_adv (pD True \<A>1 \<A>2 \<A>3) + prf_adv (pD False \<A>1 \<A>2 \<A>3)
     + dem_adv (dE1 \<A>1 \<A>2) (dE2 \<A>3)"
proof -
  note fT = hop_fail[of True \<A>1 \<A>2 \<A>3] and fF = hop_fail[of False \<A>1 \<A>2 \<A>3]
  show ?thesis
    unfolding rcca_adv_def K.cca_adv_def prf_adv_def dem_adv_def
      cca_real cca_ideal prf_real prf_ideal dem_hop[symmetric]
    using fT fF by linarith
qed

end

end
