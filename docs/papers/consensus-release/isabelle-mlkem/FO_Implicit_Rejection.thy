theory FO_Implicit_Rejection
  imports
    CryptHOL.CryptHOL
    Game_Based_Crypto.Pseudo_Random_Function
begin

section \<open>The Fujisaki--Okamoto transform with implicit rejection, in the shape of FIPS 203\<close>

text \<open>
  This theory states IND-CCA security, in the classical random oracle model, of the
  KEM that FIPS 203 (ML-KEM, August 2024) builds from its inner scheme K-PKE.
  The inner scheme is abstract: a key generator, a deterministic encryption that takes
  its coins as an argument, and a total decryption.  The transform is written to follow
  FIPS 203 Algorithms 16--18 line by line:

  \<^item> Alg. 16 (KeyGen\_internal): \<open>dk = (dk_PKE, ek, H(ek), z)\<close>, \<open>z\<close> uniform.
  \<^item> Alg. 17 (Encaps\_internal): \<open>(K, r) = G(m \<parallel> H(ek))\<close>, \<open>c = K-PKE.Encrypt(ek, m, r)\<close>.
    No hash of \<open>m\<close> first and no hash of \<open>c\<close> in the key (both were in round-3 Kyber).
  \<^item> Alg. 18 (Decaps\_internal): \<open>m' = Decrypt(dk_PKE, c)\<close>, \<open>(K', r') = G(m' \<parallel> h)\<close>,
    \<open>K\<^sub>b\<^sub>a\<^sub>r = J(z \<parallel> c)\<close>, \<open>c' = Encrypt(ek, m', r')\<close>, output \<open>K'\<close> if \<open>c = c'\<close>, else \<open>K\<^sub>b\<^sub>a\<^sub>r\<close>.

  Modelling choices:
  \<^item> \<open>G\<close> (SHA3-512 on 64-byte inputs) is a lazily sampled random oracle on \<open>'msg \<times> 'h\<close>
    with uniform output on \<open>'key \<times> 'coin\<close>; the adversary has access to it.
  \<^item> \<open>H\<close> (SHA3-256 on \<open>ek\<close>) is an ordinary function, not an oracle.  In this
    single-key game it only fixes the second half of \<open>G\<close>'s input.
  \<^item> \<open>J\<close> (SHAKE256(z \<parallel> c), 32 bytes) is a PRF keyed by \<open>z\<close>, as in Almeida et al.
    (CRYPTO 2024, ePrint 2024/843), not a random oracle as in Hofheinz--H\"ovelmanns--Kiltz.
  \<^item> The input checks of FIPS 203 Section 7 (ek modulus check, dk hash check, length
    checks) are not modelled: in the game the keys are honest and ciphertexts are typed.
  \<^item> The coins \<open>r\<close> are uniform on \<open>'coin\<close> (32 bytes in FIPS 203).  The expansion of
    \<open>r\<close> into noise polynomials is inside \<open>enc\<close>, so the PRF loss of that expansion
    belongs to the IND-CPA and \<open>\<delta>\<close>-correctness assumptions on the inner scheme.
\<close>

subsection \<open>Lazily sampled random functions\<close>

definition lazy_ro :: "('a \<rightharpoonup> 'b::finite) \<Rightarrow> 'a \<Rightarrow> ('b \<times> ('a \<rightharpoonup> 'b)) spmf" where
  "lazy_ro \<sigma> x = (case \<sigma> x of
      Some y \<Rightarrow> return_spmf (y, \<sigma>)
    | None \<Rightarrow> map_spmf (\<lambda>y. (y, \<sigma>(x \<mapsto> y))) (spmf_of_set UNIV))"

lemma lossless_lazy_ro [simp]: "lossless_spmf (lazy_ro \<sigma> x)"
  by (simp add: lazy_ro_def split: option.split)

type_synonym ('pk, 'msg, 'cipher, 's) cpa_adversary =
  "('pk \<Rightarrow> (('msg \<times> 'msg) \<times> 's) spmf) \<times> ('cipher \<Rightarrow> 's \<Rightarrow> bool spmf)"

text \<open>An IND-CCA adversary gets the encapsulation key, the challenge ciphertext and the
  challenge key, and may query \<open>G\<close> (left) and the decapsulation oracle (right).
  Decapsulation of the challenge ciphertext answers \<open>None\<close>.\<close>

type_synonym ('pk, 'cipher, 'key, 'msg, 'h, 'coin) cca_adversary =
  "'pk \<Rightarrow> 'cipher \<Rightarrow> 'key \<Rightarrow>
     (bool, ('msg \<times> 'h) + 'cipher, ('key \<times> 'coin) + 'key option) gpv"

locale fo_kem =
  fixes key_gen :: "('pk \<times> 'sk) spmf"
    and enc :: "'pk \<Rightarrow> 'msg::finite \<Rightarrow> 'coin::finite \<Rightarrow> 'cipher"
    and dec :: "'sk \<Rightarrow> 'cipher \<Rightarrow> 'msg"
    and H :: "'pk \<Rightarrow> 'h"
    and J :: "'z::finite \<Rightarrow> 'cipher \<Rightarrow> 'key::finite"
  assumes lossless_key_gen [simp]: "lossless_spmf key_gen"
begin

subsection \<open>Assumptions on the inner scheme\<close>

text \<open>\<open>\<delta>\<close>-correctness in the sense of Hofheinz--H\"ovelmanns--Kiltz (ePrint 2017/604,
  Section 2): the expectation over key pairs of the worst-case (over messages) decryption
  failure probability over the coins.  The AFP entry CRYSTALS-Kyber\_Security states the same
  quantity as \<open>pke_delta_correct.expect_correct\<close>, with a set \<open>Msgs\<close> in place of \<open>UNIV\<close>.\<close>

definition fail_prob :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'msg \<Rightarrow> real" where
  "fail_prob ek dk m = spmf (map_spmf (\<lambda>r. dec dk (enc ek m r) \<noteq> m) (spmf_of_set UNIV)) True"

definition worst_fail :: "'pk \<Rightarrow> 'sk \<Rightarrow> real" where
  "worst_fail ek dk = Max (range (fail_prob ek dk))"

definition delta_correct :: "real \<Rightarrow> bool" where
  "delta_correct \<delta> \<longleftrightarrow> measure_spmf.expectation key_gen (\<lambda>(ek, dk). worst_fail ek dk) \<le> \<delta>"

text \<open>IND-CPA of the inner scheme with uniformly sampled coins.  Messages have a fixed
  length (the type \<open>'msg\<close>), so the game needs no validity check.\<close>

fun ind_cpa :: "('pk, 'msg, 'cipher, 's) cpa_adversary \<Rightarrow> bool spmf" where
  "ind_cpa (\<A>1, \<A>2) = TRY do {
     (ek, dk) \<leftarrow> key_gen;
     ((m0, m1), s) \<leftarrow> \<A>1 ek;
     b \<leftarrow> coin_spmf;
     r \<leftarrow> spmf_of_set UNIV;
     b' \<leftarrow> \<A>2 (enc ek (if b then m0 else m1) r) s;
     return_spmf (b' = b)
   } ELSE coin_spmf"

definition cpa_advantage :: "('pk, 'msg, 'cipher, 's) cpa_adversary \<Rightarrow> real" where
  "cpa_advantage \<A> = \<bar>spmf (ind_cpa \<A>) True - 1/2\<bar>"

text \<open>PRF security of \<open>J\<close> with key \<open>z\<close>, using the AFP locale \<open>prf\<close>.\<close>

sublocale J_prf: prf "spmf_of_set UNIV" J "spmf_of_set UNIV" .

subsection \<open>The KEM (FIPS 203 Algorithms 16--18)\<close>

definition kem_key_gen :: "('pk \<times> ('sk \<times> 'pk \<times> 'h \<times> 'z)) spmf" where
  "kem_key_gen = do {
     (ek, dk) \<leftarrow> key_gen;
     z \<leftarrow> spmf_of_set UNIV;
     return_spmf (ek, (dk, ek, H ek, z))
   }"

definition encaps :: "'pk \<Rightarrow> ('key \<times> 'cipher, 'msg \<times> 'h, 'key \<times> 'coin) gpv" where
  "encaps ek = do {
     m \<leftarrow> lift_spmf (spmf_of_set UNIV);
     (K, r) \<leftarrow> Pause (m, H ek) Done;
     Done (K, enc ek m r)
   }"

definition decaps :: "'sk \<times> 'pk \<times> 'h \<times> 'z \<Rightarrow> 'cipher \<Rightarrow> ('key, 'msg \<times> 'h, 'key \<times> 'coin) gpv" where
  "decaps dk c = (case dk of (dk_pke, ek, h, z) \<Rightarrow> do {
     let m' = dec dk_pke c;
     (K', r') \<leftarrow> Pause (m', h) Done;
     let Kbar = J z c;
     Done (if enc ek m' r' = c then K' else Kbar)
   })"

subsection \<open>Correctness of the KEM\<close>

definition kem_fail :: real where
  "kem_fail = spmf (do {
     (ek, dk) \<leftarrow> kem_key_gen;
     ((K, c), \<sigma>) \<leftarrow> exec_gpv lazy_ro (encaps ek) Map.empty;
     (K', \<sigma>') \<leftarrow> exec_gpv lazy_ro (decaps dk c) \<sigma>;
     return_spmf (K' \<noteq> K)
   }) True"

theorem kem_correct:
  assumes "delta_correct \<delta>"
  shows "kem_fail \<le> \<delta>"
  sorry

subsection \<open>IND-CCA in the random oracle model\<close>

definition decaps_oracle ::
  "'sk \<times> 'pk \<times> 'h \<times> 'z \<Rightarrow> 'cipher \<Rightarrow> ('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<Rightarrow> 'cipher
   \<Rightarrow> ('key option \<times> ('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin)) spmf" where
  "decaps_oracle dk cstar \<sigma> c =
     (if c = cstar then return_spmf (None, \<sigma>)
      else map_spmf (apfst Some) (exec_gpv lazy_ro (decaps dk c) \<sigma>))"

definition ind_cca :: "('pk, 'cipher, 'key, 'msg, 'h, 'coin) cca_adversary \<Rightarrow> bool spmf" where
  "ind_cca \<A> = TRY do {
     (ek, dk) \<leftarrow> kem_key_gen;
     ((K0, cstar), \<sigma>) \<leftarrow> exec_gpv lazy_ro (encaps ek) Map.empty;
     K1 \<leftarrow> spmf_of_set UNIV;
     b \<leftarrow> coin_spmf;
     (b', \<sigma>') \<leftarrow> exec_gpv (lazy_ro \<oplus>\<^sub>O decaps_oracle dk cstar)
                    (\<A> ek cstar (if b then K0 else K1)) \<sigma>;
     return_spmf (b' = b)
   } ELSE coin_spmf"

definition cca_advantage :: "('pk, 'cipher, 'key, 'msg, 'h, 'coin) cca_adversary \<Rightarrow> real" where
  "cca_advantage \<A> = \<bar>spmf (ind_cca \<A>) True - 1/2\<bar>"

definition cca_lossless :: "('pk, 'cipher, 'key, 'msg, 'h, 'coin) cca_adversary \<Rightarrow> bool" where
  "cca_lossless \<A> \<longleftrightarrow> (\<forall>ek c K. lossless_gpv \<I>_full (\<A> ek c K))"

text \<open>\<open>qG\<close> bounds the adversary's queries to \<open>G\<close>, \<open>qD\<close> its decapsulation queries.\<close>

definition cca_bounded :: "('pk, 'cipher, 'key, 'msg, 'h, 'coin) cca_adversary \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "cca_bounded \<A> qG qD \<longleftrightarrow>
     (\<forall>ek c K. interaction_bounded_by isl (\<A> ek c K) (enat qG)
             \<and> interaction_bounded_by (Not \<circ> isl) (\<A> ek c K) (enat qD))"

subsection \<open>The two reductions\<close>

text \<open>PRF distinguisher against \<open>J\<close>: it runs the whole IND-CCA game itself (it knows
  \<open>dk_PKE\<close> and simulates \<open>G\<close> lazily) and asks its own oracle for every \<open>J(z, c)\<close>.\<close>

definition J_sim ::
  "'sk \<times> 'pk \<times> 'h \<Rightarrow> 'cipher \<Rightarrow> ('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<Rightarrow> ('msg \<times> 'h) + 'cipher
   \<Rightarrow> ((('key \<times> 'coin) + 'key option) \<times> ('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin), 'cipher, 'key) gpv" where
  "J_sim dk cstar \<sigma> q = (case q of
     Inl x \<Rightarrow> lift_spmf (map_spmf (apfst Inl) (lazy_ro \<sigma> x))
   | Inr c \<Rightarrow> (case dk of (dk_pke, ek, h) \<Rightarrow>
       if c = cstar then Done (Inr None, \<sigma>)
       else do {
         let m' = dec dk_pke c;
         ((K', r'), \<sigma>') \<leftarrow> lift_spmf (lazy_ro \<sigma> (m', h));
         Kbar \<leftarrow> Pause c Done;
         Done (Inr (Some (if enc ek m' r' = c then K' else Kbar)), \<sigma>')
       }))"

definition prf_reduction ::
  "('pk, 'cipher, 'key, 'msg, 'h, 'coin) cca_adversary \<Rightarrow> (bool, 'cipher, 'key) gpv" where
  "prf_reduction \<A> = TRY do {
     (ek, dk) \<leftarrow> lift_spmf key_gen;
     ((K0, cstar), \<sigma>) \<leftarrow> lift_spmf (exec_gpv lazy_ro (encaps ek) Map.empty);
     K1 \<leftarrow> lift_spmf (spmf_of_set UNIV);
     b \<leftarrow> lift_spmf coin_spmf;
     (b', \<sigma>') \<leftarrow> inline (J_sim (dk, ek, H ek) cstar) (\<A> ek cstar (if b then K0 else K1)) \<sigma>;
     Done (b' = b)
   } ELSE lift_spmf coin_spmf"

text \<open>IND-CPA adversary against the inner scheme.  It picks two uniform messages, gets an
  encryption \<open>c\<close> of one of them, and runs the IND-CCA adversary on \<open>c\<close> with a uniform
  challenge key and without the decryption key: \<open>G(m, H ek) = (R(enc ek m r), r)\<close> for fresh
  \<open>r\<close> and a lazily sampled random function \<open>R\<close> on ciphertexts, and decapsulation of
  \<open>c' \<noteq> c\<close> answers \<open>R(c')\<close>.  It outputs whether the adversary queried \<open>G\<close> at
  \<open>(m0, H ek)\<close>.\<close>

definition sim_G ::
  "'pk \<Rightarrow> ('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<times> ('cipher \<rightharpoonup> 'key) \<Rightarrow> 'msg \<times> 'h
   \<Rightarrow> (('key \<times> 'coin) \<times> (('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<times> ('cipher \<rightharpoonup> 'key))) spmf" where
  "sim_G ek s x = (case s of (\<sigma>, \<rho>) \<Rightarrow> (case \<sigma> x of
      Some y \<Rightarrow> return_spmf (y, (\<sigma>, \<rho>))
    | None \<Rightarrow> if snd x = H ek then do {
          r \<leftarrow> spmf_of_set UNIV;
          (K, \<rho>') \<leftarrow> lazy_ro \<rho> (enc ek (fst x) r);
          return_spmf ((K, r), (\<sigma>(x \<mapsto> (K, r)), \<rho>'))
        } else do {
          y \<leftarrow> spmf_of_set UNIV;
          return_spmf (y, (\<sigma>(x \<mapsto> y), \<rho>))
        }))"

definition sim_D ::
  "'cipher \<Rightarrow> ('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<times> ('cipher \<rightharpoonup> 'key) \<Rightarrow> 'cipher
   \<Rightarrow> ('key option \<times> (('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<times> ('cipher \<rightharpoonup> 'key))) spmf" where
  "sim_D cstar s c = (case s of (\<sigma>, \<rho>) \<Rightarrow>
     if c = cstar then return_spmf (None, (\<sigma>, \<rho>))
     else map_spmf (\<lambda>(K, \<rho>'). (Some K, (\<sigma>, \<rho>'))) (lazy_ro \<rho> c))"

definition cpa_reduction ::
  "('pk, 'cipher, 'key, 'msg, 'h, 'coin) cca_adversary \<Rightarrow> ('pk, 'msg, 'cipher, 'pk \<times> 'msg) cpa_adversary" where
  "cpa_reduction \<A> =
    (\<lambda>ek. do {
       m0 \<leftarrow> spmf_of_set UNIV;
       m1 \<leftarrow> spmf_of_set UNIV;
       return_spmf ((m0, m1), (ek, m0))
     },
     \<lambda>c (ek, m0). do {
       Kstar \<leftarrow> spmf_of_set UNIV;
       (b', (\<sigma>, \<rho>)) \<leftarrow> exec_gpv (sim_G ek \<oplus>\<^sub>O sim_D c) (\<A> ek c Kstar) (Map.empty, Map.empty);
       return_spmf ((m0, H ek) \<in> dom \<sigma>)
     })"

subsection \<open>Main theorem\<close>

text \<open>Bound proved on paper by the game sequence below (it is our own direct proof, not a
  transcription of a published one).  For comparison: HHK (ePrint 2017/604, Section 3.3,
  row \<open>KEM\<^sup>\<not>\<^sup>\<bottom>\<^sub>m\<close>, IND-CPA column) give
  \<open>(2 q\<^sub>R\<^sub>O + q\<^sub>D) \<delta> + 3 q\<^sub>R\<^sub>O / |M| + 3 Adv\<^sup>I\<^sup>N\<^sup>D\<^sup>-\<^sup>C\<^sup>P\<^sup>A\<close> with \<open>J\<close> a random oracle;
  Almeida et al. (ePrint 2024/843, Theorem 4) give
  \<open>Adv\<^sup>P\<^sup>R\<^sup>F + Q \<delta> + 2(2q+2)/|M| + 4 Adv\<^sup>I\<^sup>N\<^sup>D\<^sup>-\<^sup>C\<^sup>P\<^sup>A\<close> with \<open>Q = 3(2q+3)+1\<close>.\<close>

theorem ind_cca_bound:
  assumes "delta_correct \<delta>"
    and "cca_lossless \<A>"
    and "cca_bounded \<A> qG qD"
  shows "cca_advantage \<A> \<le>
           J_prf.advantage (prf_reduction \<A>)
         + real (2 * qG + qD + 2) * \<delta>
         + 2 * cpa_advantage (cpa_reduction \<A>)
         + real qG / real (card (UNIV :: 'msg set))"
  sorry

subsection \<open>Game sequence (statements; proofs open)\<close>

text \<open>Hybrid state: the table of \<open>G\<close>, the table of a random function \<open>R\<close> on
  ciphertexts, and a flag \<open>bad\<close> that records a decryption failure on any freshly sampled
  \<open>(m, r)\<close> with \<open>m\<close> under the honest key's hash.

  \<^item> \<open>game1\<close>: \<open>J(z, \<cdot>)\<close> replaced by \<open>R\<close>; otherwise the real game.
  \<^item> \<open>game3\<close>: \<open>G\<close> linked: the key half of \<open>G(m, H ek)\<close> is \<open>R(enc ek m r)\<close>;
    decapsulation still queries \<open>G\<close> (result unused) and answers \<open>R(c)\<close>.
  \<^item> \<open>game3'\<close>: as \<open>game3\<close> without the unused \<open>G\<close> query (lazy-sampling step).
  \<^item> \<open>game4\<close>: the challenge's coins and key are fresh and not stored in \<open>G\<close>; the
    flag is \<open>bad\<close> or ``the adversary queried \<open>G\<close> at \<open>(m\<^sup>*, H ek)\<close>''.\<close>

definition hyb_G ::
  "'pk \<Rightarrow> 'sk \<Rightarrow> bool \<Rightarrow> ('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<times> ('cipher \<rightharpoonup> 'key) \<times> bool \<Rightarrow> 'msg \<times> 'h
   \<Rightarrow> (('key \<times> 'coin) \<times> (('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<times> ('cipher \<rightharpoonup> 'key) \<times> bool)) spmf" where
  "hyb_G ek dk linked s x = (case s of (\<sigma>, \<rho>, bad) \<Rightarrow> (case \<sigma> x of
      Some y \<Rightarrow> return_spmf (y, (\<sigma>, \<rho>, bad))
    | None \<Rightarrow> do {
        (K, r) \<leftarrow> spmf_of_set UNIV;
        let bad' = (bad \<or> (snd x = H ek \<and> dec dk (enc ek (fst x) r) \<noteq> fst x));
        if linked \<and> snd x = H ek then do {
          (K', \<rho>') \<leftarrow> lazy_ro \<rho> (enc ek (fst x) r);
          return_spmf ((K', r), (\<sigma>(x \<mapsto> (K', r)), \<rho>', bad'))
        } else return_spmf ((K, r), (\<sigma>(x \<mapsto> (K, r)), \<rho>, bad'))
      }))"

definition hyb_D_real ::
  "'pk \<Rightarrow> 'sk \<Rightarrow> 'cipher \<Rightarrow> ('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<times> ('cipher \<rightharpoonup> 'key) \<times> bool \<Rightarrow> 'cipher
   \<Rightarrow> ('key option \<times> (('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<times> ('cipher \<rightharpoonup> 'key) \<times> bool)) spmf" where
  "hyb_D_real ek dk cstar s c = (if c = cstar then return_spmf (None, s) else do {
      let m' = dec dk c;
      ((K', r'), (\<sigma>, \<rho>, bad)) \<leftarrow> hyb_G ek dk False s (m', H ek);
      (Kbar, \<rho>') \<leftarrow> lazy_ro \<rho> c;
      return_spmf (Some (if enc ek m' r' = c then K' else Kbar), (\<sigma>, \<rho>', bad))
    })"

definition hyb_D_dead ::
  "'pk \<Rightarrow> 'sk \<Rightarrow> 'cipher \<Rightarrow> ('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<times> ('cipher \<rightharpoonup> 'key) \<times> bool \<Rightarrow> 'cipher
   \<Rightarrow> ('key option \<times> (('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<times> ('cipher \<rightharpoonup> 'key) \<times> bool)) spmf" where
  "hyb_D_dead ek dk cstar s c = (if c = cstar then return_spmf (None, s) else do {
      (_, (\<sigma>, \<rho>, bad)) \<leftarrow> hyb_G ek dk True s (dec dk c, H ek);
      (K, \<rho>') \<leftarrow> lazy_ro \<rho> c;
      return_spmf (Some K, (\<sigma>, \<rho>', bad))
    })"

definition hyb_D_nodead ::
  "'cipher \<Rightarrow> ('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<times> ('cipher \<rightharpoonup> 'key) \<times> bool \<Rightarrow> 'cipher
   \<Rightarrow> ('key option \<times> (('msg \<times> 'h \<rightharpoonup> 'key \<times> 'coin) \<times> ('cipher \<rightharpoonup> 'key) \<times> bool)) spmf" where
  "hyb_D_nodead cstar s c = (case s of (\<sigma>, \<rho>, bad) \<Rightarrow>
     if c = cstar then return_spmf (None, s)
     else map_spmf (\<lambda>(K, \<rho>'). (Some K, (\<sigma>, \<rho>', bad))) (lazy_ro \<rho> c))"

definition game1 :: "('pk, 'cipher, 'key, 'msg, 'h, 'coin) cca_adversary \<Rightarrow> (bool \<times> bool) spmf" where
  "game1 \<A> = do {
     (ek, dk) \<leftarrow> key_gen;
     m \<leftarrow> spmf_of_set UNIV;
     ((K0, r), s) \<leftarrow> hyb_G ek dk False (Map.empty, Map.empty, False) (m, H ek);
     let cstar = enc ek m r;
     K1 \<leftarrow> spmf_of_set UNIV;
     b \<leftarrow> coin_spmf;
     (b', (\<sigma>, \<rho>, bad)) \<leftarrow> exec_gpv (hyb_G ek dk False \<oplus>\<^sub>O hyb_D_real ek dk cstar)
                              (\<A> ek cstar (if b then K0 else K1)) s;
     return_spmf (b' = b, bad)
   }"

definition game3 :: "('pk, 'cipher, 'key, 'msg, 'h, 'coin) cca_adversary \<Rightarrow> (bool \<times> bool) spmf" where
  "game3 \<A> = do {
     (ek, dk) \<leftarrow> key_gen;
     m \<leftarrow> spmf_of_set UNIV;
     ((K0, r), s) \<leftarrow> hyb_G ek dk True (Map.empty, Map.empty, False) (m, H ek);
     let cstar = enc ek m r;
     K1 \<leftarrow> spmf_of_set UNIV;
     b \<leftarrow> coin_spmf;
     (b', (\<sigma>, \<rho>, bad)) \<leftarrow> exec_gpv (hyb_G ek dk True \<oplus>\<^sub>O hyb_D_dead ek dk cstar)
                              (\<A> ek cstar (if b then K0 else K1)) s;
     return_spmf (b' = b, bad)
   }"

definition game3' :: "('pk, 'cipher, 'key, 'msg, 'h, 'coin) cca_adversary \<Rightarrow> (bool \<times> bool) spmf" where
  "game3' \<A> = do {
     (ek, dk) \<leftarrow> key_gen;
     m \<leftarrow> spmf_of_set UNIV;
     ((K0, r), s) \<leftarrow> hyb_G ek dk True (Map.empty, Map.empty, False) (m, H ek);
     let cstar = enc ek m r;
     K1 \<leftarrow> spmf_of_set UNIV;
     b \<leftarrow> coin_spmf;
     (b', (\<sigma>, \<rho>, bad)) \<leftarrow> exec_gpv (hyb_G ek dk True \<oplus>\<^sub>O hyb_D_nodead cstar)
                              (\<A> ek cstar (if b then K0 else K1)) s;
     return_spmf (b' = b, bad)
   }"

definition game4 :: "('pk, 'cipher, 'key, 'msg, 'h, 'coin) cca_adversary \<Rightarrow> (bool \<times> bool) spmf" where
  "game4 \<A> = do {
     (ek, dk) \<leftarrow> key_gen;
     m \<leftarrow> spmf_of_set UNIV;
     r \<leftarrow> spmf_of_set UNIV;
     K0 \<leftarrow> spmf_of_set UNIV;
     let cstar = enc ek m r;
     let bad0 = (dec dk cstar \<noteq> m);
     K1 \<leftarrow> spmf_of_set UNIV;
     b \<leftarrow> coin_spmf;
     (b', (\<sigma>, \<rho>, bad)) \<leftarrow> exec_gpv (hyb_G ek dk True \<oplus>\<^sub>O hyb_D_nodead cstar)
                              (\<A> ek cstar (if b then K0 else K1)) (Map.empty, Map.empty, bad0);
     return_spmf (b' = b, bad \<or> (m, H ek) \<in> dom \<sigma>)
   }"

context
  fixes \<A> :: "('pk, 'cipher, 'key, 'msg, 'h, 'coin) cca_adversary"
    and qG qD :: nat and \<delta> :: real
  assumes correct: "delta_correct \<delta>"
    and lossless: "cca_lossless \<A>"
    and bounded: "cca_bounded \<A> qG qD"
begin

text \<open>Hop 0--1: PRF switch.  The reduction runs exactly \<open>ind_cca\<close> when its oracle is
  \<open>J(z, \<cdot>)\<close>, and exactly \<open>game1\<close> (output projected) when its oracle is lazily random.\<close>

lemma hop_prf:
  "\<bar>spmf (ind_cca \<A>) True - spmf (map_spmf fst (game1 \<A>)) True\<bar> \<le> J_prf.advantage (prf_reduction \<A>)"
  sorry

text \<open>Hop 1--3: identical until \<open>bad\<close>.  Under \<open>\<not> bad\<close>, \<open>m \<mapsto> enc ek m r\<^sub>m\<close> is injective
  on the table and every ciphertext in its image decrypts correctly, so the uniform key half
  of \<open>G(m)\<close> in \<open>game1\<close> couples with \<open>R(enc ek m r\<^sub>m)\<close> in \<open>game3\<close>, and the real
  decapsulation answer equals \<open>R(c)\<close> in both the valid and the invalid case.\<close>

lemma hop_link:
  "\<bar>spmf (map_spmf fst (game1 \<A>)) True - spmf (map_spmf fst (game3 \<A>)) True\<bar>
     \<le> spmf (map_spmf snd (game1 \<A>)) True"
  sorry

text \<open>Union bound: at most \<open>1 + qG + qD\<close> fresh samples of \<open>G\<close>, each failing with
  probability at most \<open>worst_fail ek dk\<close>; then take the expectation over the keys.
  CryptHOL lemma to use: \<open>interaction_bounded_by_exec_gpv_bad\<close>.\<close>

lemma bad_bound_game1:
  "spmf (map_spmf snd (game1 \<A>)) True \<le> real (qG + qD + 1) * \<delta>"
  sorry

text \<open>Hop 3--3': dropping a random-oracle query whose answer is not used.  CryptHOL has no
  generic lazy-sampling library comparable to EasyCrypt's PROM; this step needs one.\<close>

lemma hop_dead:
  "map_spmf fst (game3 \<A>) = map_spmf fst (game3' \<A>)"
  sorry

text \<open>Hop 3'--4: identical until \<open>bad\<close> or a \<open>G\<close> query at \<open>(m\<^sup>*, H ek)\<close>.  Without
  either, \<open>R(c\<^sup>*)\<close> is never revealed: decapsulation refuses \<open>c\<^sup>*\<close>, and no other table
  entry maps to \<open>c\<^sup>*\<close>.\<close>

lemma hop_unlink:
  "\<bar>spmf (map_spmf fst (game3' \<A>)) True - spmf (map_spmf fst (game4 \<A>)) True\<bar>
     \<le> spmf (map_spmf snd (game4 \<A>)) True"
  sorry

lemma game4_half:
  "spmf (map_spmf fst (game4 \<A>)) True = 1/2"
  sorry

text \<open>The flag of \<open>game4\<close>: \<open>bad\<close> costs \<open>(qG + 1) \<delta>\<close> (challenge plus adversary
  queries; decapsulation no longer samples \<open>G\<close>).  The query event is the
  \<open>cpa_reduction\<close>'s output when \<open>b = True\<close>; when \<open>b = False\<close>, \<open>m0\<close> is independent
  of the view and is hit with probability at most \<open>qG / |M|\<close>.\<close>

lemma game4_flag:
  "spmf (map_spmf snd (game4 \<A>)) True
     \<le> real (qG + 1) * \<delta> + 2 * cpa_advantage (cpa_reduction \<A>)
       + real qG / real (card (UNIV :: 'msg set))"
  sorry

end

end

end
