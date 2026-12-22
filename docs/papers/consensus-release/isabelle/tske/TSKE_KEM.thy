theory TSKE_KEM
  imports Lattice_Assumptions.Lattice_Hints TSKE_Signs
begin

text \<open>
  The slot encryption of pqtr-tske (kem.rs), over an abstract finite commutative ring: the
  underlying public-key encryption, its decryption identity and failure bound, and the step
  from its IND-CPA game with the dealers' hints public to the Hint-MLWE game.

  kem.rs: the public key is (A, t); \<open>encapsulate\<close> draws r, e1, e2 from a centred binomial and
  sends u = (transpose of A) r + e1 and v = compress (<t, r> + e2 + bit * ceil(q/2)); \<open>decrypt\<close> decodes
  decompress v - <s, u> and re-encrypts. Here r is a vector over the row index \<open>'m\<close> of A, and
  (e1, e2) is one vector over \<open>'k option\<close> (\<open>Some i\<close> for e1, \<open>None\<close> for e2), so that the
  ciphertext is one Module-LWE sample with the matrix \<open>atm A t\<close> (the transpose of A with the row
  t added) and the secret r.
\<close>

section \<open>The encryption\<close>

definition ip :: "('r::comm_ring_1,'n::finite) vec \<Rightarrow> ('r,'n) vec \<Rightarrow> 'r" where
  "ip x y = (\<Sum>i\<in>UNIV. x $ i * y $ i)"

definition atm :: "(('r::comm_ring_1,'k::finite) vec,'m::finite) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> (('r,'m) vec,'k option) vec" where
  "atm A t = (\<chi> i. case i of Some i' \<Rightarrow> (\<chi> j. A $ j $ i') | None \<Rightarrow> t)"

text \<open>The ciphertext made from the sample z and the message: the \<open>Some\<close> part is u, the \<open>None\<close>
  part carries the encoded message and is compressed.\<close>

definition pack :: "('msg \<Rightarrow> 'r::comm_ring_1) \<Rightarrow> ('r \<Rightarrow> 'cv) \<Rightarrow> ('r,'k::finite option) vec \<Rightarrow> 'msg \<Rightarrow> ('r,'k) vec \<times> 'cv" where
  "pack encode cmp z msg = ((\<chi> i. z $ Some i), cmp (z $ None + encode msg))"

definition enc :: "('msg \<Rightarrow> 'r::comm_ring_1) \<Rightarrow> ('r \<Rightarrow> 'cv) \<Rightarrow> (('r,'k::finite) vec,'m::finite) vec \<Rightarrow> ('r,'m) vec
    \<Rightarrow> 'msg \<Rightarrow> ('r,'m) vec \<Rightarrow> ('r,'k option) vec \<Rightarrow> ('r,'k) vec \<times> 'cv" where
  "enc encode cmp A t msg r e' = pack encode cmp (atm A t *v r + e') msg"

definition dec :: "('r::comm_ring_1 \<Rightarrow> 'msg) \<Rightarrow> ('cv \<Rightarrow> 'r) \<Rightarrow> ('r,'k::finite) vec \<Rightarrow> ('r,'k) vec \<times> 'cv \<Rightarrow> 'msg" where
  "dec decode dcmp s c = decode (dcmp (snd c) - ip s (fst c))"

text \<open>The noise of a ciphertext under the key (s, e): <e, r> + e2 - <s, e1>, plus what
  compression changed.\<close>

definition noise :: "('msg \<Rightarrow> 'r::comm_ring_1) \<Rightarrow> ('r \<Rightarrow> 'cv) \<Rightarrow> ('cv \<Rightarrow> 'r) \<Rightarrow> (('r,'k::finite) vec,'m::finite) vec
    \<Rightarrow> ('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'msg \<Rightarrow> ('r,'m) vec \<Rightarrow> ('r,'k option) vec \<Rightarrow> 'r" where
  "noise encode cmp dcmp A s e msg r e' =
     (let x = ip (A *v s + e) r + e' $ None + encode msg
      in ip e r + e' $ None - ip s (\<chi> i. e' $ Some i) + (dcmp (cmp x) - x))"

lemma ip_add_left: "ip (x + y) z = ip x z + ip y z"
  by (simp add: ip_def distrib_right sum.distrib)

lemma ip_add_right: "ip x (y + z) = ip x y + ip x z"
  by (simp add: ip_def distrib_left sum.distrib)

lemma atm_None: "(atm A t *v r) $ None = ip t r"
  by (simp add: atm_def matrix_vector_mult_def ip_def)

lemma atm_Some: "(atm A t *v r) $ Some i = (\<Sum>j\<in>UNIV. A $ j $ i * r $ j)"
  by (simp add: atm_def matrix_vector_mult_def)

lemma ip_transpose:
  fixes A :: "(('r::comm_ring_1,'k::finite) vec,'m::finite) vec"
  shows "ip s (\<chi> i. \<Sum>j\<in>UNIV. A $ j $ i * r $ j) = ip (A *v s) r"
proof -
  have "ip s (\<chi> i. \<Sum>j\<in>UNIV. A $ j $ i * r $ j) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. s $ i * (A $ j $ i * r $ j))"
    by (simp add: ip_def sum_distrib_left)
  also have "\<dots> = (\<Sum>j\<in>UNIV. \<Sum>i\<in>UNIV. s $ i * (A $ j $ i * r $ j))" by (rule sum.swap)
  also have "\<dots> = (\<Sum>j\<in>UNIV. (\<Sum>i\<in>UNIV. A $ j $ i * s $ i) * r $ j)"
  proof (rule sum.cong[OF refl])
    fix j
    have "(\<Sum>i\<in>UNIV. s $ i * (A $ j $ i * r $ j)) = (\<Sum>i\<in>UNIV. (A $ j $ i * s $ i) * r $ j)"
      by (rule sum.cong[OF refl]) (simp add: ac_simps)
    also have "\<dots> = (\<Sum>i\<in>UNIV. A $ j $ i * s $ i) * r $ j" by (simp add: sum_distrib_right)
    finally show "(\<Sum>i\<in>UNIV. s $ i * (A $ j $ i * r $ j)) = (\<Sum>i\<in>UNIV. A $ j $ i * s $ i) * r $ j" .
  qed
  also have "\<dots> = ip (A *v s) r" by (simp add: ip_def matrix_vector_mult_def)
  finally show ?thesis .
qed

text \<open>The decryption identity: what \<open>decrypt\<close> decodes is the encoded message plus the noise.\<close>

theorem decrypt_identity:
  fixes A :: "(('r::comm_ring_1,'k::finite) vec,'m::finite) vec"
  shows "dcmp (snd (enc encode cmp A (A *v s + e) msg r e')) - ip s (fst (enc encode cmp A (A *v s + e) msg r e'))
       = encode msg + noise encode cmp dcmp A s e msg r e'"
proof -
  let ?t = "A *v s + e"
  have u: "fst (enc encode cmp A ?t msg r e') = (\<chi> i. \<Sum>j\<in>UNIV. A $ j $ i * r $ j) + (\<chi> i. e' $ Some i)"
    by (simp add: enc_def pack_def atm_Some vec_eq_iff)
  have su: "ip s (fst (enc encode cmp A ?t msg r e')) = ip (A *v s) r + ip s (\<chi> i. e' $ Some i)"
    unfolding u by (simp add: ip_add_right ip_transpose)
  have v: "snd (enc encode cmp A ?t msg r e') = cmp (ip ?t r + e' $ None + encode msg)"
    by (simp add: enc_def pack_def atm_None)
  have t: "ip ?t r = ip (A *v s) r + ip e r" by (rule ip_add_left)
  show ?thesis
    unfolding su v noise_def Let_def t by (simp add: algebra_simps)
qed

section \<open>Decryption failure\<close>

text \<open>
  \<open>tol w\<close>: the decoder absorbs the noise w. In kem.rs a coefficient decodes to 1 iff its
  centred value exceeds q/4 in absolute value, and a 1 is encoded as ceil(q/2), so \<open>tol w\<close> is:
  every coefficient of w is below q/4 in absolute value (\<open>decode_tol\<close> is then a fact about
  that decoder, taken as an assumption on the abstract one).

  \<open>good s e\<close>: the key is within the norm the generation enforces, \<open>||(s, e)|| \<le>\<close> NOISE_CAP
  (\<open>key_valid\<close> in kem.rs; \<open>TSKE_Signs.selected_key_short\<close> for when that holds).

  \<open>tail\<close> is the assumption on the tail of the noise, the place of params.rs's "largest key
  norm for which decryption fails with probability at most 2^-128": for every good key and
  every message, over honest coins,
     Pr[ some coefficient of  <e, r> + e2 - <s, e1> + c_v  is at least q/4 in absolute value ] \<le> \<delta>,
  where c_v is the compression error (at most q / 2^(DV+1) per coefficient). It is not proved
  here: the binomial tail is not formalized (\<open>TSKE_E2E_Numbers.tail_union\<close> reduces it to a
  bound for one coefficient; report-isa-tske-4.md states the inequality for the code's
  parameters). (For Kyber the same quantity is the \<delta> of
  BDK+18 Theorem 1; the AFP entry CRYSTALS-Kyber proves the corresponding identity.)
\<close>

locale slot_pke =
  fixes chi :: "'r::{comm_ring_1,finite} pmf"
    and encode :: "'msg \<Rightarrow> 'r" and decode :: "'r \<Rightarrow> 'msg"
    and cmp :: "'r \<Rightarrow> 'cv" and dcmp :: "'cv \<Rightarrow> 'r"
    and tol :: "'r \<Rightarrow> bool"
    and good :: "('r,'k::finite) vec \<Rightarrow> ('r,'m::finite) vec \<Rightarrow> bool"
    and \<delta> :: real
  assumes decode_tol: "tol w \<Longrightarrow> decode (encode msg + w) = msg"
    and tail: "good s e \<Longrightarrow>
       measure_pmf.prob (pair_pmf (map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. chi))) (map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. chi))))
         {(r, e'). \<not> tol (noise encode cmp dcmp A s e msg r e')} \<le> \<delta>"
begin

abbreviation coins :: "(('r,'m) vec \<times> ('r,'k option) vec) pmf" where
  "coins \<equiv> pair_pmf (map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. chi))) (map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. chi)))"

lemma decrypt_tol:
  fixes A :: "(('r,'k) vec,'m) vec"
  assumes "tol (noise encode cmp dcmp A s e msg r e')"
  shows "dec decode dcmp s (enc encode cmp A (A *v s + e) msg r e') = msg"
  unfolding dec_def decrypt_identity by (rule decode_tol[OF assms])

text \<open>Correctness: under a good key, an honestly made ciphertext of any message decrypts to that
  message, except with probability \<delta>.\<close>

theorem decryption_failure:
  fixes A :: "(('r,'k) vec,'m) vec"
  assumes "good s e"
  shows "measure_pmf.prob coins {(r, e'). dec decode dcmp s (enc encode cmp A (A *v s + e) msg r e') \<noteq> msg} \<le> \<delta>"
proof -
  have "measure_pmf.prob coins {(r, e'). dec decode dcmp s (enc encode cmp A (A *v s + e) msg r e') \<noteq> msg}
      \<le> measure_pmf.prob coins {(r, e'). \<not> tol (noise encode cmp dcmp A s e msg r e')}"
    by (rule measure_pmf.finite_measure_mono) (auto simp add: decrypt_tol)
  also have "\<dots> \<le> \<delta>" by (rule tail[OF assms])
  finally show ?thesis .
qed

end

section \<open>IND-CPA with the hints public, and the Hint-MLWE game\<close>

text \<open>
  The key of one slot, as the adversary sees it made. One honest dealer outside the coalition
  (dealer 0) has the secret (s0, e0) and publishes t0 = A s0 + e0 and, under the common matrix
  M, the hint v0 = \<open>hint M s0 e0 y\<close>. Everything else is \<open>rest A M v0\<close>: the other dealers'
  contributions (the reduction makes the other honest ones itself; the corrupt ones are whatever
  was committed), the sign vectors, and all their publications. Its result w is public. After
  the honest t0 is on the board the adversary still decides which of its dealers stay
  (\<open>sel w t0\<close>, before the dealer set closes). The slot's public key is then
  \<open>t = sg (cs w a) t0 + tau w a\<close>: dealer 0's contribution under its sign, plus the rest.

  The IND-CPA game: the adversary is given (A, t) and everything public, names two messages, and
  gets the encryption of one. The coins are drawn before the adversary's first stage; it does
  not see them, so this is the usual game.

  The theorem replaces dealer 0's t0 by a uniform vector at the cost of two Hint-MLWE advantages
  (the game without a redraw, \<open>hint_mlwe.plain\<close>, which is the code's since 8d88df8). What is
  left, \<open>cpa_ideal\<close>, has no hint about the key in it: v0 is then about an (s0, e0) that the key
  does not contain. Bounding it by Module-LWE on the ciphertext is the textbook step (two
  advantages per candidate of \<open>sel\<close>): \<open>TSKE_CCA.slot_ct.ct_mlwe\<close>.
\<close>

locale slot_cpa =
  H: hint_mlwe sec err proj_gen mask hint ok
  for sec :: "('r::{comm_ring_1,finite},'k::finite) vec pmf"
    and err :: "('r,'m::finite) vec pmf"
    and proj_gen :: "'M pmf"
    and mask :: "'y pmf"
    and hint :: "'M \<Rightarrow> ('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'y \<Rightarrow> 'v"
    and ok :: "'v \<Rightarrow> bool" +
  fixes chi :: "'r pmf"
    and encode :: "'msg \<Rightarrow> 'r"
    and cmp :: "'r \<Rightarrow> 'cv"
    and rest :: "(('r,'k) vec,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> 'w spmf"
    and sel :: "'w \<Rightarrow> ('r,'m) vec \<Rightarrow> 'a"
    and cs :: "'w \<Rightarrow> 'a \<Rightarrow> bool"
    and tau :: "'w \<Rightarrow> 'a \<Rightarrow> ('r,'m) vec"
begin

type_synonym ('r', 'k', 'm', 'M', 'v', 'w', 'msg', 'cv', 'st') cpa_adversary =
  "((('r','k') vec,'m') vec \<times> ('r','m') vec \<times> ('r','m') vec \<times> 'M' \<times> 'v' \<times> 'w' \<Rightarrow> (('msg' \<times> 'msg') \<times> 'st') spmf)
   \<times> ('st' \<Rightarrow> ('r','k') vec \<times> 'cv' \<Rightarrow> bool spmf)"

text \<open>The game from dealer 0's publication on.\<close>

definition tail_game :: "bool \<Rightarrow> ('r, 'k, 'm, 'M, 'v, 'w, 'msg, 'cv, 'st) cpa_adversary
    \<Rightarrow> (('r,'k) vec,'m) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> bool spmf" where
  "tail_game b \<A> A t0 M v0 = do {
     w \<leftarrow> rest A M v0;
     let a = sel w t0;
     let t = sg (cs w a) t0 + tau w a;
     r \<leftarrow> spmf_of_pmf (map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. chi)));
     e' \<leftarrow> spmf_of_pmf (map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. chi)));
     ((m0, m1), \<sigma>) \<leftarrow> fst \<A> (A, t, t0, M, v0, w);
     snd \<A> \<sigma> (enc encode cmp A t (if b then m1 else m0) r e') }"

text \<open>The IND-CPA game with the key from the generation.\<close>

definition cpa :: "bool \<Rightarrow> ('r, 'k, 'm, 'M, 'v, 'w, 'msg, 'cv, 'st) cpa_adversary \<Rightarrow> bool spmf" where
  "cpa b \<A> = do {
     A \<leftarrow> spmf_of_set UNIV;
     s0 \<leftarrow> spmf_of_pmf sec;
     e0 \<leftarrow> spmf_of_pmf err;
     (M, y) \<leftarrow> spmf_of_pmf (pair_pmf proj_gen mask);
     tail_game b \<A> A (A *v s0 + e0) M (hint M s0 e0 y) }"

definition cpa_adv :: "('r, 'k, 'm, 'M, 'v, 'w, 'msg, 'cv, 'st) cpa_adversary \<Rightarrow> real" where
  "cpa_adv \<A> = \<bar>spmf (cpa True \<A>) True - spmf (cpa False \<A>) True\<bar>"

text \<open>The same with dealer 0's public key contribution uniform, and independent of the (s0, e0)
  its hint is about.\<close>

definition cpa_ideal :: "bool \<Rightarrow> ('r, 'k, 'm, 'M, 'v, 'w, 'msg, 'cv, 'st) cpa_adversary \<Rightarrow> bool spmf" where
  "cpa_ideal b \<A> = do {
     A \<leftarrow> spmf_of_set UNIV;
     s0 \<leftarrow> spmf_of_pmf sec;
     e0 \<leftarrow> spmf_of_pmf err;
     u \<leftarrow> spmf_of_set UNIV;
     (M, y) \<leftarrow> spmf_of_pmf (pair_pmf proj_gen mask);
     tail_game b \<A> A u M (hint M s0 e0 y) }"

definition cpa_ideal_adv :: "('r, 'k, 'm, 'M, 'v, 'w, 'msg, 'cv, 'st) cpa_adversary \<Rightarrow> real" where
  "cpa_ideal_adv \<A> = \<bar>spmf (cpa_ideal True \<A>) True - spmf (cpa_ideal False \<A>) True\<bar>"

lemma cpa_is_hint_real: "cpa b \<A> = H.plain True (tail_game b \<A>)"
  by (simp add: cpa_def H.plain_def bind_spmf_const lossless_weight_spmfD del: bind_spmf_of_pmf)

lemma cpa_ideal_is_hint_rand: "cpa_ideal b \<A> = H.plain False (tail_game b \<A>)"
  by (simp add: cpa_ideal_def H.plain_def del: bind_spmf_of_pmf)

text \<open>IND-CPA with the hints public: at most the game without a hint about the key, plus the
  Hint-MLWE advantages of the two explicit reductions \<open>tail_game True \<A>\<close> and
  \<open>tail_game False \<A>\<close>.\<close>

theorem cpa_hint_mlwe:
  "cpa_adv \<A> \<le> cpa_ideal_adv \<A> + H.plain_adv (tail_game True \<A>) + H.plain_adv (tail_game False \<A>)"
  unfolding cpa_adv_def cpa_ideal_adv_def H.plain_adv_def cpa_is_hint_real cpa_ideal_is_hint_rand
  by linarith

end

end
