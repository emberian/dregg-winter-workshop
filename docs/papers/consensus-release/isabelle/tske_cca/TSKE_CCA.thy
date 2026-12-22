theory TSKE_CCA
  imports TSKE_Release.TSKE_KEM FO_Transform.FO_Transform
begin

text \<open>
  IND-CCA of the slot KEM of pqtr-tske (kem.rs) in the classical random-oracle model.

  \<^item> \<open>slot_kem\<close>: the slot encryption of \<open>TSKE_KEM\<close> with the key generation of its IND-CPA game
    is an instance of the Fujisaki-Okamoto locale \<open>fo_correct\<close>; \<open>slot_cca\<close> is the theorem of
    \<open>FO_Transform\<close> for it, with \<open>slot_cpa.cpa_hint_mlwe\<close> on the right.
  \<^item> \<open>slot_ct.ct_mlwe\<close>: the IND-CPA game with the honest dealer's contribution uniform is
    bounded by Module-LWE on the ciphertext (the game \<open>Lattice_Assumptions.mlwe\<close>), with two
    advantages for each candidate that the adversary's late choice \<open>sel\<close> can name.
  \<^item> \<open>slot_cca_mlwe\<close>: the two together.

  Classical queries only. Key generation is the ideal one of \<open>TSKE_KEM.slot_cpa\<close>;
  \<open>TSKE_E2E.keygen_eq\<close> shows that it is the key generation of the session of \<open>TSKE_Compose\<close>.
  Decryption takes the public key beside the secret (\<open>vec_of pk sk\<close>): the slot secret is the
  shared part under a sign and an offset that are public.
\<close>

section \<open>Tools\<close>

text \<open>The matrix of a ciphertext, \<open>atm A t\<close>, is uniform when A and t are.\<close>

definition unA :: "(('r::comm_ring_1,'m::finite) vec,'k::finite option) vec \<Rightarrow> (('r,'k) vec,'m) vec" where
  "unA B = (\<chi> j i. B $ Some i $ j)"

lemma atm_unA: "atm (unA B) (B $ None) = B"
  by (simp add: atm_def unA_def vec_eq_iff split: option.split)

lemma unA_atm [simp]: "unA (atm A t) = A"
  by (simp add: atm_def unA_def vec_eq_iff)

lemma atm_at_None [simp]: "atm A t $ None = t"
  by (simp add: atm_def)

lemma uniform_atm:
  fixes F :: "(('r::{comm_ring_1,finite},'m::finite) vec,'k::finite option) vec \<Rightarrow> 'x spmf"
  shows "bind_spmf (spmf_of_set UNIV) F
       = bind_spmf (spmf_of_set UNIV) (\<lambda>A. bind_spmf (spmf_of_set UNIV) (\<lambda>t. F (atm A t)))"
proof -
  let ?f = "\<lambda>At :: (('r,'k) vec,'m) vec \<times> ('r,'m) vec. atm (fst At) (snd At)"
  have inj: "inj ?f"
  proof (rule injI)
    fix x y assume e: "?f x = ?f y"
    have "fst x = fst y" using arg_cong[OF e, of unA] by simp
    moreover have "snd x = snd y" using arg_cong[OF e, of "\<lambda>B. B $ None"] by simp
    ultimately show "x = y" by (simp add: prod_eq_iff)
  qed
  have surj: "range ?f = UNIV"
  proof (rule surjI[where f="\<lambda>B. (unA B, B $ None)"])
    fix B show "?f (unA B, B $ None) = B" by (simp add: atm_unA)
  qed
  have "spmf_of_set UNIV = map_spmf ?f (spmf_of_set UNIV)" by (simp add: inj surj)
  also have "spmf_of_set (UNIV :: ((('r,'k) vec,'m) vec \<times> ('r,'m) vec) set) = pair_spmf (spmf_of_set UNIV) (spmf_of_set UNIV)"
    by (simp add: pair_spmf_of_set)
  finally show ?thesis
    by (simp add: pair_spmf_alt_def bind_map_spmf o_def bind_spmf_assoc)
qed

lemma sg_sg [simp]: "sg c (sg c x) = x"
  by (simp add: sg_def)

lemma bij_sg_shift:
  fixes \<tau> :: "'a::ab_group_add"
  shows "bij (\<lambda>t. sg c (t - \<tau>))"
  by (rule o_bij[where g="\<lambda>u. sg c u + \<tau>"]) (simp_all add: fun_eq_iff)

text \<open>A uniform sample hides the message it is packed with.\<close>

lemma pack_pad:
  fixes H :: "('r::{comm_ring_1,finite},'k::finite) vec \<times> 'cv \<Rightarrow> 'x spmf"
  shows "bind_spmf (spmf_of_set UNIV) (\<lambda>z. H (pack encode cmp z m))
       = bind_spmf (spmf_of_set UNIV) (\<lambda>z. H (pack encode cmp z m'))"
proof -
  define d :: "('r,'k option) vec" where "d = (\<chi> i. case i of None \<Rightarrow> encode m - encode m' | Some _ \<Rightarrow> 0)"
  have e: "pack encode cmp z m = pack encode cmp (z + d) m'" for z
    by (simp add: pack_def d_def vec_eq_iff)
  have "bij (\<lambda>z. z + d)" by (rule o_bij[where g="\<lambda>z. z - d"]) (simp_all add: fun_eq_iff)
  from bind_uniform_bij[OF this, of "\<lambda>z. H (pack encode cmp z m')"] show ?thesis by (simp add: e)
qed

section \<open>The slot KEM as an instance of the transformation\<close>

type_synonym ('r, 'k, 'm, 'M, 'v, 'w) slot_pk = "(('r,'k) vec,'m) vec \<times> ('r,'m) vec \<times> ('r,'m) vec \<times> 'M \<times> 'v \<times> 'w"

text \<open>The key generation of \<open>slot_cpa.cpa\<close>, with the secret key. The public key is
  everything the adversary of that game is given: (A, t, t0, M, v0, w). \<open>skf\<close> is the slot
  secret as the generation determines it (dealer 0's s0 under its sign plus the other dealers'
  parts, which \<open>rest\<close> made or which were committed).\<close>

definition slot_keygen :: "('r::{comm_ring_1,finite},'k::finite) vec pmf \<Rightarrow> ('r,'m::finite) vec pmf \<Rightarrow> 'M pmf \<Rightarrow> 'y pmf
    \<Rightarrow> ('M \<Rightarrow> ('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'y \<Rightarrow> 'v) \<Rightarrow> ((('r,'k) vec,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> 'w spmf)
    \<Rightarrow> ('w \<Rightarrow> ('r,'m) vec \<Rightarrow> 'a) \<Rightarrow> ('w \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('w \<Rightarrow> 'a \<Rightarrow> ('r,'m) vec)
    \<Rightarrow> (('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'w \<Rightarrow> 'sk) \<Rightarrow> (('r, 'k, 'm, 'M, 'v, 'w) slot_pk \<times> 'sk) spmf" where
  "slot_keygen sec err proj_gen msk hint rest sel cs tau skf =
     bind_spmf (spmf_of_set UNIV) (\<lambda>A.
     bind_spmf (spmf_of_pmf sec) (\<lambda>s0.
     bind_spmf (spmf_of_pmf err) (\<lambda>e0.
     bind_spmf (spmf_of_pmf (pair_pmf proj_gen msk)) (\<lambda>My.
     bind_spmf (rest A (fst My) (hint (fst My) s0 e0 (snd My))) (\<lambda>w.
       return_spmf ((A, sg (cs w (sel w (A *v s0 + e0))) (A *v s0 + e0) + tau w (sel w (A *v s0 + e0)),
                     A *v s0 + e0, fst My, hint (fst My) s0 e0 (snd My), w), skf s0 e0 w))))))"

definition slot_enc :: "('msg \<Rightarrow> 'r::comm_ring_1) \<Rightarrow> ('r \<Rightarrow> 'cv) \<Rightarrow> ('r, 'k::finite, 'm::finite, 'M, 'v, 'w) slot_pk \<Rightarrow> 'msg
    \<Rightarrow> ('r,'m) vec \<times> ('r,'k option) vec \<Rightarrow> ('r,'k) vec \<times> 'cv" where
  "slot_enc encode cmp pk msg coins = enc encode cmp (fst pk) (fst (snd pk)) msg (fst coins) (snd coins)"

text \<open>
  The assumptions beyond those of \<open>slot_cpa\<close> (none) and \<open>slot_pke\<close> (\<open>decode_tol\<close>, \<open>tail\<close>):

  \<open>ct_spread\<close>: no ciphertext is hit by an honest encryption with probability more than \<gamma>
  over the coins (HHK17 Section 2.1, \<gamma>-spread, as a probability). For this encryption
  u = (transpose of A) r + e1 determines e1 once r is fixed, so \<gamma> may be taken as the largest
  probability of \<open>chi\<close> to the power of the number of coefficients of e1; that calculation is
  not formalized, \<gamma> is a parameter.

  \<open>key_norm\<close>: the slot key is within the norm bound of the decryption-failure statement
  except with probability \<epsilon>k. The secret key decapsulation uses is \<open>vec_of pk sk\<close>, and the error
  it belongs to is t - A s (kem.rs, \<open>key_error\<close> and \<open>key_valid\<close>).
  \<open>TSKE_Signs.selected_key_short\<close> is the statement that gives this for the sign selection.
\<close>

locale slot_kem =
  C: slot_cpa sec err proj_gen mask hint ok chi encode cmp rest sel cs tau +
  P: slot_pke chi encode decode cmp dcmp tol good \<delta>
  for sec :: "('r::{comm_ring_1,finite},'k::finite) vec pmf"
    and err :: "('r,'m::finite) vec pmf"
    and proj_gen :: "'M pmf"
    and mask :: "'y pmf"
    and hint :: "'M \<Rightarrow> ('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'y \<Rightarrow> 'v"
    and ok :: "'v \<Rightarrow> bool"
    and chi :: "'r pmf"
    and encode :: "'msg::finite \<Rightarrow> 'r"
    and cmp :: "'r \<Rightarrow> 'cv"
    and rest :: "(('r,'k) vec,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> 'w spmf"
    and sel :: "'w \<Rightarrow> ('r,'m) vec \<Rightarrow> 'a"
    and cs :: "'w \<Rightarrow> 'a \<Rightarrow> bool"
    and tau :: "'w \<Rightarrow> 'a \<Rightarrow> ('r,'m) vec"
    and decode :: "'r \<Rightarrow> 'msg"
    and dcmp :: "'cv \<Rightarrow> 'r"
    and tol :: "'r \<Rightarrow> bool"
    and good :: "('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> bool"
    and \<delta> :: real +
  fixes skf :: "('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'w \<Rightarrow> 'sk"
    and vec_of :: "('r, 'k, 'm, 'M, 'v, 'w) slot_pk \<Rightarrow> 'sk \<Rightarrow> ('r,'k) vec"
    and dgst :: "('r, 'k, 'm, 'M, 'v, 'w) slot_pk \<Rightarrow> 'dg::finite"
    and kgen :: "'key pmf"
    and \<gamma> \<epsilon>k :: real
  assumes \<delta>_nonneg: "0 \<le> \<delta>"
    and ct_spread: "measure_pmf.prob (pair_pmf (map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. chi))) (map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. chi))))
         {coins. enc encode cmp (A :: (('r,'k) vec,'m) vec) t msg (fst coins) (snd coins) = c} \<le> \<gamma>"
    and key_norm: "measure (measure_spmf (slot_keygen sec err proj_gen mask hint rest sel cs tau skf))
         {ks. \<not> good (vec_of (fst ks) (snd ks)) (fst (snd (fst ks)) - fst (fst ks) *v vec_of (fst ks) (snd ks))} \<le> \<epsilon>k"
begin

sublocale F: fo_correct "slot_keygen sec err proj_gen mask hint rest sel cs tau skf" "slot_enc encode cmp"
  "\<lambda>pk sk c. dec decode dcmp (vec_of pk sk) c" dgst kgen P.coins
  "\<lambda>pk sk. good (vec_of pk sk) (fst (snd pk) - fst pk *v vec_of pk sk)" \<delta> \<gamma> \<epsilon>k
proof (unfold_locales, goal_cases)
  case (1 pk sk m)
  have "{r. dec decode dcmp (vec_of pk sk) (slot_enc encode cmp pk m r) \<noteq> m}
      = {(r, e'). dec decode dcmp (vec_of pk sk)
          (enc encode cmp (fst pk) (fst pk *v vec_of pk sk + (fst (snd pk) - fst pk *v vec_of pk sk)) m r e') \<noteq> m}"
    by (auto simp add: slot_enc_def)
  then show ?case using P.decryption_failure[OF 1, of "fst pk" m] by simp
next
  case 2 show ?case by (rule \<delta>_nonneg)
next
  case (3 pk m c)
  show ?case using ct_spread[of "fst pk" "fst (snd pk)" m c] by (simp add: slot_enc_def)
next
  case 4 show ?case by (rule key_norm)
qed

text \<open>The IND-CPA game of the transformation is the IND-CPA game of \<open>TSKE_KEM\<close>.\<close>

lemma cpa_eq: "F.cpa b \<B> = C.cpa b \<B>"
  unfolding F.cpa_def C.cpa_def C.tail_game_def
  by (simp add: slot_keygen_def slot_enc_def bind_pair_pmf split_def Let_def bind_spmf_assoc del: bind_spmf_of_pmf)

text \<open>
  IND-CCA of the slot KEM. \<open>\<A>\<close> makes at most qG hash queries and qD decapsulation queries and
  ends with probability 1. On the right: the IND-CPA game with dealer 0's contribution uniform,
  and the two Hint-MLWE advantages (game without redraw) of \<open>cpa_hint_mlwe\<close>, all for the
  explicit adversary \<open>F.fo_reduction \<A>\<close>; then the guessing, correctness and spread terms.
\<close>

theorem slot_cca:
  assumes ll: "\<And>pk. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<A> pk)"
    and qG: "\<And>pk. interaction_bounded_by' is_hash (\<A> pk) qG"
    and qD: "\<And>pk. interaction_bounded_by' is_dec (\<A> pk) qD"
  shows "F.rom_cca_adv \<A> \<le> 2 * (C.cpa_ideal_adv (F.fo_reduction \<A>)
          + C.H.plain_adv (C.tail_game True (F.fo_reduction \<A>)) + C.H.plain_adv (C.tail_game False (F.fo_reduction \<A>)))
        + 2 * qG / CARD('msg) + 2 * qG * \<delta> + 2 * \<epsilon>k + 2 * qD * \<gamma>"
proof -
  have "F.cpa_adv (F.fo_reduction \<A>) = C.cpa_adv (F.fo_reduction \<A>)"
    by (simp add: F.cpa_adv_def C.cpa_adv_def cpa_eq)
  then show ?thesis
    using F.fo_cca[where \<A>=\<A> and qG=qG and qD=qD, OF ll qG qD] C.cpa_hint_mlwe[of "F.fo_reduction \<A>"] by simp
qed

end

section \<open>The ciphertext step: Module-LWE\<close>

text \<open>
  In \<open>slot_cpa.cpa_ideal\<close> dealer 0's contribution u to the public key is uniform, and the key
  is t = +-u + \<open>tau w a\<close> for the candidate a = \<open>sel w u\<close> that the adversary names after seeing
  u. For each fixed candidate a the key is uniform, and the ciphertext is one Module-LWE sample
  under the matrix \<open>atm A t\<close> with the secret r. The adversary picks one of several uniform
  keys, so the reduction is one distinguisher per candidate (it answers False unless the
  adversary names its candidate), and there are two per candidate, for the two messages.
  \<open>cands\<close> is the set of candidates.
\<close>

locale slot_ct = slot_cpa sec err proj_gen mask hint ok chi encode cmp rest sel cs tau
  for sec :: "('r::{comm_ring_1,finite},'k::finite) vec pmf"
    and err :: "('r,'m::finite) vec pmf"
    and proj_gen :: "'M pmf"
    and mask :: "'y pmf"
    and hint :: "'M \<Rightarrow> ('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'y \<Rightarrow> 'v"
    and ok :: "'v \<Rightarrow> bool"
    and chi :: "'r pmf"
    and encode :: "'msg \<Rightarrow> 'r"
    and cmp :: "'r \<Rightarrow> 'cv"
    and rest :: "(('r,'k) vec,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> 'w spmf"
    and sel :: "'w \<Rightarrow> ('r,'m) vec \<Rightarrow> 'a"
    and cs :: "'w \<Rightarrow> 'a \<Rightarrow> bool"
    and tau :: "'w \<Rightarrow> 'a \<Rightarrow> ('r,'m) vec" +
  fixes cands :: "'a set"
  assumes fin_cands: "finite cands"
    and sel_cands: "sel w t0 \<in> cands"
begin

text \<open>The game after the key is fixed, for the candidate a: the adversary's two stages on the
  packed sample z, or False if the adversary names another candidate.\<close>

definition ct_core :: "'a \<Rightarrow> bool \<Rightarrow> ('r, 'k, 'm, 'M, 'v, 'w, 'msg, 'cv, 'st) cpa_adversary
    \<Rightarrow> (('r,'k) vec,'m) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> 'w \<Rightarrow> ('r,'k option) vec \<Rightarrow> bool spmf" where
  "ct_core a b \<A> A t u M v0 w z = (if sel w u = a
     then bind_spmf (fst \<A> (A, t, u, M, v0, w)) (\<lambda>p. snd \<A> (snd p) (pack encode cmp z (if b then snd (fst p) else fst (fst p))))
     else return_spmf False)"

text \<open>The Module-LWE distinguisher for candidate a and bit b. It is given the matrix B (the
  transpose of A with the row t added) and a vector z; it makes the rest of the key generation
  itself and sets dealer 0's contribution so that the key for candidate a is t.\<close>

definition ct_red :: "'a \<Rightarrow> bool \<Rightarrow> ('r, 'k, 'm, 'M, 'v, 'w, 'msg, 'cv, 'st) cpa_adversary
    \<Rightarrow> (('r,'m) vec,'k option) vec \<Rightarrow> ('r,'k option) vec \<Rightarrow> bool spmf" where
  "ct_red a b \<A> B z =
     bind_spmf (spmf_of_pmf sec) (\<lambda>s0.
     bind_spmf (spmf_of_pmf err) (\<lambda>e0.
     bind_spmf (spmf_of_pmf (pair_pmf proj_gen mask)) (\<lambda>My.
     bind_spmf (rest (unA B) (fst My) (hint (fst My) s0 e0 (snd My))) (\<lambda>w.
       ct_core a b \<A> (unA B) (B $ None) (sg (cs w a) (B $ None - tau w a)) (fst My) (hint (fst My) s0 e0 (snd My)) w z))))"

abbreviation (input) vecs :: "('r,'n::finite) vec spmf" where
  "vecs \<equiv> spmf_of_pmf (map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. chi)))"

text \<open>The game for candidate a with the samples in a fixed order.\<close>

definition ct_game :: "'a \<Rightarrow> bool \<Rightarrow> ('r, 'k, 'm, 'M, 'v, 'w, 'msg, 'cv, 'st) cpa_adversary \<Rightarrow> bool spmf" where
  "ct_game a b \<A> =
     bind_spmf (spmf_of_set UNIV) (\<lambda>A.
     bind_spmf (spmf_of_pmf sec) (\<lambda>s0.
     bind_spmf (spmf_of_pmf err) (\<lambda>e0.
     bind_spmf (spmf_of_pmf (pair_pmf proj_gen mask)) (\<lambda>My.
     bind_spmf (rest A (fst My) (hint (fst My) s0 e0 (snd My))) (\<lambda>w.
     bind_spmf (spmf_of_set UNIV) (\<lambda>u.
     bind_spmf vecs (\<lambda>r.
     bind_spmf vecs (\<lambda>e'.
       ct_core a b \<A> A (sg (cs w a) u + tau w a) u (fst My) (hint (fst My) s0 e0 (snd My)) w
         (atm A (sg (cs w a) u + tau w a) *v r + e')))))))))"

lemma core_sum:
  "spmf (bind_spmf (fst \<A> (A, sg (cs w (sel w u)) u + tau w (sel w u), u, M, v0, w))
          (\<lambda>p. snd \<A> (snd p) (enc encode cmp A (sg (cs w (sel w u)) u + tau w (sel w u)) (if b then snd (fst p) else fst (fst p)) r e'))) True
   = (\<Sum>a\<in>cands. spmf (ct_core a b \<A> A (sg (cs w a) u + tau w a) u M v0 w (atm A (sg (cs w a) u + tau w a) *v r + e')) True)"
proof -
  have "(\<Sum>a\<in>cands. spmf (ct_core a b \<A> A (sg (cs w a) u + tau w a) u M v0 w (atm A (sg (cs w a) u + tau w a) *v r + e')) True)
      = (\<Sum>a\<in>cands. if sel w u = a
          then spmf (bind_spmf (fst \<A> (A, sg (cs w a) u + tau w a, u, M, v0, w))
            (\<lambda>p. snd \<A> (snd p) (enc encode cmp A (sg (cs w a) u + tau w a) (if b then snd (fst p) else fst (fst p)) r e'))) True
          else 0)"
    by (rule sum.cong[OF refl]) (simp add: ct_core_def enc_def)
  also have "\<dots> = spmf (bind_spmf (fst \<A> (A, sg (cs w (sel w u)) u + tau w (sel w u), u, M, v0, w))
          (\<lambda>p. snd \<A> (snd p) (enc encode cmp A (sg (cs w (sel w u)) u + tau w (sel w u)) (if b then snd (fst p) else fst (fst p)) r e'))) True"
    by (simp add: sum.delta'[OF fin_cands] sel_cands)
  finally show ?thesis ..
qed

lemma ideal_sum: "spmf (cpa_ideal b \<A>) True = (\<Sum>a\<in>cands. spmf (ct_game a b \<A>) True)"
proof -
  have "cpa_ideal b \<A> =
     bind_spmf (spmf_of_set UNIV) (\<lambda>A.
     bind_spmf (spmf_of_pmf sec) (\<lambda>s0.
     bind_spmf (spmf_of_pmf err) (\<lambda>e0.
     bind_spmf (spmf_of_pmf (pair_pmf proj_gen mask)) (\<lambda>My.
     bind_spmf (rest A (fst My) (hint (fst My) s0 e0 (snd My))) (\<lambda>w.
     bind_spmf (spmf_of_set UNIV) (\<lambda>u.
     bind_spmf vecs (\<lambda>r.
     bind_spmf vecs (\<lambda>e'.
       bind_spmf (fst \<A> (A, sg (cs w (sel w u)) u + tau w (sel w u), u, fst My, hint (fst My) s0 e0 (snd My), w))
          (\<lambda>p. snd \<A> (snd p) (enc encode cmp A (sg (cs w (sel w u)) u + tau w (sel w u)) (if b then snd (fst p) else fst (fst p)) r e'))))))))))"
    by (monad_simp add: cpa_ideal_def tail_game_def split_def Let_def del: bind_spmf_of_pmf)
  then show ?thesis unfolding ct_game_def by (simp only:) (intro spmf_bind_sum core_sum)
qed

lemma game_real: "ct_game a b \<A> = mlwe.real_game chi (ct_red a b \<A>)"
proof -
  have shift: "bind_spmf (spmf_of_set UNIV) (\<lambda>u. bind_spmf vecs (\<lambda>r. bind_spmf vecs (\<lambda>e'.
        ct_core a b \<A> A (sg (cs w a) u + tau w a) u M v0 w (atm A (sg (cs w a) u + tau w a) *v r + e'))))
      = bind_spmf (spmf_of_set UNIV) (\<lambda>t. bind_spmf vecs (\<lambda>r. bind_spmf vecs (\<lambda>e'.
        ct_core a b \<A> A t (sg (cs w a) (t - tau w a)) M v0 w (atm A t *v r + e'))))" for A M v0 w
    using bind_uniform_bij[OF bij_sg_shift[of "cs w a" "tau w a"],
        of "\<lambda>u. bind_spmf vecs (\<lambda>r. bind_spmf vecs (\<lambda>e'. ct_core a b \<A> A (sg (cs w a) u + tau w a) u M v0 w (atm A (sg (cs w a) u + tau w a) *v r + e')))"]
    by simp
  have "ct_game a b \<A> =
     bind_spmf (spmf_of_set UNIV) (\<lambda>A.
     bind_spmf (spmf_of_pmf sec) (\<lambda>s0.
     bind_spmf (spmf_of_pmf err) (\<lambda>e0.
     bind_spmf (spmf_of_pmf (pair_pmf proj_gen mask)) (\<lambda>My.
     bind_spmf (rest A (fst My) (hint (fst My) s0 e0 (snd My))) (\<lambda>w.
     bind_spmf (spmf_of_set UNIV) (\<lambda>t.
     bind_spmf vecs (\<lambda>r.
     bind_spmf vecs (\<lambda>e'.
       ct_core a b \<A> A t (sg (cs w a) (t - tau w a)) (fst My) (hint (fst My) s0 e0 (snd My)) w (atm A t *v r + e')))))))))"
    unfolding ct_game_def
    by (simp only: shift)
  also have "\<dots> = mlwe.real_game chi (ct_red a b \<A>)"
    unfolding mlwe.real_game_def ct_red_def
    by (subst uniform_atm) (monad_simp del: bind_spmf_of_pmf)
  finally show ?thesis .
qed

lemma core_rand:
  "bind_spmf (spmf_of_set UNIV) (\<lambda>z. ct_core a True \<A> A t u M v0 w z)
   = bind_spmf (spmf_of_set UNIV) (\<lambda>z. ct_core a False \<A> A t u M v0 w z)"
  by (cases "sel w u = a")
     (simp_all add: ct_core_def bind_commute_spmf[of "spmf_of_set UNIV"], rule bind_spmf_cong[OF refl], rule pack_pad)

lemma rand_eq: "mlwe.rand_game (ct_red a True \<A>) = mlwe.rand_game (ct_red a False \<A>)"
proof -
  have n: "mlwe.rand_game (ct_red a b \<A>) =
     bind_spmf (spmf_of_set UNIV) (\<lambda>B.
     bind_spmf (spmf_of_pmf sec) (\<lambda>s0.
     bind_spmf (spmf_of_pmf err) (\<lambda>e0.
     bind_spmf (spmf_of_pmf (pair_pmf proj_gen mask)) (\<lambda>My.
     bind_spmf (rest (unA B) (fst My) (hint (fst My) s0 e0 (snd My))) (\<lambda>w.
     bind_spmf (spmf_of_set UNIV) (\<lambda>z.
       ct_core a b \<A> (unA B) (B $ None) (sg (cs w a) (B $ None - tau w a)) (fst My) (hint (fst My) s0 e0 (snd My)) w z))))))" for b
    unfolding mlwe.rand_game_def ct_red_def by (monad_simp del: bind_spmf_of_pmf)
  show ?thesis unfolding n by (simp only: core_rand)
qed

text \<open>
  The IND-CPA game with dealer 0's contribution uniform against Module-LWE: the game
  \<open>Lattice_Assumptions.mlwe\<close> with the matrix of a ciphertext (one row per coefficient of u and
  one for v, one column per coordinate of the encryption randomness r), secret and error from
  \<open>chi\<close>.
\<close>

theorem ct_mlwe:
  "cpa_ideal_adv \<A> \<le> (\<Sum>a\<in>cands. mlwe.adv chi (ct_red a True \<A>) + mlwe.adv chi (ct_red a False \<A>))"
proof -
  have "cpa_ideal_adv \<A> = \<bar>\<Sum>a\<in>cands. spmf (mlwe.real_game chi (ct_red a True \<A>)) True - spmf (mlwe.real_game chi (ct_red a False \<A>)) True\<bar>"
    by (simp add: cpa_ideal_adv_def ideal_sum game_real sum_subtractf)
  also have "\<dots> \<le> (\<Sum>a\<in>cands. \<bar>spmf (mlwe.real_game chi (ct_red a True \<A>)) True - spmf (mlwe.real_game chi (ct_red a False \<A>)) True\<bar>)"
    by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>a\<in>cands. mlwe.adv chi (ct_red a True \<A>) + mlwe.adv chi (ct_red a False \<A>))"
    by (rule sum_mono) (simp add: mlwe.adv_def rand_eq)
  finally show ?thesis .
qed

end

text \<open>Every finite set of choices is an instance: the set of all of them.\<close>

lemma slot_ct_UNIV: "slot_ct (sel :: 'w \<Rightarrow> ('r::{comm_ring_1,finite},'m::finite) vec \<Rightarrow> 'a::finite) UNIV"
  by unfold_locales simp_all

section \<open>IND-CCA of the slot KEM under Hint-MLWE and Module-LWE\<close>

locale slot_kem_ct =
  slot_kem sec err proj_gen mask hint ok chi encode cmp rest sel cs tau decode dcmp tol good \<delta> skf vec_of dgst kgen \<gamma> \<epsilon>k +
  T: slot_ct sec err proj_gen mask hint ok chi encode cmp rest sel cs tau cands
  for sec :: "('r::{comm_ring_1,finite},'k::finite) vec pmf"
    and err :: "('r,'m::finite) vec pmf"
    and proj_gen :: "'M pmf"
    and mask :: "'y pmf"
    and hint :: "'M \<Rightarrow> ('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'y \<Rightarrow> 'v"
    and ok :: "'v \<Rightarrow> bool"
    and chi :: "'r pmf"
    and encode :: "'msg::finite \<Rightarrow> 'r"
    and cmp :: "'r \<Rightarrow> 'cv"
    and rest :: "(('r,'k) vec,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> 'w spmf"
    and sel :: "'w \<Rightarrow> ('r,'m) vec \<Rightarrow> 'a"
    and cs :: "'w \<Rightarrow> 'a \<Rightarrow> bool"
    and tau :: "'w \<Rightarrow> 'a \<Rightarrow> ('r,'m) vec"
    and decode :: "'r \<Rightarrow> 'msg"
    and dcmp :: "'cv \<Rightarrow> 'r"
    and tol :: "'r \<Rightarrow> bool"
    and good :: "('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> bool"
    and \<delta> :: real
    and skf :: "('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'w \<Rightarrow> 'sk"
    and vec_of :: "('r, 'k, 'm, 'M, 'v, 'w) slot_pk \<Rightarrow> 'sk \<Rightarrow> ('r,'k) vec"
    and dgst :: "('r, 'k, 'm, 'M, 'v, 'w) slot_pk \<Rightarrow> 'dg::finite"
    and kgen :: "'key pmf"
    and \<gamma> \<epsilon>k :: real
    and cands :: "'a set"
begin

text \<open>
  One statement. For an adversary against the slot KEM with at most qG hash queries and qD
  decapsulation queries, ending with probability 1, and with \<open>\<B>\<close> the explicit IND-CPA
  adversary \<open>F.fo_reduction \<A>\<close>:

    IND-CCA advantage \<le> 2 * ( sum over the candidates a of the two Module-LWE advantages
                                 of \<open>ct_red a True \<B>\<close> and \<open>ct_red a False \<B>\<close>
                               + the two Hint-MLWE advantages of \<open>tail_game True \<B>\<close>, \<open>tail_game False \<B>\<close> )
                         + 2 qG / |messages| + 2 qG \<delta> + 2 \<epsilon>k + 2 qD \<gamma>.
\<close>

theorem slot_cca_mlwe:
  assumes ll: "\<And>pk. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<A> pk)"
    and qG: "\<And>pk. interaction_bounded_by' is_hash (\<A> pk) qG"
    and qD: "\<And>pk. interaction_bounded_by' is_dec (\<A> pk) qD"
  shows "F.rom_cca_adv \<A> \<le> 2 * ((\<Sum>a\<in>cands. mlwe.adv chi (T.ct_red a True (F.fo_reduction \<A>)) + mlwe.adv chi (T.ct_red a False (F.fo_reduction \<A>)))
          + C.H.plain_adv (C.tail_game True (F.fo_reduction \<A>)) + C.H.plain_adv (C.tail_game False (F.fo_reduction \<A>)))
        + 2 * qG / CARD('msg) + 2 * qG * \<delta> + 2 * \<epsilon>k + 2 * qD * \<gamma>"
  using slot_cca[where \<A>=\<A> and qG=qG and qD=qD, OF ll qG qD] T.ct_mlwe[of "F.fo_reduction \<A>"] by simp

end

section \<open>The assumptions have an instance\<close>

text \<open>No noise, one dealer, nothing else: the key is t = A s0, the error is 0, every key is
  good, decryption never fails (\<delta> = 0, \<epsilon>k = 0), and \<gamma> = 1. The secret key is kept as a
  function into the field, the form in which the release theorem shares it.\<close>

interpretation toy_kem: slot_kem_ct
  "return_pmf (0 :: (gf3329, unit) vec)" "return_pmf (0 :: (gf3329, unit) vec)" "return_pmf ()" "return_pmf ()"
  "\<lambda>_ _ _ _. ()" "\<lambda>_. True" "return_pmf (0 :: gf3329)" "\<lambda>m :: gf3329. m" "\<lambda>x. x"
  "\<lambda>_ _ _. return_spmf ()" "\<lambda>_ _. ()" "\<lambda>_ _. True" "\<lambda>_ _. 0"
  "\<lambda>w. w" "\<lambda>x. x" "\<lambda>w. w = 0" "\<lambda>(s :: (gf3329, unit) vec) (e :: (gf3329, unit) vec). e = 0" 0
  "\<lambda>s0 _ _ (_ :: unit). s0 $ ()" "\<lambda>_ sk. \<chi> _. sk ()" "\<lambda>_. ()" "return_pmf ()" 1 0 "UNIV :: unit set"
proof (unfold_locales, goal_cases)
  case (1 w msg)
  then show ?case by simp
next
  case (2 s e A msg)
  have r: "map_pmf vec_lambda (Pi_pmf UNIV 0 (\<lambda>_. return_pmf (0 :: gf3329))) = return_pmf (0 :: (gf3329, 'z::finite) vec)"
    by (simp add: Pi_pmf_return_pmf vec_eq_iff zero_vec_def)
  have "noise (\<lambda>m :: gf3329. m) (\<lambda>x. x) (\<lambda>x. x) A s e msg (\<chi> _. 0) (\<chi> _. 0) = 0"
    using 2 by (simp add: noise_def Let_def ip_def)
  then show ?case by (simp add: r pair_pmf_def bind_return_pmf zero_vec_def)
next
  case 5
  have "measure (measure_spmf (slot_keygen (return_pmf (0 :: (gf3329, unit) vec)) (return_pmf (0 :: (gf3329, unit) vec)) (return_pmf ()) (return_pmf ())
          (\<lambda>_ _ _ _. ()) (\<lambda>_ _ _. return_spmf ()) (\<lambda>_ _. ()) (\<lambda>_ _. True) (\<lambda>_ _. 0) (\<lambda>s0 _ _ (_ :: unit). s0 $ ())))
        {ks. \<not> fst (snd (fst ks)) - fst (fst ks) *v (\<chi> _. snd ks ()) = 0} = 0"
    unfolding measure_spmf_zero_iff by (auto simp add: slot_keygen_def sg_def zero_vec_def[symmetric])
  then show ?case by simp
qed (simp_all add: measure_pmf.prob_le_1)

end
