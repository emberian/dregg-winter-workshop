theory TSKE_E2E
  imports TSKE_Total
begin

text \<open>
  The end-to-end statement for pqtr-tske: the key generation as coded (rules R1 to R5 of
  docs/tske-composable-generation.md in the pqtr repository), composed with release after
  decision under adaptive corruption, with the slot KEM of kem.rs over a random oracle, against
  Module-LWE and Hint-MLWE.

  Three theories are joined.
  \<^item> \<open>TSKE_Compose_2f\<close>: generation and release are the release game with the ideal key
    generation \<open>tske_keygen\<close>, for any KEM.
  \<^item> \<open>TSKE_Total\<close>: with the Fujisaki-Okamoto KEM over a random function, that game is bounded
    by IND-CCA in the random-oracle model of an adversary that ends and whose queries are
    counted.
  \<^item> \<open>TSKE_CCA\<close>: IND-CCA of the slot KEM with keys from \<open>slot_keygen\<close>, against Module-LWE and
    Hint-MLWE.

  What is new here is the identification of the two key generations (\<open>keygen_eq\<close>). The session
  of \<open>TSKE_Compose\<close> shares a vector over a field 'f among the seats. The slot KEM is over a
  finite commutative ring 'r (in the code R_q = Z_q[X]/(X^256 + 1); the sharing is over Z_q,
  coefficient by coefficient). \<open>cfs\<close>, \<open>cfe\<close>, \<open>cfy\<close>, \<open>cfv\<close> are the coefficient maps of a
  secret, an error, a mask and a hint: bijections onto the functions from a finite index type
  into 'f. The honest dealer's vector is (s0, e0, y) in coefficients, a seat keeps its share of
  s0, and the public image of the vector is (t0, v0) = (A s0 + e0, hint M s0 e0 y) in
  coefficients; \<open>e2_lin\<close> says that this image is linear over 'f and \<open>e2_hint\<close> that every
  hint value is reached by some mask (for v0 = R (s0, e0) + y both hold).

  The other dealers. \<open>rest0 A M\<close> is everything the other dealers contribute and post. It is
  drawn after the public matrices and without the honest dealer's (t0, v0): by rule R1 the
  dealer set closes, and every dealer is committed, before any contribution or projection is
  visible. The sign of the honest contribution and the other dealers' part of the key
  (\<open>cs\<close>, \<open>tau\<close>, and \<open>vec_of\<close> for the secret) are functions of what is then public,
  including v0, as the sign rule needs. \<open>sel\<close> is a choice the adversary still has after t0 is
  public, with values in \<open>cands\<close>; under R1 there is none and \<open>cands\<close> is a single point.
\<close>

section \<open>The session of the slot key\<close>

definition j3 :: "('a \<Rightarrow> 'f) \<Rightarrow> ('b \<Rightarrow> 'f) \<Rightarrow> ('c \<Rightarrow> 'f) \<Rightarrow> ('a + 'b + 'c \<Rightarrow> 'f)" where
  "j3 a b c = case_sum a (case_sum b c)"

lemma j3_simps [simp]:
  "j3 a b c (Inl i) = a i" "j3 a b c (Inr (Inl j)) = b j" "j3 a b c (Inr (Inr l)) = c l"
  by (simp_all add: j3_def)

text \<open>The other dealers' data with the honest hint beside it: the public data that the sign and
  the offset are functions of.\<close>

definition slot_rest :: "((('r,'k::finite) vec,'m::finite) vec \<Rightarrow> 'M \<Rightarrow> 'w spmf)
    \<Rightarrow> (('r,'k) vec,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> ('w \<times> 'v) spmf" where
  "slot_rest rest0 A M v0 = map_spmf (\<lambda>w. (w, v0)) (rest0 A M)"

text \<open>The public parameters of a session: the slot matrix, the projection matrices, the other
  dealers.\<close>

definition slot_pgen :: "'M pmf \<Rightarrow> ((('r::finite,'k::finite) vec,'m::finite) vec \<Rightarrow> 'M \<Rightarrow> 'w spmf)
    \<Rightarrow> ((('r,'k) vec,'m) vec \<times> 'M \<times> 'w) spmf" where
  "slot_pgen proj_gen rest0 =
     bind_spmf (spmf_of_set UNIV) (\<lambda>A.
     bind_spmf (spmf_of_pmf proj_gen) (\<lambda>M.
     bind_spmf (rest0 A M) (\<lambda>w. return_spmf (A, M, w))))"

text \<open>The honest dealer's vector: secret, error and mask, in coefficients.\<close>

definition slot_kgen :: "'s pmf \<Rightarrow> 'e pmf \<Rightarrow> 'y pmf \<Rightarrow> ('s \<Rightarrow> ('ms \<Rightarrow> 'f)) \<Rightarrow> ('e \<Rightarrow> ('me \<Rightarrow> 'f)) \<Rightarrow> ('y \<Rightarrow> ('my \<Rightarrow> 'f))
    \<Rightarrow> ('ms + 'me + 'my \<Rightarrow> 'f) spmf" where
  "slot_kgen sec err msk cfs cfe cfy =
     bind_spmf (spmf_of_pmf sec) (\<lambda>s0.
     bind_spmf (spmf_of_pmf err) (\<lambda>e0.
     bind_spmf (spmf_of_pmf msk) (\<lambda>y. return_spmf (j3 (cfs s0) (cfe e0) (cfy y)))))"

text \<open>What a seat keeps: the coefficients of the secret.\<close>

definition slot_Ls :: "('ms + 'x \<Rightarrow> 'f) \<Rightarrow> ('ms \<Rightarrow> 'f)" where
  "slot_Ls k = (\<lambda>i. k (Inl i))"

text \<open>The public image: the contribution t0 = A s0 + e0 and the hint, in coefficients.\<close>

definition slot_LT :: "(('r::comm_ring_1,'k::finite) vec \<Rightarrow> ('ms \<Rightarrow> 'f)) \<Rightarrow> (('r,'m::finite) vec \<Rightarrow> ('me \<Rightarrow> 'f))
    \<Rightarrow> ('y \<Rightarrow> ('my \<Rightarrow> 'f)) \<Rightarrow> ('v \<Rightarrow> ('mv \<Rightarrow> 'f)) \<Rightarrow> ('M \<Rightarrow> ('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'y \<Rightarrow> 'v)
    \<Rightarrow> (('r,'k) vec,'m) vec \<times> 'M \<times> 'w \<Rightarrow> ('ms + 'me + 'my \<Rightarrow> 'f) \<Rightarrow> ('me + 'mv \<Rightarrow> 'f)" where
  "slot_LT cfs cfe cfy cfv hint \<pi> k =
     (let s = inv_into UNIV cfs (\<lambda>i. k (Inl i)); e = inv_into UNIV cfe (\<lambda>i. k (Inr (Inl i))); y = inv_into UNIV cfy (\<lambda>i. k (Inr (Inr i)))
      in case_sum (cfe (fst \<pi> *v s + e)) (cfv (hint (fst (snd \<pi>)) s e y)))"

text \<open>The public key of the slot, from the public parameters and the public image: the key
  t is the honest contribution under its sign plus the other dealers' part.\<close>

definition slot_ek :: "(('r::comm_ring_1,'m::finite) vec \<Rightarrow> ('me \<Rightarrow> 'f)) \<Rightarrow> ('v \<Rightarrow> ('mv \<Rightarrow> 'f))
    \<Rightarrow> ('w \<times> 'v \<Rightarrow> ('r,'m) vec \<Rightarrow> 'a) \<Rightarrow> ('w \<times> 'v \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('w \<times> 'v \<Rightarrow> 'a \<Rightarrow> ('r,'m) vec)
    \<Rightarrow> (('r,'k::finite) vec,'m) vec \<times> 'M \<times> 'w \<Rightarrow> ('me + 'mv \<Rightarrow> 'f) \<Rightarrow> ('r, 'k, 'm, 'M, 'v, 'w \<times> 'v) slot_pk" where
  "slot_ek cfe cfv sel cs tau \<pi> T =
     (let t0 = inv_into UNIV cfe (\<lambda>i. T (Inl i)); v0 = inv_into UNIV cfv (\<lambda>i. T (Inr i)); W = (snd (snd \<pi>), v0); a = sel W t0
      in (fst \<pi>, sg (cs W a) t0 + tau W a, t0, fst (snd \<pi>), v0, W))"

definition slot_pub :: "('r, 'k::finite, 'm::finite, 'M, 'v, 'w \<times> 'v) slot_pk \<Rightarrow> (('r,'k) vec,'m) vec \<times> 'M \<times> 'w" where
  "slot_pub ek = (fst ek, fst (snd (snd (snd ek))), fst (snd (snd (snd (snd (snd ek))))))"

definition slot_that :: "(('r,'m::finite) vec \<Rightarrow> ('me \<Rightarrow> 'f)) \<Rightarrow> ('v \<Rightarrow> ('mv \<Rightarrow> 'f))
    \<Rightarrow> ('r, 'k::finite, 'm, 'M, 'v, 'w \<times> 'v) slot_pk \<Rightarrow> ('me + 'mv \<Rightarrow> 'f)" where
  "slot_that cfe cfv ek = case_sum (cfe (fst (snd (snd ek)))) (cfv (fst (snd (snd (snd (snd ek))))))"

lemma spmf_of_pair_pmf_bind:
  "bind_spmf (spmf_of_pmf (pair_pmf p q)) f = bind_spmf (spmf_of_pmf p) (\<lambda>a. bind_spmf (spmf_of_pmf q) (\<lambda>b. f (a, b)))"
  by (simp add: bind_spmf_of_pmf pair_pmf_def bind_assoc_pmf bind_return_pmf)

section \<open>The locale\<close>

type_synonym ('r, 'k, 'cv, 'dg, 'msg) e2e_ct = "(('r,'k) vec \<times> 'cv) + 'dg \<times> 'msg"
type_synonym ('r, 'k, 'm, 'key) e2e_key = "'key + 'key \<times> (('r,'m) vec \<times> ('r,'k option) vec)"

locale tske_e2e =
  K: slot_kem_ct sec err proj_gen mask hint okh chi encode cmp "slot_rest rest0" sel cs tau decode dcmp tol good \<delta>
    "\<lambda>s0 e0 w. cfs s0" vec_of dgst kgen \<gamma> \<epsilon>k cands
  for sec :: "('r::{comm_ring_1,finite},'k::finite) vec pmf"
    and err :: "('r,'m::finite) vec pmf"
    and proj_gen :: "'M pmf"
    and mask :: "'y pmf"
    and hint :: "'M \<Rightarrow> ('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'y \<Rightarrow> 'v"
    and okh :: "'v \<Rightarrow> bool"
    and chi :: "'r pmf"
    and encode :: "'msg::finite \<Rightarrow> 'r"
    and cmp :: "'r \<Rightarrow> 'cv"
    and rest0 :: "(('r,'k) vec,'m) vec \<Rightarrow> 'M \<Rightarrow> 'w spmf"
    and sel :: "'w \<times> 'v \<Rightarrow> ('r,'m) vec \<Rightarrow> 'a"
    and cs :: "'w \<times> 'v \<Rightarrow> 'a \<Rightarrow> bool"
    and tau :: "'w \<times> 'v \<Rightarrow> 'a \<Rightarrow> ('r,'m) vec"
    and decode :: "'r \<Rightarrow> 'msg"
    and dcmp :: "'cv \<Rightarrow> 'r"
    and tol :: "'r \<Rightarrow> bool"
    and good :: "('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> bool"
    and \<delta> :: real
    and cfs :: "('r,'k) vec \<Rightarrow> ('ms::finite \<Rightarrow> 'f::{field,finite})"
    and vec_of :: "('r, 'k, 'm, 'M, 'v, 'w \<times> 'v) slot_pk \<Rightarrow> ('ms \<Rightarrow> 'f) \<Rightarrow> ('r,'k) vec"
    and dgst :: "('r, 'k, 'm, 'M, 'v, 'w \<times> 'v) slot_pk \<Rightarrow> 'dg::finite"
    and kgen :: "'key pmf"
    and \<gamma> \<epsilon>k :: real
    and cands :: "'a set" +
  fixes cfe :: "('r,'m) vec \<Rightarrow> ('me::finite \<Rightarrow> 'f)"
    and cfy :: "'y \<Rightarrow> ('my::finite \<Rightarrow> 'f)"
    and cfv :: "'v \<Rightarrow> ('mv::finite \<Rightarrow> 'f)"
    and f :: nat
    and pts :: "'f list"
    and slot_list :: "'val list"
    and \<kappa> :: nat
    and curious :: "nat set"
  assumes e2_bij: "bij cfs" "bij cfe" "bij cfy" "bij cfv"
    and e2_lin: "vlinear (slot_LT cfs cfe cfy cfv hint (\<pi> :: (('r,'k) vec,'m) vec \<times> 'M \<times> 'w))"
    and e2_hint: "surj (hint M s e)"
    and e2_rest: "lossless_spmf (rest0 A M)"
    and e2_slots: "distinct slot_list" "slot_list \<noteq> []"
    and e2_points: "distinct pts" "0 \<notin> set pts" "length pts = 3 * f + 1"
    and e2_curious: "card curious \<le> f" "finite curious"

text \<open>The session of \<open>TSKE_Compose_2f\<close> for these parameters: n = 3f + 1 seats, degree 2f, the
  seats of \<open>curious\<close> hand over everything they hold. The KEM of the session is a placeholder
  (its assumptions do not mention the KEM), at the types of the Fujisaki-Okamoto KEM with hash
  queries as decapsulation queries.\<close>

sublocale tske_e2e \<subseteq> X: tske_curious "slot_pgen proj_gen rest0" "slot_kgen sec err mask cfs cfe cfy"
    "slot_ek cfe cfv sel cs tau" slot_pub "slot_that cfe cfv" slot_Ls "slot_LT cfs cfe cfy cfv hint"
    "no_encaps :: ('r, 'k, 'm, 'M, 'v, 'w \<times> 'v) slot_pk \<Rightarrow> (('r, 'k, 'cv, 'dg, 'msg) e2e_ct \<times> ('r, 'k, 'm, 'key) e2e_key) spmf"
    "no_decaps :: ('r, 'k, 'm, 'M, 'v, 'w \<times> 'v) slot_pk \<Rightarrow> ('ms \<Rightarrow> 'f) \<Rightarrow> ('r, 'k, 'cv, 'dg, 'msg) e2e_ct \<Rightarrow> ('r, 'k, 'm, 'key) e2e_key option"
    "no_key :: ('r, 'k, 'm, 'key) e2e_key spmf" f pts slot_list \<kappa> curious
proof unfold_locales
  note inj_s = bij_is_inj[OF e2_bij(1)] and ie = bij_is_inj[OF e2_bij(2)] and iy = bij_is_inj[OF e2_bij(3)]
    and se = bij_is_surj[OF e2_bij(2)] and sv = bij_is_surj[OF e2_bij(4)]
  show "lossless_spmf (slot_pgen proj_gen rest0)" by (simp add: slot_pgen_def e2_rest)
  show "lossless_spmf (slot_kgen sec err mask cfs cfe cfy)" by (simp add: slot_kgen_def)
  show "vlinear (slot_Ls :: ('ms + 'me + 'my \<Rightarrow> 'f) \<Rightarrow> ('ms \<Rightarrow> 'f))" by (simp add: vlinear_def slot_Ls_def)
  show "vlinear (slot_LT cfs cfe cfy cfv hint \<pi>)" for \<pi> :: "(('r,'k) vec,'m) vec \<times> 'M \<times> 'w" by (rule e2_lin)
  show "surj (\<lambda>v. (slot_Ls v, slot_LT cfs cfe cfy cfv hint \<pi> v))" for \<pi> :: "(('r,'k) vec,'m) vec \<times> 'M \<times> 'w"
  proof -
    have ex: "\<exists>k. (slot_Ls k, slot_LT cfs cfe cfy cfv hint \<pi> k) = (\<sigma>, T)" for \<sigma> :: "'ms \<Rightarrow> 'f" and T :: "'me + 'mv \<Rightarrow> 'f"
    proof -
      define s where "s = inv_into UNIV cfs \<sigma>"
      define e where "e = inv_into UNIV cfe (\<lambda>i. T (Inl i)) - fst \<pi> *v s"
      obtain y where y: "hint (fst (snd \<pi>)) s e y = inv_into UNIV cfv (\<lambda>i. T (Inr i))"
        using surjD[OF e2_hint[of "fst (snd \<pi>)" s e], of "inv_into UNIV cfv (\<lambda>i. T (Inr i))"] by auto
      define k where "k = j3 \<sigma> (cfe e) (cfy y)"
      have s': "inv_into UNIV cfs (\<lambda>i. k (Inl i)) = s" by (simp add: k_def s_def)
      have e': "inv_into UNIV cfe (\<lambda>i. k (Inr (Inl i))) = e" by (simp add: k_def inv_f_f[OF ie])
      have y': "inv_into UNIV cfy (\<lambda>i. k (Inr (Inr i))) = y" by (simp add: k_def inv_f_f[OF iy])
      have t: "cfe (fst \<pi> *v s + e) = (\<lambda>i. T (Inl i))" by (simp add: e_def surj_f_inv_f[OF se])
      have v: "cfv (hint (fst (snd \<pi>)) s e y) = (\<lambda>i. T (Inr i))" by (simp add: y surj_f_inv_f[OF sv])
      have 1: "slot_Ls k = \<sigma>" by (simp add: slot_Ls_def k_def)
      have 2: "slot_LT cfs cfe cfy cfv hint \<pi> k = T"
        unfolding slot_LT_def Let_def s' e' y' t v by (rule ext) (simp split: sum.split)
      show ?thesis using 1 2 by blast
    qed
    show ?thesis unfolding surj_def
    proof
      fix y :: "('ms \<Rightarrow> 'f) \<times> ('me + 'mv \<Rightarrow> 'f)"
      from ex[of "fst y" "snd y"] show "\<exists>x. y = (slot_Ls x, slot_LT cfs cfe cfy cfv hint \<pi> x)" by auto
    qed
  qed
  show "slot_pub (slot_ek cfe cfv sel cs tau \<pi> t) = \<pi>" for \<pi> :: "(('r,'k) vec,'m) vec \<times> 'M \<times> 'w" and t
    by (simp add: slot_pub_def slot_ek_def Let_def)
  show "slot_that cfe cfv (slot_ek cfe cfv sel cs tau \<pi> t) = t" for \<pi> :: "(('r,'k) vec,'m) vec \<times> 'M \<times> 'w" and t
    by (rule ext) (simp add: slot_that_def slot_ek_def Let_def surj_f_inv_f[OF se] surj_f_inv_f[OF sv] split: sum.split)
qed (use e2_slots e2_points e2_curious in auto)

context tske_e2e
begin

text \<open>The key generation of the session is the key generation of the slot KEM.\<close>

theorem keygen_eq:
  "X.tske_keygen = slot_keygen sec err proj_gen mask hint (slot_rest rest0) sel cs tau (\<lambda>s0 e0 w. cfs s0)"
proof -
  note inj_s = bij_is_inj[OF e2_bij(1)] and ie = bij_is_inj[OF e2_bij(2)] and iy = bij_is_inj[OF e2_bij(3)]
    and iv = bij_is_inj[OF e2_bij(4)]
  have LT: "slot_LT cfs cfe cfy cfv hint (A, M, w) (j3 (cfs s0) (cfe e0) (cfy y))
      = case_sum (cfe (A *v s0 + e0)) (cfv (hint M s0 e0 y))" for A M and w :: 'w and s0 e0 y
    by (simp add: slot_LT_def Let_def inv_f_f[OF inj_s] inv_f_f[OF ie] inv_f_f[OF iy])
  have EK: "slot_ek cfe cfv sel cs tau (A, M, w) (case_sum (cfe t0) (cfv v0))
      = (A, sg (cs (w, v0) (sel (w, v0) t0)) t0 + tau (w, v0) (sel (w, v0) t0), t0, M, v0, (w, v0))" for A M w t0 v0
    by (simp add: slot_ek_def Let_def inv_f_f[OF ie] inv_f_f[OF iv])
  have LS: "slot_Ls (j3 a b c) = a" for a :: "'ms \<Rightarrow> 'f" and b :: "'me \<Rightarrow> 'f" and c :: "'my \<Rightarrow> 'f"
    by (simp add: slot_Ls_def)
  have "X.tske_keygen =
     bind_spmf (spmf_of_set UNIV) (\<lambda>A.
     bind_spmf (spmf_of_pmf proj_gen) (\<lambda>M.
     bind_spmf (rest0 A M) (\<lambda>w.
     bind_spmf (spmf_of_pmf sec) (\<lambda>s0.
     bind_spmf (spmf_of_pmf err) (\<lambda>e0.
     bind_spmf (spmf_of_pmf mask) (\<lambda>y.
       return_spmf ((A, sg (cs (w, hint M s0 e0 y) (sel (w, hint M s0 e0 y) (A *v s0 + e0))) (A *v s0 + e0)
                         + tau (w, hint M s0 e0 y) (sel (w, hint M s0 e0 y) (A *v s0 + e0)),
                     A *v s0 + e0, M, hint M s0 e0 y, (w, hint M s0 e0 y)), cfs s0)))))))"
    by (subst X.tske_keygen_def) (simp add: slot_pgen_def slot_kgen_def bind_spmf_assoc LT EK LS del: bind_spmf_of_pmf)
  also have "\<dots> = slot_keygen sec err proj_gen mask hint (slot_rest rest0) sel cs tau (\<lambda>s0 e0 w. cfs s0)"
    unfolding slot_keygen_def slot_rest_def spmf_of_pair_pmf_bind
    by (monad_simp add: bind_map_spmf o_def del: bind_spmf_of_pmf)
  finally show ?thesis .
qed

end

section \<open>The composed game with the slot KEM over a random oracle\<close>

text \<open>Sealed while undecided: the consensus refuses a step in which a seat decides the challenge
  value. \<open>U\<close> is the composed game of \<open>TSKE_Total\<close> for it.\<close>

sublocale tske_e2e \<subseteq> U: fo_composed "slot_keygen sec err proj_gen mask hint (slot_rest rest0) sel cs tau (\<lambda>s0 e0 w. cfs s0)"
    "slot_enc encode cmp" "\<lambda>pk sk c. TSKE_KEM.dec decode dcmp (vec_of pk sk) c" dgst kgen K.P.coins
    "3 * f + 1" "2 * f" "shamir_share pts (2 * f)" slot_list "slot_pgen proj_gen rest0" slot_pub
    X.tmu X.tview X.tres "\<lambda>_. True" X.tkp X.tssh X.topn X.taux X.tsopn X.ttr "{}" \<kappa>
    tinit "tstep f False" "\<lambda>st. tstate.corr st \<union> curious" "\<lambda>st. {(j, v). \<exists>r. pstate.dec (ps st j) = Some (r, v)}"
    "\<lambda>st s. \<forall>j. s \<notin> {v. \<exists>r. pstate.dec (ps st j) = Some (r, v)}" "tm_start_cur f curious"
  by (rule fo_composed.intro[OF X.c2.composed_release_axioms[unfolded keygen_eq]])
     (simp add: fo_composed_axioms_def X.taux_def lossless_iid)

text \<open>Sealed once decided otherwise: the challenge is for a value such that a different value
  has been decided, and no step is refused.\<close>

sublocale tske_e2e \<subseteq> O: fo_composed "slot_keygen sec err proj_gen mask hint (slot_rest rest0) sel cs tau (\<lambda>s0 e0 w. cfs s0)"
    "slot_enc encode cmp" "\<lambda>pk sk c. TSKE_KEM.dec decode dcmp (vec_of pk sk) c" dgst kgen K.P.coins
    "3 * f + 1" "2 * f" "shamir_share pts (2 * f)" slot_list "slot_pgen proj_gen rest0" slot_pub
    X.tmu X.tview X.tres "\<lambda>_. True" X.tkp X.tssh X.topn X.taux X.tsopn X.ttr "{}" \<kappa>
    tinit "tstep f False" "\<lambda>st. tstate.corr st \<union> curious" "\<lambda>st. {(j, v). \<exists>r. pstate.dec (ps st j) = Some (r, v)}"
    "\<lambda>st s. \<exists>i s'. s' \<in> {v. \<exists>r. pstate.dec (ps st i) = Some (r, v)} \<and> s \<noteq> s'" "tm_start_cur f curious"
  by (rule fo_composed.intro[OF X.c2o.composed_release_axioms[unfolded keygen_eq]])
     (simp add: fo_composed_axioms_def X.taux_def lossless_iid)

context tske_e2e
begin

text \<open>The bound of \<open>slot_cca_mlwe\<close> for the IND-CCA adversary \<open>\<R>\<close> with qG hash queries and qD
  decapsulation queries: twice the Module-LWE advantages of the ciphertext step (two for each
  candidate of \<open>sel\<close>) and the two Hint-MLWE advantages, and the four statistical terms.\<close>

definition cca_bound where
  "cca_bound \<R> (qG :: nat) (qD :: nat) =
     2 * ((\<Sum>a\<in>cands. mlwe.adv chi (K.T.ct_red a True (K.F.fo_reduction \<R>)) + mlwe.adv chi (K.T.ct_red a False (K.F.fo_reduction \<R>)))
          + K.C.H.plain_adv (K.C.tail_game True (K.F.fo_reduction \<R>)) + K.C.H.plain_adv (K.C.tail_game False (K.F.fo_reduction \<R>)))
     + 2 * real qG / real CARD('msg) + 2 * real qG * \<delta> + 2 * \<epsilon>k + 2 * real qD * \<gamma>"

lemma cca_bound:
  assumes "\<And>pk. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<R> pk)"
    and "\<And>pk. interaction_bounded_by' is_hash (\<R> pk) qG"
    and "\<And>pk. interaction_bounded_by' is_dec (\<R> pk) qD"
  shows "K.F.rom_cca_adv \<R> \<le> cca_bound \<R> qG qD"
  using K.slot_cca_mlwe[where \<A>=\<R> and qG=qG and qD=qD, OF assms] by (simp add: cca_bound_def)

text \<open>
  The end-to-end theorem, first form. The game \<open>U.rom_comp2_game True b \<sigma> \<P>\<close>:

  A random function G is drawn. Stage 1: one generation session per value of \<open>slot_list\<close>, each
  with its own public parameters (slot matrix, projection matrices, the other dealers'
  contributions), the honest dealer's vector (s0, e0, y) and its sharing at degree 2f among
  3f + 1 seats. The strategy \<open>\<sigma>\<close> corrupts seats one at a time (up to 2f, among them the seats of
  \<open>curious\<close>) and aborts sessions (each up to \<open>\<kappa>\<close> times; an aborted session is run again and its
  randomness is handed over); each move is a function of the public parameters and the rows
  of the seats corrupted so far. Then every session opens: the public image of every seat's
  row is published, and a seat keeps its share of s0. Stage 2: the adversary \<open>\<P>\<close> sees the
  openings and drives the Tendermint model on the slot keys, with the seats corrupted in
  stage 1 less the curious ones corrupted from the first state (if they are more than f the
  game has no output). It schedules every event, corrupts further seats, reads the kept shares
  of corrupted and curious seats and the share of value v of every seat that has decided v,
  gets the secret of every value other than the challenge, decapsulates under any slot key,
  queries G (a decapsulation query on \<open>Inr x\<close>), and gets one real-or-random challenge for a
  value that no seat has decided; a step in which a seat decides that value is refused.

  If every second stage of \<open>\<P>\<close> ends with probability 1, makes at most qD decapsulation queries
  and at most qG decapsulation and hash queries together, its advantage is at most the number
  of values times \<open>cca_bound\<close> for the explicit adversary \<open>U.comp_red \<sigma> \<P>\<close>.
\<close>

theorem tske_e2e_sealed_while_undecided:
  assumes ll: "\<And>\<iota> vs ops. plossless_gpv \<I>_full (\<P> \<iota> vs ops)"
    and qG: "\<And>\<iota> vs ops. interaction_bounded_by' (pdecq (\<lambda>_. True)) (\<P> \<iota> vs ops) qG"
    and qD: "\<And>\<iota> vs ops. interaction_bounded_by' (pdecq isl) (\<P> \<iota> vs ops) qD"
  shows "U.rom_comp2_adv True \<sigma> \<P> \<le> length slot_list * cca_bound (U.comp_red \<sigma> \<P>) qG qD"
proof -
  have "K.F.rom_cca_adv (U.comp_red \<sigma> \<P>) \<le> cca_bound (U.comp_red \<sigma> \<P>) qG qD"
    by (rule cca_bound) (rule U.comp_red_plossless[OF ll] U.comp_red_hash[OF qG] U.comp_red_dec[OF qD])+
  then have "length slot_list * K.F.rom_cca_adv (U.comp_red \<sigma> \<P>) \<le> length slot_list * cca_bound (U.comp_red \<sigma> \<P>) qG qD"
    by (rule mult_left_mono) simp
  then show ?thesis using U.rom_comp2_secure[of \<sigma> \<P>] by linarith
qed

text \<open>The second form: the challenge is for a value such that a different value has been
  decided, and no step is refused.\<close>

theorem tske_e2e_sealed_once_decided_otherwise:
  assumes ll: "\<And>\<iota> vs ops. plossless_gpv \<I>_full (\<P> \<iota> vs ops)"
    and qG: "\<And>\<iota> vs ops. interaction_bounded_by' (pdecq (\<lambda>_. True)) (\<P> \<iota> vs ops) qG"
    and qD: "\<And>\<iota> vs ops. interaction_bounded_by' (pdecq isl) (\<P> \<iota> vs ops) qD"
  shows "O.rom_comp2_adv False \<sigma> \<P> \<le> length slot_list * cca_bound (O.comp_red \<sigma> \<P>) qG qD"
proof -
  have "K.F.rom_cca_adv (O.comp_red \<sigma> \<P>) \<le> cca_bound (O.comp_red \<sigma> \<P>) qG qD"
    by (rule cca_bound) (rule O.comp_red_plossless[OF ll] O.comp_red_hash[OF qG] O.comp_red_dec[OF qD])+
  then have "length slot_list * K.F.rom_cca_adv (O.comp_red \<sigma> \<P>) \<le> length slot_list * cca_bound (O.comp_red \<sigma> \<P>) qG qD"
    by (rule mult_left_mono) simp
  moreover have "O.rom_comp2_adv False \<sigma> \<P> \<le> length slot_list * K.F.rom_cca_adv (O.comp_red \<sigma> \<P>)"
    by (rule O.rom_comp2_secure_unchecked) (erule (2) X.c2o.co_fresh_stable)
  ultimately show ?thesis by linarith
qed

end

section \<open>The assumptions have an instance\<close>

text \<open>One coefficient per part over GF(3329), no encryption noise: the secret s0 and the mask y
  are uniform, the error is 0, the hint is s0 + y, the key is t = A s0, every key is good and
  decryption never fails. Four seats at the points 1..4, f = 1, degree 2, two values, one
  re-run, seat 0 curious.\<close>

lemma bij_vec_nth: "bij (vec_nth :: ('a, 'n::finite) vec \<Rightarrow> 'n \<Rightarrow> 'a)"
  by (rule o_bij[where g=vec_lambda]) (simp_all add: fun_eq_iff)

lemma inv_vec_nth: "inv_into UNIV (vec_nth :: ('a, 'n::finite) vec \<Rightarrow> 'n \<Rightarrow> 'a) = vec_lambda"
  by (rule inv_equality) (simp_all add: fun_eq_iff)

lemma toy_slot_kem_ct:
  "slot_kem_ct (pmf_of_set (UNIV :: (gf3329, unit) vec set)) (return_pmf (0 :: (gf3329, unit) vec)) (return_pmf ())
     (pmf_of_set (UNIV :: (gf3329, unit) vec set))
     (\<lambda>(_ :: unit) (s :: (gf3329, unit) vec) (e :: (gf3329, unit) vec) (y :: (gf3329, unit) vec). s + y)
     (return_pmf (0 :: gf3329)) (\<lambda>m :: gf3329. m) (\<lambda>x. x)
     (slot_rest (\<lambda>_ _. return_spmf ())) (\<lambda>_ _. ()) (\<lambda>_ _. True) (\<lambda>_ _. 0)
     (\<lambda>w. w) (\<lambda>x. x) (\<lambda>w. w = 0) (\<lambda>(s :: (gf3329, unit) vec) (e :: (gf3329, unit) vec). e = 0) 0
     (\<lambda>s0 e0 w. vec_nth s0) (\<lambda>_ sk. vec_lambda sk) 1 0 (UNIV :: unit set)"
proof (unfold_locales, goal_cases)
  case 3
  show ?case unfolding measure_le_0_iff measure_spmf_zero_iff
    by (auto simp add: slot_keygen_def slot_rest_def sg_def set_spmf_bind_pmf)
qed (simp_all add: measure_pmf.prob_le_1)

interpretation toy_e2e: tske_e2e
  "pmf_of_set (UNIV :: (gf3329, unit) vec set)" "return_pmf (0 :: (gf3329, unit) vec)" "return_pmf ()"
  "pmf_of_set (UNIV :: (gf3329, unit) vec set)"
  "\<lambda>(_ :: unit) (s :: (gf3329, unit) vec) (e :: (gf3329, unit) vec) (y :: (gf3329, unit) vec). s + y" "\<lambda>_. True"
  "return_pmf (0 :: gf3329)" "\<lambda>m :: gf3329. m" "\<lambda>x. x"
  "\<lambda>_ _. return_spmf ()" "\<lambda>_ _. ()" "\<lambda>_ _. True" "\<lambda>_ _. 0"
  "\<lambda>w. w" "\<lambda>x. x" "\<lambda>w. w = 0" "\<lambda>(s :: (gf3329, unit) vec) (e :: (gf3329, unit) vec). e = 0" 0
  vec_nth "\<lambda>_ sk. vec_lambda sk" "\<lambda>_. ()" "return_pmf ()" 1 0 "UNIV :: unit set"
  vec_nth vec_nth vec_nth 1 "gf_points 4" "[False, True]" 1 "{0}"
proof (intro tske_e2e.intro tske_e2e_axioms.intro toy_slot_kem_ct, goal_cases)
  case (5 \<pi>)
  show ?case
    by (auto simp add: vlinear_def slot_LT_def Let_def inv_vec_nth fun_eq_iff matrix_vector_mult_def algebra_simps sum.distrib sum_distrib_left
        split: sum.split)
next
  case (6 M s e)
  show ?case by (rule surjI[where f="\<lambda>v. v - s"]) simp
qed (use gf_points[of 4] in \<open>simp_all add: bij_vec_nth\<close>)

end
