theory TSKE_E2E_Signs
  imports TSKE_E2E
begin

text \<open>
  The key-norm term \<open>\<epsilon>k\<close> of \<open>slot_kem\<close> from the sign rule of dkg.rs, inside the key generation
  that the end-to-end theorem is about.

  \<open>slot_kem.key_norm\<close> asks that the slot key be within the norm bound of the
  decryption-failure statement except with probability \<open>\<epsilon>k\<close>, over \<open>slot_keygen\<close>. Here the
  parameters of \<open>slot_keygen\<close> that \<open>TSKE_E2E\<close> leaves open are the ones of the code:

  \<^item> D dealers. Dealer 0 is the honest one of the session, with contribution (s0, e0) and mask
    y. The others' contributions and masks are \<open>oth A\<close>: any distribution, given the slot
    matrix A, and drawn before the projection matrix M (they are committed before M exists).
  \<^item> N candidate sign vectors \<open>eps c\<close>, fixed before M.
  \<^item> Every dealer publishes \<open>proj M x y\<close>. The slot takes the first candidate whose signed sum
    of the published projections is \<open>small\<close> (\<open>chW\<close>; it is computed from public data, the
    honest dealer's projection v0 included). The key is the signed sum of the contributions:
    public part \<open>sg (eps c 0) t0 + stau\<close>, secret \<open>svec\<close>.
  \<^item> If no candidate passes, generation ends without a pool. The model then keeps the honest
    dealer's own contribution as the key, which is within the bound (\<open>honest_good\<close>); nothing
    is encrypted to a slot without a pool.

  \<open>key_norm_signs\<close>: the key is outside the bound with probability at most N \<epsilon>, where \<open>\<epsilon>\<close> is
  the error of the detection lemma (\<open>projection_proof.sound\<close>, an assumption). It is
  \<open>TSKE_Signs.selected_key_short\<close> averaged over the rest of the key generation, and it is the
  statement \<open>key_norm\<close> of \<open>slot_kem\<close> for these parameters with \<open>\<epsilon>k = N \<epsilon>\<close>.

  M is an independent draw here. \<open>TSKE_E2E_Grind\<close> has the statement for M the answer of a
  random oracle on a board that the adversary chooses after seeing other answers.
\<close>

section \<open>Signed sums: one term set apart, and pairs\<close>

lemma ssum_split0:
  fixes a :: "'a::ab_group_add"
  assumes "0 < D"
  shows "ssum D e (\<lambda>j. if j = 0 then a else g j) = sg (e 0) a + ssum D e (\<lambda>j. if j = 0 then 0 else g j)"
  using assms
proof (induction D)
  case 0 then show ?case by simp
next
  case (Suc D)
  show ?case
  proof (cases "D = 0")
    case True then show ?thesis by (simp add: ssum_Suc sg_def)
  next
    case False
    then have "0 < D" by simp
    from Suc.IH[OF this] show ?thesis using False by (simp add: ssum_Suc algebra_simps)
  qed
qed

lemma ssum_pair:
  fixes a :: "nat \<Rightarrow> 'a::ab_group_add" and b :: "nat \<Rightarrow> 'b::ab_group_add"
  shows "ssum D e (\<lambda>j. (a j, b j)) = (ssum D e a, ssum D e b)"
  by (induction D) (simp_all add: ssum_Suc sg_def zero_prod_def)

section \<open>The sign rule as parameters of the slot key generation\<close>

locale tske_sign_rule =
  SG: signed_generation proj_gen accept short \<epsilon> proj small
  for proj_gen :: "'M pmf"
    and accept :: "'M \<Rightarrow> (('r::{comm_ring_1,finite},'k::finite) vec \<times> ('r,'m::finite) vec) \<times> 'y::ab_group_add \<Rightarrow> bool"
    and short :: "(('r,'k) vec \<times> ('r,'m) vec) \<times> 'y \<Rightarrow> bool"
    and \<epsilon> :: real
    and proj :: "'M \<Rightarrow> ('r,'k) vec \<times> ('r,'m) vec \<Rightarrow> 'y \<Rightarrow> 'v::ab_group_add"
    and small :: "'v \<Rightarrow> bool" +
  fixes sec :: "('r,'k) vec pmf"
    and err :: "('r,'m) vec pmf"
    and mask :: "'y pmf"
    and oth :: "(('r,'k) vec,'m) vec \<Rightarrow> (nat \<Rightarrow> (('r,'k) vec \<times> ('r,'m) vec) \<times> 'y) spmf"
    and eps :: "nat \<Rightarrow> nat \<Rightarrow> bool"
    and D N :: nat
    and good :: "('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> bool"
    and cfs :: "('r,'k) vec \<Rightarrow> 'sk"
    and ucs :: "'sk \<Rightarrow> ('r,'k) vec"
  assumes short_good: "short (x, y) \<Longrightarrow> good (fst x) (snd x)"
    and honest_good: "\<lbrakk> s0 \<in> set_pmf sec; e0 \<in> set_pmf err \<rbrakk> \<Longrightarrow> good s0 e0"
    and D_pos: "0 < D"
    and ucs_cfs: "ucs (cfs s) = s"
begin

text \<open>The other dealers' data that is public afterwards, with the matrices beside it.\<close>

type_synonym ('r', 'k', 'm', 'y', 'M') sw =
  "(nat \<Rightarrow> (('r','k') vec \<times> ('r','m') vec) \<times> 'y') \<times> (('r','k') vec,'m') vec \<times> 'M'"

definition srest :: "(('r,'k) vec,'m) vec \<Rightarrow> 'M \<Rightarrow> ('r, 'k, 'm, 'y, 'M) sw spmf" where
  "srest A M = map_spmf (\<lambda>ot. (ot, A, M)) (oth A)"

text \<open>The published projections: the honest dealer's is the hint, the others' are computed.\<close>

definition pubs :: "('r, 'k, 'm, 'y, 'M) sw \<times> 'v \<Rightarrow> nat \<Rightarrow> 'v" where
  "pubs W j = (if j = 0 then snd W else proj (snd (snd (fst W))) (fst (fst (fst W) j)) (snd (fst (fst W) j)))"

definition chW :: "('r, 'k, 'm, 'y, 'M) sw \<times> 'v \<Rightarrow> nat option" where
  "chW W = (if \<exists>c<N. small (ssum D (eps c) (pubs W))
     then Some (LEAST c. c < N \<and> small (ssum D (eps c) (pubs W))) else None)"

definition scs :: "('r, 'k, 'm, 'y, 'M) sw \<times> 'v \<Rightarrow> unit \<Rightarrow> bool" where
  "scs W u = (case chW W of Some c \<Rightarrow> eps c 0 | None \<Rightarrow> True)"

definition stau :: "('r, 'k, 'm, 'y, 'M) sw \<times> 'v \<Rightarrow> unit \<Rightarrow> ('r,'m) vec" where
  "stau W u = (case chW W of
       Some c \<Rightarrow> ssum D (eps c) (\<lambda>j. if j = 0 then 0
                   else fst (snd (fst W)) *v fst (fst (fst (fst W) j)) + snd (fst (fst (fst W) j)))
     | None \<Rightarrow> 0)"

definition svec :: "('r, 'k, 'm, 'M, 'v, ('r, 'k, 'm, 'y, 'M) sw \<times> 'v) slot_pk \<Rightarrow> 'sk \<Rightarrow> ('r,'k) vec" where
  "svec pk sk = (case chW (snd (snd (snd (snd (snd pk))))) of
       Some c \<Rightarrow> ssum D (eps c) (\<lambda>j. if j = 0 then ucs sk else fst (fst (fst (fst (snd (snd (snd (snd (snd pk)))))) j)))
     | None \<Rightarrow> ucs sk)"

text \<open>All contributions and all masks, the honest dealer's first.\<close>

definition xs :: "(nat \<Rightarrow> (('r,'k) vec \<times> ('r,'m) vec) \<times> 'y) \<Rightarrow> ('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> nat \<Rightarrow> ('r,'k) vec \<times> ('r,'m) vec" where
  "xs ot s0 e0 j = (if j = 0 then (s0, e0) else fst (ot j))"

definition ys :: "(nat \<Rightarrow> (('r,'k) vec \<times> ('r,'m) vec) \<times> 'y) \<Rightarrow> 'y \<Rightarrow> nat \<Rightarrow> 'y" where
  "ys ot y j = (if j = 0 then y else snd (ot j))"

text \<open>The key pair as a function of the samples.\<close>

definition kp where
  "kp A s0 e0 y ot M = (let v0 = proj M (s0, e0) y; W = ((ot, A, M), v0)
     in ((A, sg (scs W ()) (A *v s0 + e0) + stau W (), A *v s0 + e0, M, v0, W), cfs s0))"

abbreviation (input) skg where
  "skg \<equiv> slot_keygen sec err proj_gen mask (\<lambda>M s e y. proj M (s, e) y) (slot_rest srest) (\<lambda>_ _. ()) scs stau (\<lambda>s0 e0 w. cfs s0)"

lemma keygen_form:
  "skg = bind_spmf (spmf_of_set UNIV) (\<lambda>A.
     bind_spmf (spmf_of_pmf sec) (\<lambda>s0.
     bind_spmf (spmf_of_pmf err) (\<lambda>e0.
     bind_spmf (spmf_of_pmf mask) (\<lambda>y.
     bind_spmf (oth A) (\<lambda>ot.
     bind_spmf (spmf_of_pmf proj_gen) (\<lambda>M. return_spmf (kp A s0 e0 y ot M)))))))"
  unfolding slot_keygen_def slot_rest_def srest_def spmf_of_pair_pmf_bind kp_def Let_def
  by (monad_simp add: bind_map_spmf o_def spmf.map_comp del: bind_spmf_of_pmf)

lemma chW_chosen:
  "chW ((ot, A, M), proj M (s0, e0) y) = SG.chosen M D N eps (xs ot s0 e0) (ys ot y)"
proof -
  have p: "pubs ((ot, A, M), proj M (s0, e0) y) = (\<lambda>j. proj M (xs ot s0 e0 j) (ys ot y j))"
    by (auto simp add: pubs_def xs_def ys_def fun_eq_iff)
  show ?thesis by (simp add: chW_def SG.chosen_def SG.passes_def p)
qed

text \<open>With candidate c chosen, the secret and the error of the slot key are the signed sum of
  the contributions.\<close>

lemma key_form:
  fixes A :: "(('r,'k) vec,'m) vec"
  assumes c: "SG.chosen M D N eps (xs ot s0 e0) (ys ot y) = Some c"
  defines "pk \<equiv> fst (kp A s0 e0 y ot M)"
  shows "(svec pk (cfs s0), fst (snd pk) - A *v svec pk (cfs s0)) = ssum D (eps c) (xs ot s0 e0)"
proof -
  let ?W = "((ot, A, M), proj M (s0, e0) y)"
  let ?X = "xs ot s0 e0"
  have ch: "chW ?W = Some c" using c by (simp add: chW_chosen)
  have sv: "svec pk (cfs s0) = ssum D (eps c) (\<lambda>j. fst (?X j))"
  proof -
    have "(\<lambda>j. if j = 0 then s0 else fst (fst (ot j))) = (\<lambda>j. fst (?X j))" by (auto simp add: xs_def fun_eq_iff)
    then show ?thesis by (simp add: pk_def kp_def Let_def svec_def ch ucs_cfs cong: if_cong)
  qed
  have t: "fst (snd pk) = ssum D (eps c) (\<lambda>j. A *v fst (?X j) + snd (?X j))"
  proof -
    have e: "(\<lambda>j. if j = 0 then A *v s0 + e0 else A *v fst (fst (ot j)) + snd (fst (ot j))) = (\<lambda>j. A *v fst (?X j) + snd (?X j))"
      by (auto simp add: xs_def fun_eq_iff)
    have "fst (snd pk) = sg (eps c 0) (A *v s0 + e0)
        + ssum D (eps c) (\<lambda>j. if j = 0 then 0 else A *v fst (fst (ot j)) + snd (fst (ot j)))"
      by (simp add: pk_def kp_def Let_def scs_def stau_def ch cong: if_cong)
    also have "\<dots> = ssum D (eps c) (\<lambda>j. if j = 0 then A *v s0 + e0 else A *v fst (fst (ot j)) + snd (fst (ot j)))"
      by (rule ssum_split0[OF D_pos, symmetric])
    finally show ?thesis by (simp only: e)
  qed
  have "fst (snd pk) - A *v svec pk (cfs s0) = ssum D (eps c) (\<lambda>j. snd (?X j))"
    unfolding t sv signed_public_key by simp
  moreover have "ssum D (eps c) ?X = (ssum D (eps c) (\<lambda>j. fst (?X j)), ssum D (eps c) (\<lambda>j. snd (?X j)))"
    using ssum_pair[of D "eps c" "\<lambda>j. fst (?X j)" "\<lambda>j. snd (?X j)"] by simp
  ultimately show ?thesis by (simp add: sv)
qed

text \<open>A key outside the bound: some candidate was chosen whose signed sum is not short.\<close>

lemma kp_bad:
  assumes s0: "s0 \<in> set_pmf sec" and e0: "e0 \<in> set_pmf err"
    and bad: "\<not> good (svec (fst (kp A s0 e0 y ot M)) (snd (kp A s0 e0 y ot M)))
        (fst (snd (fst (kp A s0 e0 y ot M))) - fst (fst (kp A s0 e0 y ot M)) *v svec (fst (kp A s0 e0 y ot M)) (snd (kp A s0 e0 y ot M)))"
  shows "\<exists>c. SG.chosen M D N eps (xs ot s0 e0) (ys ot y) = Some c
     \<and> \<not> short (ssum D (eps c) (xs ot s0 e0), ssum D (eps c) (ys ot y))"
proof (cases "SG.chosen M D N eps (xs ot s0 e0) (ys ot y)")
  case None
  then have ch: "chW ((ot, A, M), proj M (s0, e0) y) = None" by (simp add: chW_chosen)
  have "good s0 e0" by (rule honest_good[OF s0 e0])
  then show ?thesis using bad by (simp add: kp_def Let_def svec_def scs_def stau_def ch ucs_cfs sg_def)
next
  case (Some c)
  have f: "fst (fst (kp A s0 e0 y ot M)) = A" "snd (kp A s0 e0 y ot M) = cfs s0" by (simp_all add: kp_def Let_def)
  from key_form[OF Some, where A=A] bad
  have "\<not> good (fst (ssum D (eps c) (xs ot s0 e0))) (snd (ssum D (eps c) (xs ot s0 e0)))"
    unfolding f by (metis fst_conv snd_conv)
  then have "\<not> short (ssum D (eps c) (xs ot s0 e0), ssum D (eps c) (ys ot y))" using short_good by blast
  then show ?thesis using Some by blast
qed

text \<open>The statement \<open>key_norm\<close> of \<open>slot_kem\<close> for the sign rule, with \<open>\<epsilon>k = N \<epsilon>\<close>.\<close>

theorem key_norm_signs:
  "measure (measure_spmf skg)
     {ks. \<not> good (svec (fst ks) (snd ks)) (fst (snd (fst ks)) - fst (fst ks) *v svec (fst ks) (snd ks))} \<le> real N * \<epsilon>"
proof -
  define S where "S = {ks :: ('r, 'k, 'm, 'M, 'v, ('r, 'k, 'm, 'y, 'M) sw \<times> 'v) slot_pk \<times> 'sk.
      \<not> good (svec (fst ks) (snd ks)) (fst (snd (fst ks)) - fst (fst ks) *v svec (fst ks) (snd ks))}"
  define IM where "IM A s0 e0 y ot = bind_spmf (spmf_of_pmf proj_gen) (\<lambda>M. return_spmf (kp A s0 e0 y ot M \<in> S))" for A s0 e0 y ot
  have nn: "0 \<le> real N * \<epsilon>" using SG.P.eps_nonneg by simp
  have inner: "spmf (IM A s0 e0 y ot) True \<le> real N * \<epsilon>"
    if "s0 \<in> set_spmf (spmf_of_pmf sec)" "e0 \<in> set_spmf (spmf_of_pmf err)" for A s0 e0 y ot
  proof -
    have s0: "s0 \<in> set_pmf sec" and e0: "e0 \<in> set_pmf err" using that by (simp_all add: set_spmf_spmf_of_pmf)
    have "IM A s0 e0 y ot = map_spmf (\<lambda>M. kp A s0 e0 y ot M \<in> S) (spmf_of_pmf proj_gen)"
      by (simp add: IM_def map_spmf_conv_bind_spmf)
    then have "spmf (IM A s0 e0 y ot) True = measure_pmf.prob proj_gen {M. kp A s0 e0 y ot M \<in> S}"
      by (simp only: spmf_pred_of_pmf)
    also have "\<dots> \<le> measure_pmf.prob proj_gen {M. \<exists>c. SG.chosen M D N eps (xs ot s0 e0) (ys ot y) = Some c
        \<and> \<not> short (ssum D (eps c) (xs ot s0 e0), ssum D (eps c) (ys ot y))}"
      by (rule measure_pmf.finite_measure_mono) (use kp_bad[OF s0 e0] in \<open>auto simp add: S_def\<close>)
    also have "\<dots> \<le> real N * \<epsilon>" by (rule SG.selected_key_short)
    finally show ?thesis .
  qed
  have form: "map_spmf (\<lambda>ks. ks \<in> S) skg = bind_spmf (spmf_of_set UNIV) (\<lambda>A.
     bind_spmf (spmf_of_pmf sec) (\<lambda>s0.
     bind_spmf (spmf_of_pmf err) (\<lambda>e0.
     bind_spmf (spmf_of_pmf mask) (\<lambda>y.
     bind_spmf (oth A) (\<lambda>ot. IM A s0 e0 y ot)))))"
    unfolding keygen_form IM_def by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc del: bind_spmf_of_pmf)
  have "spmf (map_spmf (\<lambda>ks. ks \<in> S) skg) True \<le> real N * \<epsilon>"
    unfolding form by (intro spmf_bind_leI nn) (rule inner; assumption)
  moreover have "measure (measure_spmf skg) S = spmf (map_spmf (\<lambda>ks. ks \<in> S) skg) True"
  proof -
    have "(\<lambda>ks. ks \<in> S) -` {True} = S" by auto
    then show ?thesis by (simp add: spmf_map)
  qed
  ultimately show ?thesis by (simp add: S_def)
qed

end

section \<open>The locale has an instance\<close>

text \<open>One coefficient over GF(3329), two dealers, one sign candidate. The projection returns the
  contribution itself, and a contribution is short when its error part is 0 (detection error
  0). The honest error is 0 and the other dealer contributes nothing.\<close>

interpretation toy_sign_rule: tske_sign_rule "return_pmf ()"
  "\<lambda>_ (xy :: ((gf3329, unit) vec \<times> (gf3329, unit) vec) \<times> (gf3329, unit) vec). snd (fst xy) = 0"
  "\<lambda>xy. snd (fst xy) = 0" 0 "\<lambda>_ x y. x" "\<lambda>v. snd v = 0"
  "pmf_of_set (UNIV :: (gf3329, unit) vec set)" "return_pmf (0 :: (gf3329, unit) vec)" "return_pmf (0 :: (gf3329, unit) vec)"
  "\<lambda>_. return_spmf (\<lambda>_. ((0, 0), 0))" "\<lambda>_ _. True" 2 1 "\<lambda>s e. e = 0" vec_nth vec_lambda
  by unfold_locales (auto simp add: measure_pmf_single)

end
