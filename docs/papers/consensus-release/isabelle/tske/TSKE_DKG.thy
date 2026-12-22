theory TSKE_DKG
  imports Threshold_MLKEM_Release.GF3329
begin

text \<open>
  Generation privacy of the linear key generation of pqtr-tske (crates/pqtr-tske: dkg.rs,
  validator.rs), for one honest dealer and a fixed coalition of at most d receivers.

  What an honest dealer does, per slot. It holds a secret vector with three parts:
    \<^item> the key part k: the coordinates of s, e and of the projection mask y;
    \<^item> the release mask mu and the degree-test mask z, uniform, one entry per fingerprint row.
  Every coordinate is shared on its own random polynomial of degree at most d (Shamir). The
  dealer publishes
    \<^item> base k: its public contribution (t = A s + e and the projection v = R (s, e) + y);
    \<^item> the polynomial g = <cg, (k, mu)(Y)> + z(Y) (degree test, phase 2);
    \<^item> the polynomial w = <ww, k(Y)>, whose value at the secret is fixed by (t, v) (phase 2);
    \<^item> the polynomial h = <rho, k(Y)> + mu(Y) (release fingerprint, phase 6), under a challenge
      rho that may depend on everything the coalition has seen before.
  The weights cg and ww are derived from public data and the dealer's own (t, v).

  The theorem: the coalition's view (its shares of every coordinate, and the three published
  polynomials) has the same distribution for any two key parts with the same public
  contribution. So it is produced, exactly, by a simulator that is given base k only.

  Not in the model: the Merkle commitments to the other receivers' leaves (salted hashes; hiding
  is a random-oracle property), signatures, and the complaint phases. A complaint by a coalition
  member makes the dealer publish that member's own shares, which the view already holds. The
  model assumes that no share of a receiver outside the coalition is published: private
  channels are authenticated and timely.
\<close>

section \<open>Linear functionals\<close>

definition dot :: "('c::finite \<Rightarrow> 'f::comm_ring_1) \<Rightarrow> ('c \<Rightarrow> 'f) \<Rightarrow> 'f" where
  "dot w x = (\<Sum>c\<in>UNIV. w c * x c)"

lemma dot_diff_scale: "dot w (\<lambda>c. x c - y c * k) = dot w x - dot w y * k"
proof -
  have "dot w (\<lambda>c. x c - y c * k) = (\<Sum>c\<in>UNIV. w c * x c - (w c * y c) * k)"
    by (simp add: dot_def algebra_simps)
  also have "\<dots> = (\<Sum>c\<in>UNIV. w c * x c) - (\<Sum>c\<in>UNIV. w c * y c) * k"
    by (simp add: sum_subtractf sum_distrib_right)
  finally show ?thesis by (simp add: dot_def)
qed

lemma dot_diff: "dot w (\<lambda>c. x c - y c) = dot w x - dot w y"
  using dot_diff_scale[of w x y 1] by simp

lemma dot_sum_type:
  fixes a :: "'a::finite \<Rightarrow> 'f::comm_ring_1" and b :: "'b::finite \<Rightarrow> 'f"
  shows "dot (case_sum a b) (case_sum x y) = dot a x + dot b y"
  using sum.Plus[of "UNIV :: 'a set" "UNIV :: 'b set" "\<lambda>c. case_sum a b c * case_sum x y c"]
  by (simp add: dot_def o_def)

definition unit_w :: "'k \<Rightarrow> 'k \<Rightarrow> 'f::comm_ring_1" where
  "unit_w a = (\<lambda>b. if b = a then 1 else 0)"

lemma dot_unit: "dot (unit_w a) x = x (a :: 'k::finite)"
proof -
  have "dot (unit_w a) x = (\<Sum>b\<in>UNIV. if b = a then x b else 0)"
    unfolding dot_def unit_w_def by (rule sum.cong) auto
  also have "\<dots> = x a" by (simp add: sum.delta)
  finally show ?thesis .
qed

lemma dot_zero: "dot (\<lambda>_. 0) x = 0"
  by (simp add: dot_def)

lemma dot_upd: "dot (w(m0 := w m0 + e)) x = dot w x + e * x m0"
proof -
  have r: "(\<Sum>m\<in>UNIV - {m0}. (w(m0 := w m0 + e)) m * x m) = (\<Sum>m\<in>UNIV - {m0}. w m * x m)"
    by (rule sum.cong) auto
  have a: "dot (w(m0 := w m0 + e)) x
      = (w(m0 := w m0 + e)) m0 * x m0 + (\<Sum>m\<in>UNIV - {m0}. (w(m0 := w m0 + e)) m * x m)"
    unfolding dot_def by (rule sum.remove) auto
  have b: "dot w x = w m0 * x m0 + (\<Sum>m\<in>UNIV - {m0}. w m * x m)"
    unfolding dot_def by (rule sum.remove) auto
  show ?thesis unfolding a r b by (simp add: algebra_simps)
qed

section \<open>A polynomial that is 1 at 0 and vanishes at the coalition's points\<close>

primrec vanish :: "'f::field list \<Rightarrow> 'f poly" where
  "vanish [] = 1"
| "vanish (a # ps) = [:1, - inverse a:] * vanish ps"

lemma vanish_at_0: "poly (vanish ps) 0 = 1"
  by (induction ps) simp_all

lemma vanish_at_point: "a \<in> set ps \<Longrightarrow> \<forall>b\<in>set ps. b \<noteq> 0 \<Longrightarrow> poly (vanish ps) a = 0"
  by (induction ps) auto

lemma degree_vanish: "degree (vanish ps) \<le> length ps"
proof (induction ps)
  case Nil show ?case by simp
next
  case (Cons a ps)
  have "degree ([:1, - inverse a:] * vanish ps) \<le> degree [:1, - inverse a:] + degree (vanish ps)"
    by (rule degree_mult_le)
  also have "\<dots> \<le> 1 + length ps" using Cons.IH by (intro add_mono) simp_all
  finally show ?case by simp
qed

section \<open>Moving a sharing of one secret to a sharing of another\<close>

text \<open>Subtract \<open>\<delta> c * D\<close> from the polynomial of coordinate c.\<close>

definition shift_cs :: "nat \<Rightarrow> 'f::field poly \<Rightarrow> ('c \<Rightarrow> 'f) \<Rightarrow> ('c \<Rightarrow> 'f) list \<Rightarrow> ('c \<Rightarrow> 'f) list" where
  "shift_cs d D \<delta> cs = map (\<lambda>l c. (cs ! l) c - \<delta> c * coeff D (Suc l)) [0..<d]"

lemma length_shift_cs [simp]: "length (shift_cs d D \<delta> cs) = d"
  by (simp add: shift_cs_def)

lemma nth_shift_cs: "l < d \<Longrightarrow> shift_cs d D \<delta> cs ! l = (\<lambda>c. (cs ! l) c - \<delta> c * coeff D (Suc l))"
  by (simp add: shift_cs_def)

lemma shift_cs_inj:
  assumes "length cs = d" "length cs' = d" "shift_cs d D \<delta> cs = shift_cs d D \<delta> cs'"
  shows "cs = cs'"
proof (rule nth_equalityI)
  show "length cs = length cs'" using assms by simp
  fix l assume "l < length cs"
  then have l: "l < d" using assms by simp
  have "shift_cs d D \<delta> cs ! l = shift_cs d D \<delta> cs' ! l" using assms(3) by simp
  then have "(cs ! l) c - \<delta> c * coeff D (Suc l) = (cs' ! l) c - \<delta> c * coeff D (Suc l)" for c
    unfolding nth_shift_cs[OF l] by (rule fun_cong)
  then show "cs ! l = cs' ! l" by (intro ext) simp
qed

lemma shamir_eval_shift:
  fixes s :: "'c \<Rightarrow> 'f::field"
  assumes len: "length cs = d" and deg: "degree D \<le> d" and c0: "coeff D 0 = 1"
  shows "shamir_eval (\<lambda>c. s c - \<delta> c) (shift_cs d D \<delta> cs) x c = shamir_eval s cs x c - \<delta> c * poly D x"
proof -
  let ?p = "Poly (s c # map (\<lambda>v. v c) cs)"
  let ?p' = "Poly ((s c - \<delta> c) # map (\<lambda>v. v c) (shift_cs d D \<delta> cs))"
  have eq: "?p' = ?p - smult (\<delta> c) D"
  proof (rule poly_eqI)
    fix k
    show "coeff ?p' k = coeff (?p - smult (\<delta> c) D) k"
    proof (cases k)
      case 0 then show ?thesis using c0 by simp
    next
      case (Suc l)
      show ?thesis
      proof (cases "l < d")
        case True
        then show ?thesis using Suc len by (simp add: nth_shift_cs nth_default_def)
      next
        case False
        then have "coeff D (Suc l) = 0" using deg by (intro coeff_eq_0) simp
        then show ?thesis using Suc len False by (simp add: nth_default_def)
      qed
    qed
  qed
  have a: "shamir_eval (\<lambda>c. s c - \<delta> c) (shift_cs d D \<delta> cs) x c = poly ?p' x"
    unfolding shamir_eval_def ..
  have b: "shamir_eval s cs x c = poly ?p x"
    unfolding shamir_eval_def ..
  show ?thesis unfolding a b by (simp only: eq poly_diff poly_smult)
qed

text \<open>The coefficients of the published polynomial \<open><w, P(Y)>\<close>.\<close>

definition fp :: "('c::finite \<Rightarrow> 'f::comm_ring_1) \<Rightarrow> ('c \<Rightarrow> 'f) \<Rightarrow> ('c \<Rightarrow> 'f) list \<Rightarrow> 'f list" where
  "fp w s cs = dot w s # map (dot w) cs"

lemma fp_shift:
  fixes s :: "'c::finite \<Rightarrow> 'f::field"
  assumes len: "length cs = d" and z: "dot w \<delta> = 0"
  shows "fp w (\<lambda>c. s c - \<delta> c) (shift_cs d D \<delta> cs) = fp w s cs"
proof -
  have "dot w (\<lambda>c. s c - \<delta> c) = dot w s" using z by (simp add: dot_diff)
  moreover have "map (dot w) (shift_cs d D \<delta> cs) = map (dot w) cs"
  proof (rule nth_equalityI)
    show "length (map (dot w) (shift_cs d D \<delta> cs)) = length (map (dot w) cs)" using len by simp
    fix l assume "l < length (map (dot w) (shift_cs d D \<delta> cs))"
    then have l: "l < d" by simp
    have "dot w (shift_cs d D \<delta> cs ! l) = dot w (cs ! l)"
      unfolding nth_shift_cs[OF l] using z by (simp add: dot_diff_scale)
    then show "map (dot w) (shift_cs d D \<delta> cs) ! l = map (dot w) cs ! l" using l len by simp
  qed
  ultimately show ?thesis by (simp add: fp_def)
qed

section \<open>One honest dealer\<close>

text \<open>The shared vector: key part, release mask, degree-test mask.\<close>

definition join :: "('m \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f) \<Rightarrow> ('m + 'k + 'k \<Rightarrow> 'f)" where
  "join k mu z = case_sum k (case_sum mu z)"

lemma dot_join:
  fixes a :: "'m::finite \<Rightarrow> 'f::comm_ring_1" and b c :: "'k::finite \<Rightarrow> 'f"
  shows "dot (join a b c) (join x y z) = dot a x + dot b y + dot c z"
  by (simp add: join_def dot_sum_type add.assoc)

lemma join_diff:
  "join (\<lambda>m. k m - dK m) (\<lambda>a. mu a - dM a) (\<lambda>a. z a - dZ a) = (\<lambda>c. join k mu z c - join dK dM dZ c)"
  by (auto simp add: join_def fun_eq_iff split: sum.split)

text \<open>
  \<open>pts\<close>: the coalition's evaluation points. \<open>pp\<close>: public parameters of the dealing (the slot
  matrix A, and the projection matrix derived from the dealer's commitment). \<open>base\<close>: the public
  contribution. \<open>ww\<close>, \<open>wval\<close>: the functional whose value at the key part is the public \<open>wval\<close>.
  \<open>cgk\<close>, \<open>cgm\<close>: the degree-test weights on the key part and on the release mask. \<open>chal\<close>: the
  release challenge, an arbitrary function of everything published before it and of the
  coalition's shares. \<open>pre\<close>: any vector with a given public contribution (for t = A s + e and
  v = R (s, e) + y: s = 0, e = t, y = v - R (0, t)).
\<close>

locale linear_dealing =
  fixes pts :: "'f::{field,finite} list" and d :: nat
    and base :: "'pp \<Rightarrow> ('m::finite \<Rightarrow> 'f) \<Rightarrow> 'p"
    and ww :: "'pp \<Rightarrow> 'p \<Rightarrow> 'k::finite \<Rightarrow> ('m \<Rightarrow> 'f)" and wval :: "'pp \<Rightarrow> 'p \<Rightarrow> 'k \<Rightarrow> 'f"
    and cgk :: "'pp \<Rightarrow> 'p \<Rightarrow> 'k \<Rightarrow> ('m \<Rightarrow> 'f)" and cgm :: "'pp \<Rightarrow> 'p \<Rightarrow> 'k \<Rightarrow> ('k \<Rightarrow> 'f)"
    and chal :: "'pp \<Rightarrow> 'p \<times> ('m + 'k + 'k \<Rightarrow> 'f) list \<times> ('k \<Rightarrow> 'f list) \<times> ('k \<Rightarrow> 'f list) \<Rightarrow> 'k \<Rightarrow> ('m \<Rightarrow> 'f)"
    and pre :: "'pp \<Rightarrow> 'p \<Rightarrow> ('m \<Rightarrow> 'f)"
  assumes pts_nonzero: "0 \<notin> set pts" and pts_le: "length pts \<le> d"
    and w_public: "dot (ww pp (base pp k) a) k = wval pp (base pp k) a"
    and pre_base: "base pp (pre pp (base pp k)) = base pp k"
begin

definition wg :: "'pp \<Rightarrow> 'p \<Rightarrow> 'k \<Rightarrow> ('m + 'k + 'k \<Rightarrow> 'f)" where
  "wg pp p a = join (cgk pp p a) (cgm pp p a) (unit_w a)"

definition wwj :: "'pp \<Rightarrow> 'p \<Rightarrow> 'k \<Rightarrow> ('m + 'k + 'k \<Rightarrow> 'f)" where
  "wwj pp p a = join (ww pp p a) (\<lambda>_. 0) (\<lambda>_. 0)"

definition wh :: "('k \<Rightarrow> ('m \<Rightarrow> 'f)) \<Rightarrow> 'k \<Rightarrow> ('m + 'k + 'k \<Rightarrow> 'f)" where
  "wh \<rho> a = join (\<rho> a) (unit_w a) (\<lambda>_. 0)"

text \<open>What the coalition holds after phase 2: the public contribution, its shares of every
  coordinate, and the polynomials g and w.\<close>

definition view1 :: "'pp \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f) \<Rightarrow> ('m + 'k + 'k \<Rightarrow> 'f) list
    \<Rightarrow> 'p \<times> ('m + 'k + 'k \<Rightarrow> 'f) list \<times> ('k \<Rightarrow> 'f list) \<times> ('k \<Rightarrow> 'f list)" where
  "view1 pp k mu z cs = (base pp k, map (shamir_eval (join k mu z) cs) pts,
     (\<lambda>a. fp (wg pp (base pp k) a) (join k mu z) cs), (\<lambda>a. fp (wwj pp (base pp k) a) (join k mu z) cs))"

text \<open>And after phase 6: the release fingerprint polynomial h, under the challenge.\<close>

definition view :: "'pp \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f) \<Rightarrow> ('m + 'k + 'k \<Rightarrow> 'f) list
    \<Rightarrow> ('p \<times> ('m + 'k + 'k \<Rightarrow> 'f) list \<times> ('k \<Rightarrow> 'f list) \<times> ('k \<Rightarrow> 'f list)) \<times> ('k \<Rightarrow> 'f list)" where
  "view pp k mu z cs = (view1 pp k mu z cs, (\<lambda>a. fp (wh (chal pp (view1 pp k mu z cs)) a) (join k mu z) cs))"

definition deal :: "'pp \<Rightarrow> ('m \<Rightarrow> 'f)
    \<Rightarrow> (('p \<times> ('m + 'k + 'k \<Rightarrow> 'f) list \<times> ('k \<Rightarrow> 'f list) \<times> ('k \<Rightarrow> 'f list)) \<times> ('k \<Rightarrow> 'f list)) spmf" where
  "deal pp k = do {
     mu \<leftarrow> spmf_of_set UNIV;
     z \<leftarrow> spmf_of_set UNIV;
     cs \<leftarrow> iid d (spmf_of_set UNIV);
     return_spmf (view pp k mu z cs) }"

text \<open>The simulator: deal for the canonical vector with the given public contribution.\<close>

definition sim :: "'pp \<Rightarrow> 'p
    \<Rightarrow> (('p \<times> ('m + 'k + 'k \<Rightarrow> 'f) list \<times> ('k \<Rightarrow> 'f list) \<times> ('k \<Rightarrow> 'f list)) \<times> ('k \<Rightarrow> 'f list)) spmf" where
  "sim pp p = deal pp (pre pp p)"

definition Om :: "(('k \<Rightarrow> 'f) \<times> ('k \<Rightarrow> 'f) \<times> ('m + 'k + 'k \<Rightarrow> 'f) list) set" where
  "Om = UNIV \<times> UNIV \<times> {cs. length cs = d}"

lemma finite_Om: "finite Om"
  using finite_lists_length_eq[of "UNIV :: ('m + 'k + 'k \<Rightarrow> 'f) set" d] by (simp add: Om_def)

lemma deal_alt: "deal pp k = map_spmf (\<lambda>(mu, z, cs). view pp k mu z cs) (spmf_of_set Om)"
proof -
  have "spmf_of_set Om = pair_spmf (spmf_of_set UNIV) (pair_spmf (spmf_of_set UNIV) (iid d (spmf_of_set UNIV)))"
    by (simp add: Om_def Misc_CryptHOL.pair_spmf_of_set iid_uniform_lists)
  then show ?thesis
    by (simp add: deal_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
qed

text \<open>The change of randomness that turns a dealing of k into a dealing of k' with the same
  view. The masks absorb the change of the masked functionals; the polynomials move by a
  multiple of the vanishing polynomial.\<close>

definition tr :: "'pp \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f) \<times> ('k \<Rightarrow> 'f) \<times> ('m + 'k + 'k \<Rightarrow> 'f) list
    \<Rightarrow> ('k \<Rightarrow> 'f) \<times> ('k \<Rightarrow> 'f) \<times> ('m + 'k + 'k \<Rightarrow> 'f) list" where
  "tr pp k k' = (\<lambda>(mu, z, cs).
     let \<rho> = chal pp (view1 pp k mu z cs);
         dK = (\<lambda>m. k m - k' m);
         dM = (\<lambda>a. - dot (\<rho> a) dK);
         dZ = (\<lambda>a. - (dot (cgk pp (base pp k) a) dK + dot (cgm pp (base pp k) a) dM))
     in ((\<lambda>a. mu a - dM a), (\<lambda>a. z a - dZ a), shift_cs d (vanish pts) (join dK dM dZ) cs))"

lemma view_tr:
  assumes b: "base pp k = base pp k'" and len: "length cs = d"
  shows "(case tr pp k k' (mu, z, cs) of (mu', z', cs') \<Rightarrow> view pp k' mu' z' cs') = view pp k mu z cs"
proof -
  define \<rho> where "\<rho> = chal pp (view1 pp k mu z cs)"
  define dK where "dK = (\<lambda>m. k m - k' m)"
  define dM where "dM = (\<lambda>a. - dot (\<rho> a) dK)"
  define dZ where "dZ = (\<lambda>a. - (dot (cgk pp (base pp k) a) dK + dot (cgm pp (base pp k) a) dM))"
  define \<delta> where "\<delta> = join dK dM dZ"
  define D where "D = vanish pts"
  define mu' where "mu' = (\<lambda>a. mu a - dM a)"
  define z' where "z' = (\<lambda>a. z a - dZ a)"
  define cs' where "cs' = shift_cs d D \<delta> cs"
  have tr_eq: "tr pp k k' (mu, z, cs) = (mu', z', cs')"
    by (simp add: tr_def Let_def \<rho>_def dK_def dM_def dZ_def \<delta>_def D_def mu'_def z'_def cs'_def)
  have k': "k' = (\<lambda>m. k m - dK m)" by (simp add: dK_def)
  have x': "join k' mu' z' = (\<lambda>c. join k mu z c - \<delta> c)"
    unfolding \<delta>_def mu'_def z'_def by (subst k') (rule join_diff)
  have D: "degree D \<le> d" "coeff D 0 = 1" "\<And>a. a \<in> set pts \<Longrightarrow> poly D a = 0"
  proof -
    show "degree D \<le> d" using degree_vanish[of pts] pts_le by (simp add: D_def)
    show "coeff D 0 = 1" using vanish_at_0[of pts] by (simp add: D_def poly_0_coeff_0)
    show "poly D a = 0" if "a \<in> set pts" for a
      unfolding D_def by (rule vanish_at_point[OF that]) (use pts_nonzero in auto)
  qed
  have sh: "map (shamir_eval (join k' mu' z') cs') pts = map (shamir_eval (join k mu z) cs) pts"
  proof (rule map_cong[OF refl])
    fix a assume a: "a \<in> set pts"
    show "shamir_eval (join k' mu' z') cs' a = shamir_eval (join k mu z) cs a"
      unfolding x' cs'_def by (rule ext) (simp add: shamir_eval_shift[OF len D(1,2)] D(3)[OF a])
  qed
  have dg: "dot (wg pp (base pp k) a) \<delta> = 0" for a
    by (simp add: wg_def \<delta>_def dot_join dot_unit dZ_def)
  have dw: "dot (wwj pp (base pp k) a) \<delta> = 0" for a
  proof -
    have "dot (ww pp (base pp k) a) dK = dot (ww pp (base pp k) a) k - dot (ww pp (base pp k) a) k'"
      unfolding dK_def by (rule dot_diff)
    also have "\<dots> = 0" using w_public[of pp k a] w_public[of pp k' a] b by simp
    finally show ?thesis by (simp add: wwj_def \<delta>_def dot_join dot_zero)
  qed
  have v1: "view1 pp k' mu' z' cs' = view1 pp k mu z cs"
    unfolding view1_def b[symmetric] sh
    by (simp add: x' cs'_def fp_shift[OF len dg] fp_shift[OF len dw])
  have dh: "dot (wh \<rho> a) \<delta> = 0" for a
    by (simp add: wh_def \<delta>_def dot_join dot_unit dot_zero dM_def)
  have "view pp k' mu' z' cs' = view pp k mu z cs"
    unfolding view_def v1 \<rho>_def[symmetric]
    by (simp add: x' cs'_def fp_shift[OF len dh])
  then show ?thesis by (simp add: tr_eq)
qed

lemma tr_inj:
  assumes b: "base pp k = base pp k'"
  shows "inj_on (tr pp k k') Om"
proof (rule inj_onI)
  fix \<omega>1 \<omega>2 assume m: "\<omega>1 \<in> Om" "\<omega>2 \<in> Om" and eq: "tr pp k k' \<omega>1 = tr pp k k' \<omega>2"
  obtain mu1 z1 cs1 where w1: "\<omega>1 = (mu1, z1, cs1)" by (cases \<omega>1) auto
  obtain mu2 z2 cs2 where w2: "\<omega>2 = (mu2, z2, cs2)" by (cases \<omega>2) auto
  have len: "length cs1 = d" "length cs2 = d" using m by (simp_all add: Om_def w1 w2)
  have e1: "(case tr pp k k' \<omega>1 of (mu', z', cs') \<Rightarrow> view pp k' mu' z' cs') = view pp k mu1 z1 cs1"
    unfolding w1 by (rule view_tr[OF b len(1)])
  have e2: "(case tr pp k k' \<omega>2 of (mu', z', cs') \<Rightarrow> view pp k' mu' z' cs') = view pp k mu2 z2 cs2"
    unfolding w2 by (rule view_tr[OF b len(2)])
  have "view pp k mu1 z1 cs1 = view pp k mu2 z2 cs2"
    using e1 e2 by (simp only: eq)
  then have v: "view1 pp k mu1 z1 cs1 = view1 pp k mu2 z2 cs2" by (simp add: view_def)
  define \<rho> where "\<rho> = chal pp (view1 pp k mu1 z1 cs1)"
  define dK where "dK = (\<lambda>m. k m - k' m)"
  define dM where "dM = (\<lambda>a. - dot (\<rho> a) dK)"
  define dZ where "dZ = (\<lambda>a. - (dot (cgk pp (base pp k) a) dK + dot (cgm pp (base pp k) a) dM))"
  have t1: "tr pp k k' \<omega>1 = ((\<lambda>a. mu1 a - dM a), (\<lambda>a. z1 a - dZ a), shift_cs d (vanish pts) (join dK dM dZ) cs1)"
    by (simp add: w1 tr_def Let_def \<rho>_def dK_def dM_def dZ_def)
  have t2: "tr pp k k' \<omega>2 = ((\<lambda>a. mu2 a - dM a), (\<lambda>a. z2 a - dZ a), shift_cs d (vanish pts) (join dK dM dZ) cs2)"
    by (simp add: w2 tr_def Let_def \<rho>_def v[symmetric] dK_def dM_def dZ_def)
  from eq have e: "(\<lambda>a. mu1 a - dM a) = (\<lambda>a. mu2 a - dM a)" "(\<lambda>a. z1 a - dZ a) = (\<lambda>a. z2 a - dZ a)"
    "shift_cs d (vanish pts) (join dK dM dZ) cs1 = shift_cs d (vanish pts) (join dK dM dZ) cs2"
    unfolding t1 t2 by simp_all
  have "mu1 a = mu2 a" for a using fun_cong[OF e(1), of a] by simp
  moreover have "z1 a = z2 a" for a using fun_cong[OF e(2), of a] by simp
  moreover have "cs1 = cs2" using shift_cs_inj[OF len e(3)] .
  ultimately show "\<omega>1 = \<omega>2" unfolding w1 w2 by (simp add: fun_eq_iff)
qed

text \<open>Two key parts with the same public contribution give the coalition the same view.\<close>

theorem deal_cong:
  assumes b: "base pp k = base pp k'"
  shows "deal pp k = deal pp k'"
proof -
  have into: "tr pp k k' ` Om \<subseteq> Om" by (auto simp add: Om_def tr_def Let_def)
  have "card (tr pp k k' ` Om) = card Om" using tr_inj[OF b] by (rule card_image)
  then have img: "tr pp k k' ` Om = Om" using into finite_Om by (simp add: card_subset_eq)
  have m: "map_spmf (tr pp k k') (spmf_of_set Om) = spmf_of_set Om"
    using tr_inj[OF b] by (simp add: map_spmf_of_set_inj_on img)
  have "deal pp k = map_spmf (\<lambda>\<omega>. case tr pp k k' \<omega> of (mu', z', cs') \<Rightarrow> view pp k' mu' z' cs') (spmf_of_set Om)"
    unfolding deal_alt
  proof (rule map_spmf_cong[OF refl])
    fix \<omega> assume "\<omega> \<in> set_spmf (spmf_of_set Om)"
    then have w: "\<omega> \<in> Om" using finite_Om by simp
    obtain mu z cs where e: "\<omega> = (mu, z, cs)" by (cases \<omega>) auto
    have len: "length cs = d" using w by (simp add: Om_def e)
    show "(case \<omega> of (mu, z, cs) \<Rightarrow> view pp k mu z cs) = (case tr pp k k' \<omega> of (mu', z', cs') \<Rightarrow> view pp k' mu' z' cs')"
      unfolding e using view_tr[OF b len, of mu z] by simp
  qed
  also have "\<dots> = map_spmf (\<lambda>(mu', z', cs'). view pp k' mu' z' cs') (map_spmf (tr pp k k') (spmf_of_set Om))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = deal pp k'" unfolding m deal_alt ..
  finally show ?thesis .
qed

text \<open>The coalition's view of an honest dealing is simulated from the public contribution.\<close>

theorem dealer_view_simulatable: "deal pp k = sim pp (base pp k)"
  unfolding sim_def by (rule deal_cong) (simp add: pre_base)

text \<open>Jointly with the secret: given the public contribution, the view is independent of the
  key part, whatever the distribution of the key part is.\<close>

corollary dealer_view_independent:
  fixes K :: "('m \<Rightarrow> 'f) spmf"
  shows "bind_spmf K (\<lambda>k. map_spmf (Pair k) (deal pp k)) = bind_spmf K (\<lambda>k. map_spmf (Pair k) (sim pp (base pp k)))"
  by (simp add: dealer_view_simulatable)

text \<open>Several honest dealers deal independently, each with its own public parameters; the
  coalition's view of all of them is simulated from their public contributions.\<close>

primrec deal_all :: "('pp \<times> ('m \<Rightarrow> 'f)) list
    \<Rightarrow> (('p \<times> ('m + 'k + 'k \<Rightarrow> 'f) list \<times> ('k \<Rightarrow> 'f list) \<times> ('k \<Rightarrow> 'f list)) \<times> ('k \<Rightarrow> 'f list)) list spmf" where
  "deal_all [] = return_spmf []"
| "deal_all (x # xs) = do { v \<leftarrow> deal (fst x) (snd x); vs \<leftarrow> deal_all xs; return_spmf (v # vs) }"

primrec sim_all :: "('pp \<times> 'p) list
    \<Rightarrow> (('p \<times> ('m + 'k + 'k \<Rightarrow> 'f) list \<times> ('k \<Rightarrow> 'f list) \<times> ('k \<Rightarrow> 'f list)) \<times> ('k \<Rightarrow> 'f list)) list spmf" where
  "sim_all [] = return_spmf []"
| "sim_all (x # xs) = do { v \<leftarrow> sim (fst x) (snd x); vs \<leftarrow> sim_all xs; return_spmf (v # vs) }"

theorem generation_view_simulatable:
  "deal_all xs = sim_all (map (\<lambda>x. (fst x, base (fst x) (snd x))) xs)"
  by (induction xs) (simp_all add: dealer_view_simulatable)

end

section \<open>The assumptions are satisfiable\<close>

text \<open>Over GF(3329): the key part is (s, e), the public parameter is a field element A, the
  public contribution is t = A s + e, which does not determine s; one fingerprint row; a
  coalition of one receiver at the point 1, degree 1; a challenge that depends on the view.\<close>

interpretation toy_dealing: linear_dealing "[1 :: gf3329]" 1 "\<lambda>(A :: gf3329) (k :: bool \<Rightarrow> gf3329). A * k True + k False"
  "\<lambda>A p (a :: unit) m. if m then A else 1" "\<lambda>A p a. p" "\<lambda>A p a m. p" "\<lambda>A p a b. 1" "\<lambda>A v a m. fst v"
  "\<lambda>A p b. if b then 0 else p"
  by unfold_locales (simp_all add: dot_def UNIV_bool algebra_simps)

end
