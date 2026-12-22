theory Full_State
  imports MPC_Adaptive.Core_Protocol
begin

text \<open>
  The state of a corrupted set before the key is opened, with the checks in it.

  \<open>Core_Protocol\<close> gives a corrupted party its shares of the x values and nothing else. Here a
  session also holds
  \<^item> a blind sharing B1 of degree d,
  \<^item> one zero-secret sharing O of degree 2d per bit, which masks the square messages
    \<open>x\<^sub>i * x\<^sub>i + O\<^sub>i\<close>,
  \<^item> zero-secret blinds B2 and B3 of degree 2d,
  \<^item> three public challenges, drawn after all of these,
  and every party posts the three check values
    C1 = B1 + \<Sum> \<gamma>1 x,   C2 = B2 + \<Sum> \<gamma>2 O,   C3 = B3 + \<Sum> \<gamma>3 (x * x - y)
  where y are the public squares. A challenge for one bit is a vector over the base field,
  indexed by the finite type \<open>'kk\<close>, and it multiplies a base-field value coordinate by
  coordinate; so a check value is a function \<open>'kk \<Rightarrow> gf3329\<close>, and the combination of a vector
  \<open>v\<close> with a challenge \<open>\<gamma>\<close> is \<open>cmb \<gamma> v\<close>.

  The view \<open>fview C\<close> of a set C contains the core view, the challenges, the three check values
  and the square message of every party (the protocol sends a square message to one collector
  only; here everybody sees all of them), and for every party of C its shares of B1, O, B2
  and B3.

  \<open>full_ext\<close>: this view, jointly with the whole core randomness, is distributed as a function
  \<open>fG\<close> of the core view and of independent uniform values, jointly with the core randomness.
  The reason is that each of the four published families is a one-time pad on the coefficients
  of a polynomial: the published polynomial is a translate of a uniform one, and a corrupted
  party's share of a blind is the published value minus a function of its x share.
\<close>

section \<open>Combination with a challenge\<close>

definition cmb :: "('kk \<Rightarrow> 'b::finite \<Rightarrow> gf3329) \<Rightarrow> ('b \<Rightarrow> gf3329) \<Rightarrow> ('kk \<Rightarrow> gf3329)" where
  "cmb \<gamma> v = (\<lambda>k. \<Sum>b\<in>UNIV. \<gamma> k b * v b)"

lemma vlinear_cmb:
  fixes \<gamma> :: "'kk \<Rightarrow> 'b::finite \<Rightarrow> gf3329"
  shows "vlinear (cmb \<gamma>)"
  unfolding vlinear_def
proof (intro conjI allI)
  fix u v
  show "cmb \<gamma> (\<lambda>i. u i + v i) = (\<lambda>m. cmb \<gamma> u m + cmb \<gamma> v m)"
    by (simp add: cmb_def distrib_left sum.distrib)
next
  fix c u
  have "(\<Sum>b\<in>UNIV. \<gamma> k b * (c * u b)) = c * (\<Sum>b\<in>UNIV. \<gamma> k b * u b)" for k
    by (simp add: sum_distrib_left mult.left_commute)
  then show "cmb \<gamma> (\<lambda>i. c * u i) = (\<lambda>m. c * cmb \<gamma> u m)" by (simp add: cmb_def)
qed

lemma cmb_zero: "cmb \<gamma> (\<lambda>_. 0) = (\<lambda>_. 0)"
  by (simp add: cmb_def)

section \<open>Translating the coefficients of a sharing\<close>

text \<open>\<open>vadd ts cs\<close> adds the list \<open>ts\<close> to the coefficient list \<open>cs\<close> position by position. It is
  defined by positions of \<open>cs\<close> so that it is a translation of \<open>cs\<close> whatever the length of
  \<open>ts\<close> is.\<close>

definition vadd :: "('a \<Rightarrow> 'f::field) list \<Rightarrow> ('a \<Rightarrow> 'f) list \<Rightarrow> ('a \<Rightarrow> 'f) list" where
  "vadd ts cs = map (\<lambda>i. \<lambda>m. (cs ! i) m + (ts ! i) m) [0..<length cs]"

lemma length_vadd [simp]: "length (vadd ts cs) = length cs"
  by (simp add: vadd_def)

lemma vadd_map2: "length ts = length cs \<Longrightarrow> vadd ts cs = map2 (\<lambda>c c'. \<lambda>m. c m + c' m) cs ts"
  by (rule nth_equalityI) (simp_all add: vadd_def)

lemma shamir_vadd:
  assumes "length ts = length cs"
  shows "shamir_eval (\<lambda>m. s m + s' m) (vadd ts cs) x = (\<lambda>m. shamir_eval s cs x m + shamir_eval s' ts x m)"
  using shamir_eval_add[of cs ts s s' x] assms by (simp add: vadd_map2)

lemma sadd_uniform:
  fixes a :: "'a::finite \<Rightarrow> 'f::{field,finite}"
  shows "map_spmf (\<lambda>s. \<lambda>m. s m + a m) (spmf_of_set UNIV) = spmf_of_set UNIV"
  by (rule uniform_translate) (rule injI, simp add: fun_eq_iff)

lemma vadd_uniform:
  fixes ts :: "('a::finite \<Rightarrow> 'f::{field,finite}) list"
  shows "map_spmf (vadd ts) (iid k (spmf_of_set UNIV)) = iid k (spmf_of_set UNIV)"
proof -
  let ?U = "spmf_of_set (UNIV :: ('a \<Rightarrow> 'f) set)"
  have tr: "map_spmf (\<lambda>c. \<lambda>m. c m + (ts ! i) m) ?U = map_spmf (\<lambda>c. c) ?U" for i
    by (simp add: sadd_uniform)
  have "map_spmf (vadd ts) (iid k ?U) = map_spmf (\<lambda>cs. map (\<lambda>i. \<lambda>m. (cs ! i) m + (ts ! i) m) [0..<k]) (iid k ?U)"
  proof (rule map_spmf_cong[OF refl])
    fix cs assume "cs \<in> set_spmf (iid k ?U)"
    then have "length cs = k" by (rule set_iid_length)
    then show "vadd ts cs = map (\<lambda>i. \<lambda>m. (cs ! i) m + (ts ! i) m) [0..<k]" by (simp add: vadd_def)
  qed
  also have "\<dots> = map_spmf (\<lambda>cs. map (\<lambda>i. cs ! i) [0..<k]) (iid k ?U)"
    by (rule iid_map_pos[where f="\<lambda>i c. \<lambda>m. c m + (ts ! i) m" and g="\<lambda>i c. c"]) (rule tr)
  also have "\<dots> = map_spmf (\<lambda>cs. cs) (iid k ?U)"
  proof (rule map_spmf_cong[OF refl])
    fix cs assume "cs \<in> set_spmf (iid k ?U)"
    then have "length cs = k" by (rule set_iid_length)
    then show "map (\<lambda>i. cs ! i) [0..<k] = cs" using map_nth[of cs] by simp
  qed
  finally show ?thesis by simp
qed

section \<open>The squares of the shares are a sharing of the square, of twice the degree\<close>

text \<open>\<open>hsq s cs\<close> are the coefficients 1..2d of the square of the polynomial with constant term
  \<open>s\<close> and coefficients \<open>cs\<close>, coordinate by coordinate.\<close>

definition hsq :: "('a \<Rightarrow> 'f::field) \<Rightarrow> ('a \<Rightarrow> 'f) list \<Rightarrow> ('a \<Rightarrow> 'f) list" where
  "hsq s cs = map (\<lambda>k. \<lambda>b. coeff (Poly (s b # map (\<lambda>c. c b) cs) * Poly (s b # map (\<lambda>c. c b) cs)) (Suc k))
     [0..<2 * length cs]"

lemma length_hsq [simp]: "length (hsq s cs) = 2 * length cs"
  by (simp add: hsq_def)

lemma Poly_coeff_upto:
  fixes q :: "'f::field poly"
  assumes "degree q \<le> m"
  shows "Poly (map (coeff q) [0..<Suc m]) = q"
proof (rule poly_eqI)
  fix k
  show "coeff (Poly (map (coeff q) [0..<Suc m])) k = coeff q k"
  proof (cases "k < Suc m")
    case True
    then show ?thesis by (simp add: nth_default_def del: upt_Suc)
  next
    case False
    then have "degree q < k" using assms by simp
    then have "coeff q k = 0" by (rule coeff_eq_0)
    then show ?thesis using False by (simp add: nth_default_def del: upt_Suc)
  qed
qed

lemma sq_sharing:
  fixes s :: "'a \<Rightarrow> 'f::field"
  shows "shamir_eval (\<lambda>b. s b * s b) (hsq s cs) x = (\<lambda>b. shamir_eval s cs x b * shamir_eval s cs x b)"
proof (rule ext)
  fix b
  define p where "p = Poly (s b # map (\<lambda>c. c b) cs)"
  define q where "q = p * p"
  have dp: "degree p \<le> length cs"
  proof -
    have "degree p \<le> length (s b # map (\<lambda>c. c b) cs) - 1" unfolding p_def by (rule degree_Poly_less)
    also have "length (s b # map (\<lambda>c. c b) cs) - 1 = length cs" by simp
    finally show ?thesis .
  qed
  have "degree q \<le> degree p + degree p" unfolding q_def by (rule degree_mult_le)
  then have dq: "degree q \<le> 2 * length cs" using dp by simp
  have "poly q 0 = poly p 0 * poly p 0" unfolding q_def by (rule poly_mult)
  moreover have "poly p 0 = s b" unfolding p_def by simp
  ultimately have pq0: "poly q 0 = s b * s b" by simp
  have q0: "coeff q 0 = s b * s b" by (simp only: poly_0_coeff_0[symmetric] pq0)
  have m: "map (\<lambda>c. c b) (hsq s cs) = map (\<lambda>k. coeff q (Suc k)) [0..<2 * length cs]"
    by (simp only: hsq_def q_def p_def map_map o_def)
  have "Poly (s b * s b # map (\<lambda>c. c b) (hsq s cs)) = Poly (map (coeff q) [0..<Suc (2 * length cs)])"
    by (simp only: m q0[symmetric] map_upt_Suc)
  also have "\<dots> = q" by (rule Poly_coeff_upto[OF dq])
  finally have E: "Poly (s b * s b # map (\<lambda>c. c b) (hsq s cs)) = q" .
  have "shamir_eval (\<lambda>b. s b * s b) (hsq s cs) x b = poly q x" by (simp only: shamir_eval_def E)
  also have "\<dots> = poly p x * poly p x" by (simp add: q_def)
  also have "\<dots> = shamir_eval s cs x b * shamir_eval s cs x b" by (simp add: shamir_eval_def p_def)
  finally show "shamir_eval (\<lambda>b. s b * s b) (hsq s cs) x b = shamir_eval s cs x b * shamir_eval s cs x b" .
qed

section \<open>The session with its checks\<close>

text \<open>
  What a session draws besides the core randomness, in this order: the challenges
  \<open>(\<gamma>1, \<gamma>2, \<gamma>3)\<close>; the blind B1 as its secret and d coefficients; the 2d coefficients of the
  masks O (one polynomial per bit, secret 0); the 2d coefficients of B2 and of B3 (secret 0).
\<close>

type_synonym ('b, 'kk) fext =
  "(('kk \<Rightarrow> 'b \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329))
   \<times> (('kk \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> gf3329) list)
   \<times> ('b \<Rightarrow> gf3329) list \<times> ('kk \<Rightarrow> gf3329) list \<times> ('kk \<Rightarrow> gf3329) list"

type_synonym ('b, 'kk) frand = "(gf3329 list \<times> ('b \<Rightarrow> gf3329) list) \<times> ('b, 'kk) fext"

text \<open>
  A view: the core view; the challenges; for every party its C1, its square message, its C2
  and its C3; for every corrupted party its shares of B1, O, B2 and B3.
\<close>

type_synonym ('b, 'kk) fvw =
  "(gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option))
   \<times> (('kk \<Rightarrow> 'b \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329))
   \<times> ('kk \<Rightarrow> gf3329) list \<times> ('b \<Rightarrow> gf3329) list \<times> ('kk \<Rightarrow> gf3329) list \<times> ('kk \<Rightarrow> gf3329) list
   \<times> (nat \<Rightarrow> (('kk \<Rightarrow> gf3329) \<times> ('b \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> gf3329)) option)"

context core_session
begin

definition fmu :: "('b, 'kk::finite) frand spmf" where
  "fmu = pair_spmf smu
     (pair_spmf (pair_spmf (spmf_of_set UNIV) (pair_spmf (spmf_of_set UNIV) (spmf_of_set UNIV)))
       (pair_spmf (pair_spmf (spmf_of_set UNIV) (iid d (spmf_of_set UNIV)))
         (pair_spmf (iid (2 * d) (spmf_of_set UNIV))
           (pair_spmf (iid (2 * d) (spmf_of_set UNIV)) (iid (2 * d) (spmf_of_set UNIV))))))"

definition fview :: "nat set \<Rightarrow> ('b, 'kk::finite) frand \<Rightarrow> ('b, 'kk) fvw" where
  "fview C = (\<lambda>(r, (\<gamma>1, \<gamma>2, \<gamma>3), (b1s, b1c), oc, b2c, b3c).
     (cview C r, (\<gamma>1, \<gamma>2, \<gamma>3),
      map (\<lambda>i. \<lambda>k. shamir_eval b1s b1c (pts ! i) k + cmb \<gamma>1 (xsh r i) k) [0..<n],
      map (\<lambda>i. \<lambda>b. xsh r i b * xsh r i b + shamir_eval (\<lambda>_. 0) oc (pts ! i) b) [0..<n],
      map (\<lambda>i. \<lambda>k. shamir_eval (\<lambda>_. 0) b2c (pts ! i) k + cmb \<gamma>2 (shamir_eval (\<lambda>_. 0) oc (pts ! i)) k) [0..<n],
      map (\<lambda>i. \<lambda>k. shamir_eval (\<lambda>_. 0) b3c (pts ! i) k
                   + cmb \<gamma>3 (\<lambda>b. xsh r i b * xsh r i b - x0 (fst r) b * x0 (fst r) b) k) [0..<n],
      \<lambda>j. if j \<in> C then Some (shamir_eval b1s b1c (pts ! j), shamir_eval (\<lambda>_. 0) oc (pts ! j),
                               shamir_eval (\<lambda>_. 0) b2c (pts ! j), shamir_eval (\<lambda>_. 0) b3c (pts ! j))
          else None))"

definition fres :: "nat set \<Rightarrow> ('b, 'kk::finite) fvw \<Rightarrow> ('b, 'kk) fvw" where
  "fres C = (\<lambda>(v, g, c1, w, c2, c3, pv). (cres C v, g, c1, w, c2, c3, \<lambda>j. if j \<in> C then pv j else None))"

lemma fview_res: "C \<subseteq> C' \<Longrightarrow> fview C r' = fres C (fview C' r')"
  by (auto simp add: fview_def fres_def cview_def cres_def split_def fun_eq_iff)

lemma lossless_smu: "lossless_spmf smu"
proof -
  have "(1 :: gf3329) \<in> gf_units" by (simp add: gf_units_def)
  then have "gf_units \<noteq> {}" by auto
  then have "lossless_spmf (spmf_of_set gf_units)" by simp
  then show ?thesis by (simp add: smu_def pair_spmf_alt_def lossless_iid)
qed

lemma lossless_fmu: "lossless_spmf fmu"
  by (simp add: fmu_def pair_spmf_alt_def lossless_smu lossless_iid)

text \<open>
  The independent values the view is produced from: three challenges, and uniform coefficients
  for the four published polynomials (C1 with its constant term, the square messages, C2, C3).
  As a distribution this is what a session draws besides its core randomness.
\<close>

definition flk :: "('b, 'kk::finite) fext spmf" where
  "flk = pair_spmf (pair_spmf (spmf_of_set UNIV) (pair_spmf (spmf_of_set UNIV) (spmf_of_set UNIV)))
       (pair_spmf (pair_spmf (spmf_of_set UNIV) (iid d (spmf_of_set UNIV)))
         (pair_spmf (iid (2 * d) (spmf_of_set UNIV))
           (pair_spmf (iid (2 * d) (spmf_of_set UNIV)) (iid (2 * d) (spmf_of_set UNIV)))))"

lemma fmu_flk: "fmu = pair_spmf smu flk"
  by (simp add: fmu_def flk_def)

text \<open>
  The view from the core view \<open>v\<close> and a sample \<open>((\<gamma>1, \<gamma>2, \<gamma>3), (p1s, p1c), W, P2, P3)\<close>:
  the published values are the evaluations of the sampled polynomials (the square messages
  have the public squares as constant term, C2 and C3 have constant term 0), and a corrupted
  party j with x share \<open>the (snd v j)\<close> gets as its share of B1 the value C1 minus the
  combination of its x share, as its mask share its square message minus the square of its
  x share, and as its shares of B2 and B3 the values C2 and C3 minus the combinations of that
  mask share and of the square of its x share minus the public square.
\<close>

definition fG :: "nat set \<Rightarrow> gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option) \<Rightarrow> ('b, 'kk::finite) fext \<Rightarrow> ('b, 'kk) fvw" where
  "fG C v = (\<lambda>((\<gamma>1, \<gamma>2, \<gamma>3), (p1s, p1c), W, P2, P3).
     (v, (\<gamma>1, \<gamma>2, \<gamma>3),
      map (\<lambda>i. shamir_eval p1s p1c (pts ! i)) [0..<n],
      map (\<lambda>i. shamir_eval (\<lambda>b. fst v ! idx b) W (pts ! i)) [0..<n],
      map (\<lambda>i. shamir_eval (\<lambda>_. 0) P2 (pts ! i)) [0..<n],
      map (\<lambda>i. shamir_eval (\<lambda>_. 0) P3 (pts ! i)) [0..<n],
      \<lambda>j. if j \<in> C then
            Some (\<lambda>k. shamir_eval p1s p1c (pts ! j) k - cmb \<gamma>1 (the (snd v j)) k,
                  \<lambda>b. shamir_eval (\<lambda>b. fst v ! idx b) W (pts ! j) b - the (snd v j) b * the (snd v j) b,
                  \<lambda>k. shamir_eval (\<lambda>_. 0) P2 (pts ! j) k
                      - cmb \<gamma>2 (\<lambda>b. shamir_eval (\<lambda>b. fst v ! idx b) W (pts ! j) b
                                    - the (snd v j) b * the (snd v j) b) k,
                  \<lambda>k. shamir_eval (\<lambda>_. 0) P3 (pts ! j) k
                      - cmb \<gamma>3 (\<lambda>b. the (snd v j) b * the (snd v j) b - fst v ! idx b) k)
          else None))"

subsection \<open>The change of variables\<close>

text \<open>
  For a fixed core randomness \<open>r\<close>: from what the session drew to the coefficients of the four
  published polynomials. Each component is a translation of one drawn value by something that
  depends on \<open>r\<close>, the challenges and (for C2) the masks.
\<close>

definition ftr :: "gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> ('b, 'kk::finite) fext \<Rightarrow> ('b, 'kk) fext" where
  "ftr r = (\<lambda>((\<gamma>1, \<gamma>2, \<gamma>3), (b1s, b1c), oc, b2c, b3c).
     ((\<gamma>1, \<gamma>2, \<gamma>3),
      (\<lambda>k. b1s k + cmb \<gamma>1 (x0 (fst r)) k, vadd (map (cmb \<gamma>1) (snd r)) b1c),
      vadd (hsq (x0 (fst r)) (snd r)) oc,
      vadd (map (cmb \<gamma>2) oc) b2c,
      vadd (map (cmb \<gamma>3) (hsq (x0 (fst r)) (snd r))) b3c))"

text \<open>The four published families in the new coordinates, for every party.\<close>

lemma c1_shape:
  fixes \<gamma>1 :: "'kk::finite \<Rightarrow> 'b \<Rightarrow> gf3329"
  assumes "length Xc = d" "length b1c = d"
  shows "shamir_eval (\<lambda>k. b1s k + cmb \<gamma>1 (x0 xs) k) (vadd (map (cmb \<gamma>1) Xc) b1c) (pts ! i)
       = (\<lambda>k. shamir_eval b1s b1c (pts ! i) k + cmb \<gamma>1 (xsh (xs, Xc) i) k)"
proof -
  have "cmb \<gamma>1 (xsh (xs, Xc) i) = shamir_eval (cmb \<gamma>1 (x0 xs)) (map (cmb \<gamma>1) Xc) (pts ! i)"
    by (simp add: xsh_def shamir_eval_linear[OF vlinear_cmb])
  then show ?thesis
    using assms shamir_vadd[of "map (cmb \<gamma>1) Xc" b1c b1s "cmb \<gamma>1 (x0 xs)" "pts ! i"] by simp
qed

lemma xsq_shape:
  "xsh (xs, Xc) i b * xsh (xs, Xc) i b = shamir_eval (\<lambda>b. x0 xs b * x0 xs b) (hsq (x0 xs) Xc) (pts ! i) b"
  by (simp add: xsh_def sq_sharing)

lemma sqmsg_shape:
  assumes "length Xc = d" "length oc = 2 * d"
  shows "shamir_eval (\<lambda>b. x0 xs b * x0 xs b) (vadd (hsq (x0 xs) Xc) oc) (pts ! i)
       = (\<lambda>b. xsh (xs, Xc) i b * xsh (xs, Xc) i b + shamir_eval (\<lambda>_. 0) oc (pts ! i) b)"
proof -
  have "shamir_eval (\<lambda>b. x0 xs b * x0 xs b) (vadd (hsq (x0 xs) Xc) oc) (pts ! i)
      = (\<lambda>b. shamir_eval (\<lambda>_. 0) oc (pts ! i) b + shamir_eval (\<lambda>b. x0 xs b * x0 xs b) (hsq (x0 xs) Xc) (pts ! i) b)"
    using assms shamir_vadd[of "hsq (x0 xs) Xc" oc "\<lambda>_. 0" "\<lambda>b. x0 xs b * x0 xs b" "pts ! i"] by simp
  also have "\<dots> = (\<lambda>b. xsh (xs, Xc) i b * xsh (xs, Xc) i b + shamir_eval (\<lambda>_. 0) oc (pts ! i) b)"
    by (simp add: xsq_shape[symmetric] add.commute)
  finally show ?thesis .
qed

lemma c2_shape:
  fixes \<gamma>2 :: "'kk::finite \<Rightarrow> 'b \<Rightarrow> gf3329"
  assumes "length oc = 2 * d" "length b2c = 2 * d"
  shows "shamir_eval (\<lambda>_. 0) (vadd (map (cmb \<gamma>2) oc) b2c) (pts ! i)
       = (\<lambda>k. shamir_eval (\<lambda>_. 0) b2c (pts ! i) k + cmb \<gamma>2 (shamir_eval (\<lambda>_. 0) oc (pts ! i)) k)"
proof -
  have "cmb \<gamma>2 (shamir_eval (\<lambda>_. 0) oc (pts ! i)) = shamir_eval (\<lambda>_. 0) (map (cmb \<gamma>2) oc) (pts ! i)"
    by (simp add: shamir_eval_linear[OF vlinear_cmb] cmb_zero)
  then show ?thesis
    using assms shamir_vadd[of "map (cmb \<gamma>2) oc" b2c "\<lambda>_. 0" "\<lambda>_. 0" "pts ! i"] by simp
qed

lemma c3_shape:
  fixes \<gamma>3 :: "'kk::finite \<Rightarrow> 'b \<Rightarrow> gf3329"
  assumes "length Xc = d" "length b3c = 2 * d"
  shows "shamir_eval (\<lambda>_. 0) (vadd (map (cmb \<gamma>3) (hsq (x0 xs) Xc)) b3c) (pts ! i)
       = (\<lambda>k. shamir_eval (\<lambda>_. 0) b3c (pts ! i) k
              + cmb \<gamma>3 (\<lambda>b. xsh (xs, Xc) i b * xsh (xs, Xc) i b - x0 xs b * x0 xs b) k)"
proof -
  let ?hs = "hsq (x0 xs) Xc"
  have a: "(\<lambda>b. xsh (xs, Xc) i b * xsh (xs, Xc) i b - x0 xs b * x0 xs b) = shamir_eval (\<lambda>_. 0) ?hs (pts ! i)"
    using shamir_eval_secret_add[of "\<lambda>_. 0" "\<lambda>b. x0 xs b * x0 xs b" ?hs "pts ! i"]
    by (simp add: xsq_shape fun_eq_iff)
  have "cmb \<gamma>3 (\<lambda>b. xsh (xs, Xc) i b * xsh (xs, Xc) i b - x0 xs b * x0 xs b)
      = cmb \<gamma>3 (shamir_eval (\<lambda>_. 0) ?hs (pts ! i))"
    by (rule arg_cong[where f="cmb \<gamma>3", OF a])
  also have "\<dots> = shamir_eval (\<lambda>_. 0) (map (cmb \<gamma>3) ?hs) (pts ! i)"
    by (simp add: shamir_eval_linear[OF vlinear_cmb] cmb_zero)
  finally have b: "cmb \<gamma>3 (\<lambda>b. xsh (xs, Xc) i b * xsh (xs, Xc) i b - x0 xs b * x0 xs b)
      = shamir_eval (\<lambda>_. 0) (map (cmb \<gamma>3) ?hs) (pts ! i)" .
  show ?thesis
    unfolding b using assms shamir_vadd[of "map (cmb \<gamma>3) ?hs" b3c "\<lambda>_. 0" "\<lambda>_. 0" "pts ! i"] by simp
qed

text \<open>The real view is \<open>fG\<close> of the core view and the translated sample.\<close>

lemma view_shape:
  fixes \<gamma>1 \<gamma>2 \<gamma>3 :: "'kk::finite \<Rightarrow> 'b \<Rightarrow> gf3329"
  assumes lx: "length xs = length bl" and lX: "length Xc = d"
    and l1: "length b1c = d" and lo: "length oc = 2 * d" and l2: "length b2c = 2 * d" and l3: "length b3c = 2 * d"
  shows "fview C ((xs, Xc), (\<gamma>1, \<gamma>2, \<gamma>3), (b1s, b1c), oc, b2c, b3c)
       = fG C (cview C (xs, Xc)) (ftr (xs, Xc) ((\<gamma>1, \<gamma>2, \<gamma>3), (b1s, b1c), oc, b2c, b3c))"
proof -
  have yq: "sqs xs ! idx b = x0 xs b * x0 xs b" for b
    using idx(1)[of b] by (simp add: sqs_def x0_def lx)
  note h1 = c1_shape[OF lX l1]
  note hW = sqmsg_shape[OF lX lo]
  note h2 = c2_shape[OF lo l2]
  note h3 = c3_shape[OF lX l3]
  show ?thesis
    by (auto simp add: fview_def fG_def ftr_def cview_def yq h1 hW h2 h3 fun_eq_iff cong: if_cong)
qed

text \<open>The change of variables preserves the distribution: one translation for each drawn
  value, the one of B2 for fixed masks, the one of the masks last.\<close>

lemma ftr_flk: "map_spmf (ftr r) flk = (flk :: ('b, 'kk::finite) fext spmf)"
proof -
  let ?Uc = "spmf_of_set (UNIV :: ('kk \<Rightarrow> 'b \<Rightarrow> gf3329) set)"
  let ?Uk = "spmf_of_set (UNIV :: ('kk \<Rightarrow> gf3329) set)"
  let ?Ik = "iid d ?Uk"
  let ?O = "iid (2 * d) (spmf_of_set (UNIV :: ('b \<Rightarrow> gf3329) set))"
  let ?B = "iid (2 * d) ?Uk"
  let ?hs = "hsq (x0 (fst r)) (snd r)"
  have flk': "(flk :: ('b, 'kk) fext spmf)
      = bind_spmf ?Uc (\<lambda>\<gamma>1. bind_spmf ?Uc (\<lambda>\<gamma>2. bind_spmf ?Uc (\<lambda>\<gamma>3.
        bind_spmf ?Uk (\<lambda>b1s. bind_spmf ?Ik (\<lambda>b1c. bind_spmf ?O (\<lambda>oc.
        bind_spmf ?B (\<lambda>b2c. bind_spmf ?B (\<lambda>b3c.
          return_spmf ((\<gamma>1, \<gamma>2, \<gamma>3), (b1s, b1c), oc, b2c, b3c)))))))))"
    by (simp add: flk_def pair_spmf_alt_def bind_spmf_assoc)
  have "map_spmf (ftr r) (flk :: ('b, 'kk) fext spmf)
      = bind_spmf ?Uc (\<lambda>\<gamma>1. bind_spmf ?Uc (\<lambda>\<gamma>2. bind_spmf ?Uc (\<lambda>\<gamma>3.
        bind_spmf (map_spmf (\<lambda>s. \<lambda>k. s k + cmb \<gamma>1 (x0 (fst r)) k) ?Uk) (\<lambda>p1s.
        bind_spmf (map_spmf (vadd (map (cmb \<gamma>1) (snd r))) ?Ik) (\<lambda>p1c.
        bind_spmf ?O (\<lambda>oc.
        bind_spmf (map_spmf (vadd (map (cmb \<gamma>2) oc)) ?B) (\<lambda>P2.
        bind_spmf (map_spmf (vadd (map (cmb \<gamma>3) ?hs)) ?B) (\<lambda>P3.
          return_spmf ((\<gamma>1, \<gamma>2, \<gamma>3), (p1s, p1c), vadd ?hs oc, P2, P3)))))))))"
    unfolding flk' by (simp add: ftr_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots>
      = bind_spmf ?Uc (\<lambda>\<gamma>1. bind_spmf ?Uc (\<lambda>\<gamma>2. bind_spmf ?Uc (\<lambda>\<gamma>3.
        bind_spmf ?Uk (\<lambda>p1s. bind_spmf ?Ik (\<lambda>p1c. bind_spmf ?O (\<lambda>oc.
        bind_spmf ?B (\<lambda>P2. bind_spmf ?B (\<lambda>P3.
          return_spmf ((\<gamma>1, \<gamma>2, \<gamma>3), (p1s, p1c), vadd ?hs oc, P2, P3)))))))))"
    by (simp only: sadd_uniform vadd_uniform)
  also have "\<dots>
      = bind_spmf ?Uc (\<lambda>\<gamma>1. bind_spmf ?Uc (\<lambda>\<gamma>2. bind_spmf ?Uc (\<lambda>\<gamma>3.
        bind_spmf ?Uk (\<lambda>p1s. bind_spmf ?Ik (\<lambda>p1c. bind_spmf (map_spmf (vadd ?hs) ?O) (\<lambda>W.
        bind_spmf ?B (\<lambda>P2. bind_spmf ?B (\<lambda>P3.
          return_spmf ((\<gamma>1, \<gamma>2, \<gamma>3), (p1s, p1c), W, P2, P3)))))))))"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots>
      = bind_spmf ?Uc (\<lambda>\<gamma>1. bind_spmf ?Uc (\<lambda>\<gamma>2. bind_spmf ?Uc (\<lambda>\<gamma>3.
        bind_spmf ?Uk (\<lambda>p1s. bind_spmf ?Ik (\<lambda>p1c. bind_spmf ?O (\<lambda>W.
        bind_spmf ?B (\<lambda>P2. bind_spmf ?B (\<lambda>P3.
          return_spmf ((\<gamma>1, \<gamma>2, \<gamma>3), (p1s, p1c), W, P2, P3)))))))))"
    by (simp only: vadd_uniform)
  also have "\<dots> = flk" by (simp only: flk')
  finally show ?thesis .
qed

subsection \<open>The extended view from the core view and independent values\<close>

text \<open>The statement holds for every set C; the two bounds on C are not used.\<close>

lemma full_ext_any:
  "map_spmf (\<lambda>r'. (fview C r', Some (fst r'))) (fmu :: ('b, 'kk::finite) frand spmf)
   = map_spmf (\<lambda>t. (fG C (cview C (fst t)) (snd t), Some (fst t))) (pair_spmf smu flk)"
proof -
  have "map_spmf (\<lambda>r'. (fview C r', Some (fst r'))) (fmu :: ('b, 'kk) frand spmf)
      = map_spmf (\<lambda>t. (fG C (cview C (fst t)) (ftr (fst t) (snd t)), Some (fst t))) (pair_spmf smu flk)"
    unfolding fmu_flk
  proof (rule map_spmf_cong[OF refl])
    fix t :: "('b, 'kk) frand"
    assume t: "t \<in> set_spmf (pair_spmf smu flk)"
    obtain xs Xc \<gamma>1 \<gamma>2 \<gamma>3 b1s b1c oc b2c b3c
      where e: "t = ((xs, Xc), (\<gamma>1, \<gamma>2, \<gamma>3), (b1s, b1c), oc, b2c, b3c)"
      by (cases t) auto
    have s: "xs \<in> set_spmf (iid (length bl) (spmf_of_set gf_units))" "Xc \<in> set_spmf (iid d (spmf_of_set UNIV))"
      using t by (simp_all add: e smu_def)
    have f: "b1c \<in> set_spmf (iid d (spmf_of_set UNIV))" "oc \<in> set_spmf (iid (2 * d) (spmf_of_set UNIV))"
        "b2c \<in> set_spmf (iid (2 * d) (spmf_of_set UNIV))" "b3c \<in> set_spmf (iid (2 * d) (spmf_of_set UNIV))"
      using t by (simp_all add: e flk_def)
    have vs: "fview C ((xs, Xc), (\<gamma>1, \<gamma>2, \<gamma>3), (b1s, b1c), oc, b2c, b3c)
        = fG C (cview C (xs, Xc)) (ftr (xs, Xc) ((\<gamma>1, \<gamma>2, \<gamma>3), (b1s, b1c), oc, b2c, b3c))"
      by (rule view_shape[OF units_support(1)[OF s(1)] set_iid_length[OF s(2)] set_iid_length[OF f(1)]
            set_iid_length[OF f(2)] set_iid_length[OF f(3)] set_iid_length[OF f(4)]])
    show "(fview C t, Some (fst t)) = (fG C (cview C (fst t)) (ftr (fst t) (snd t)), Some (fst t))"
      by (simp only: e fst_conv snd_conv vs)
  qed
  also have "\<dots> = smu \<bind> (\<lambda>r. map_spmf (\<lambda>e. (fG C (cview C r) e, Some r)) (map_spmf (ftr r) flk))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = smu \<bind> (\<lambda>r. map_spmf (\<lambda>e. (fG C (cview C r) e, Some r)) flk)"
    by (simp only: ftr_flk)
  also have "\<dots> = map_spmf (\<lambda>t. (fG C (cview C (fst t)) (snd t), Some (fst t))) (pair_spmf smu flk)"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  finally show ?thesis .
qed

lemma full_ext:
  assumes "C \<subseteq> {..<n}" "card C \<le> d"
  shows "map_spmf (\<lambda>r'. (fview C r', Some (fst r'))) fmu
       = map_spmf (\<lambda>t. (fG C (cview C (fst t)) (snd t), Some (fst t))) (pair_spmf smu flk)"
  by (rule full_ext_any)

end

subsection \<open>The rows of the shared randomness r under the first check\<close>

text \<open>
  In the code the rows of r are rows of the same extracted family as the bit candidates, so
  the first check value of a party is C1 = B1 + \<Sum> \<gamma>1 x + \<Sum> \<gamma>r r: one blind, one combination,
  with a challenge \<open>\<gamma>r\<close> for the rows of r drawn with the others (\<open>Party::check\<close>: the loop over
  \<open>rows[BLIND..]\<close> of type 0 runs over the bit candidates and then the rows of r). Nothing else
  that is published depends on r.

  \<open>fviewz\<close> is the view of \<open>fview\<close> with that term added to every C1 value, with the challenge
  \<open>\<gamma>r\<close>, and with the shares of r of the corrupted parties (\<open>cviewz\<close>). \<open>full_ext_z\<close>: this view
  is a function \<open>fGz\<close> of the core view with r and of independent uniform values, jointly with
  the core randomness. The reason is the one of \<open>full_ext\<close>: B1 is a one-time pad on the whole
  combination.
\<close>

type_synonym ('b, 'w, 'kk) zext = "('kk \<Rightarrow> 'w \<Rightarrow> gf3329) \<times> ('b, 'kk) fext"

type_synonym ('b, 'w, 'kk) fvwz =
  "((gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option)) \<times> (nat \<Rightarrow> ('w \<Rightarrow> gf3329) option))
   \<times> ('kk \<Rightarrow> 'w \<Rightarrow> gf3329)
   \<times> (('kk \<Rightarrow> 'b \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> 'b \<Rightarrow> gf3329))
   \<times> ('kk \<Rightarrow> gf3329) list \<times> ('b \<Rightarrow> gf3329) list \<times> ('kk \<Rightarrow> gf3329) list \<times> ('kk \<Rightarrow> gf3329) list
   \<times> (nat \<Rightarrow> (('kk \<Rightarrow> gf3329) \<times> ('b \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> gf3329)) option)"

text \<open>A corrupted party's share of B1 from the published C1: the combination of its share of
  r is subtracted.\<close>

definition zpv :: "('kk \<Rightarrow> 'w::finite \<Rightarrow> gf3329) \<Rightarrow> (nat \<Rightarrow> ('w \<Rightarrow> gf3329) option)
    \<Rightarrow> (nat \<Rightarrow> (('kk \<Rightarrow> gf3329) \<times> 'o \<times> 'p \<times> 'q) option) \<Rightarrow> nat \<Rightarrow> (('kk \<Rightarrow> gf3329) \<times> 'o \<times> 'p \<times> 'q) option" where
  "zpv \<gamma>r kv pw = (\<lambda>j. case pw j of None \<Rightarrow> None
     | Some (b1, o1, b2, b3) \<Rightarrow> Some (\<lambda>k. b1 k - cmb \<gamma>r (the (kv j)) k, o1, b2, b3))"

context core_session
begin

definition flkz :: "('b, 'w, 'kk::finite) zext spmf" where
  "flkz = pair_spmf (spmf_of_set UNIV) flk"

definition fmuz :: "(((gf3329 list \<times> ('b \<Rightarrow> gf3329) list) \<times> (('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list)) \<times> ('b, 'w, 'kk::finite) zext) spmf" where
  "fmuz = pair_spmf smuz flkz"

definition fviewz :: "nat set
    \<Rightarrow> ((gf3329 list \<times> ('b \<Rightarrow> gf3329) list) \<times> (('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list)) \<times> ('b, 'w, 'kk::finite) zext
    \<Rightarrow> ('b, 'w, 'kk) fvwz" where
  "fviewz C = (\<lambda>((r, q), \<gamma>r, e). case fview C (r, e) of (v, g, c1, w, c2, c3, pw) \<Rightarrow>
     ((v, kview pts C q), \<gamma>r, g, map (\<lambda>i. \<lambda>k. (c1 ! i) k + cmb \<gamma>r (ksh pts q i) k) [0..<n], w, c2, c3, pw))"

definition fresz :: "nat set \<Rightarrow> ('b, 'w, 'kk::finite) fvwz \<Rightarrow> ('b, 'w, 'kk) fvwz" where
  "fresz C = (\<lambda>((v, kv), \<gamma>r, g, c1, w, c2, c3, pw).
     ((cres C v, \<lambda>j. if j \<in> C then kv j else None), \<gamma>r, g, c1, w, c2, c3, \<lambda>j. if j \<in> C then pw j else None))"

lemma fviewz_res: "C \<subseteq> C' \<Longrightarrow> fviewz C r' = fresz C (fviewz C' r')"
  by (auto simp add: fviewz_def fresz_def fview_def kview_def cview_def cres_def split_def fun_eq_iff)

lemma lossless_fmuz: "lossless_spmf (fmuz :: (_ \<times> ('b, 'w, 'kk::finite) zext) spmf)"
proof -
  have "lossless_spmf (flk :: ('b, 'kk) fext spmf)" by (simp add: flk_def pair_spmf_alt_def lossless_iid)
  then show ?thesis by (simp add: fmuz_def flkz_def smuz_def pair_spmf_alt_def lossless_smu lossless_rmu)
qed

text \<open>The view from the core view with r and a sample: the view \<open>fG\<close> of the bit part, the
  challenge \<open>\<gamma>r\<close>, the shares of r, and for a corrupted party its share of B1 as the published
  C1 minus both combinations.\<close>

definition fGz :: "nat set \<Rightarrow> (gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option)) \<times> (nat \<Rightarrow> ('w \<Rightarrow> gf3329) option)
    \<Rightarrow> ('b, 'w, 'kk::finite) zext \<Rightarrow> ('b, 'w, 'kk) fvwz" where
  "fGz C vz = (\<lambda>(\<gamma>r, e). case fG C (fst vz) e of (v, g, c1, w, c2, c3, pw) \<Rightarrow>
     ((v, snd vz), \<gamma>r, g, c1, w, c2, c3, zpv \<gamma>r (snd vz) pw))"

text \<open>For fixed \<open>\<gamma>r\<close> and a fixed sharing of r: the blind B1 moved by the combination of r.\<close>

definition ztr :: "('kk::finite \<Rightarrow> 'w \<Rightarrow> gf3329) \<Rightarrow> ('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list \<Rightarrow> ('b, 'kk) fext \<Rightarrow> ('b, 'kk) fext" where
  "ztr \<gamma>r q = (\<lambda>(g, (b1s, b1c), rest). (g, (\<lambda>k. b1s k + cmb \<gamma>r (fst q) k, vadd (map (cmb \<gamma>r) (snd q)) b1c), rest))"

lemma ztr_flk: "map_spmf (ztr \<gamma>r q) flk = (flk :: ('b, 'kk::finite) fext spmf)"
proof -
  let ?Uc = "spmf_of_set (UNIV :: ('kk \<Rightarrow> 'b \<Rightarrow> gf3329) set)"
  let ?Uk = "spmf_of_set (UNIV :: ('kk \<Rightarrow> gf3329) set)"
  let ?Ik = "iid d ?Uk"
  let ?O = "iid (2 * d) (spmf_of_set (UNIV :: ('b \<Rightarrow> gf3329) set))"
  let ?B = "iid (2 * d) ?Uk"
  have flk': "(flk :: ('b, 'kk) fext spmf)
      = bind_spmf ?Uc (\<lambda>\<gamma>1. bind_spmf ?Uc (\<lambda>\<gamma>2. bind_spmf ?Uc (\<lambda>\<gamma>3.
        bind_spmf ?Uk (\<lambda>b1s. bind_spmf ?Ik (\<lambda>b1c. bind_spmf ?O (\<lambda>oc.
        bind_spmf ?B (\<lambda>b2c. bind_spmf ?B (\<lambda>b3c.
          return_spmf ((\<gamma>1, \<gamma>2, \<gamma>3), (b1s, b1c), oc, b2c, b3c)))))))))"
    by (simp add: flk_def pair_spmf_alt_def bind_spmf_assoc)
  have "map_spmf (ztr \<gamma>r q) (flk :: ('b, 'kk) fext spmf)
      = bind_spmf ?Uc (\<lambda>\<gamma>1. bind_spmf ?Uc (\<lambda>\<gamma>2. bind_spmf ?Uc (\<lambda>\<gamma>3.
        bind_spmf (map_spmf (\<lambda>s. \<lambda>k. s k + cmb \<gamma>r (fst q) k) ?Uk) (\<lambda>b1s.
        bind_spmf (map_spmf (vadd (map (cmb \<gamma>r) (snd q))) ?Ik) (\<lambda>b1c. bind_spmf ?O (\<lambda>oc.
        bind_spmf ?B (\<lambda>b2c. bind_spmf ?B (\<lambda>b3c.
          return_spmf ((\<gamma>1, \<gamma>2, \<gamma>3), (b1s, b1c), oc, b2c, b3c)))))))))"
    unfolding flk' by (simp add: ztr_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = bind_spmf ?Uc (\<lambda>\<gamma>1. bind_spmf ?Uc (\<lambda>\<gamma>2. bind_spmf ?Uc (\<lambda>\<gamma>3.
        bind_spmf ?Uk (\<lambda>b1s. bind_spmf ?Ik (\<lambda>b1c. bind_spmf ?O (\<lambda>oc.
        bind_spmf ?B (\<lambda>b2c. bind_spmf ?B (\<lambda>b3c.
          return_spmf ((\<gamma>1, \<gamma>2, \<gamma>3), (b1s, b1c), oc, b2c, b3c)))))))))"
    by (simp only: sadd_uniform vadd_uniform)
  also have "\<dots> = flk" by (simp only: flk')
  finally show ?thesis .
qed

lemma c1z_shape:
  fixes \<gamma>r :: "'kk::finite \<Rightarrow> 'w \<Rightarrow> gf3329"
  assumes "length cs = d" "length b1c = d"
  shows "shamir_eval (\<lambda>k. b1s k + cmb \<gamma>r s k) (vadd (map (cmb \<gamma>r) cs) b1c) x
       = (\<lambda>k. shamir_eval b1s b1c x k + cmb \<gamma>r (shamir_eval s cs x) k)"
proof -
  have "cmb \<gamma>r (shamir_eval s cs x) = shamir_eval (cmb \<gamma>r s) (map (cmb \<gamma>r) cs) x"
    by (simp add: shamir_eval_linear[OF vlinear_cmb])
  then show ?thesis
    using assms shamir_vadd[of "map (cmb \<gamma>r) cs" b1c b1s "cmb \<gamma>r s" x] by simp
qed

text \<open>The view with r is the view of the bit part for the moved blind, with the corrupted
  parties' shares of B1 moved back.\<close>

lemma fviewz_shape:
  fixes \<gamma>r :: "'kk::finite \<Rightarrow> 'w \<Rightarrow> gf3329" and e :: "('b, 'kk) fext"
  assumes lq: "length (snd q) = d" and le: "length (snd (fst (snd e))) = d"
  shows "fviewz C ((r, q), \<gamma>r, e)
       = (case fview C (r, ztr \<gamma>r q e) of (v, g, c1, w, c2, c3, pw) \<Rightarrow>
           ((v, kview pts C q), \<gamma>r, g, c1, w, c2, c3, zpv \<gamma>r (kview pts C q) pw))"
proof -
  obtain \<gamma>1 \<gamma>2 \<gamma>3 b1s b1c oc b2c b3c where e: "e = ((\<gamma>1, \<gamma>2, \<gamma>3), (b1s, b1c), oc, b2c, b3c)"
    by (cases e) auto
  have l1: "length b1c = d" using le by (simp add: e)
  have sh: "shamir_eval (\<lambda>k. b1s k + cmb \<gamma>r (fst q) k) (vadd (map (cmb \<gamma>r) (snd q)) b1c) x
       = (\<lambda>k. shamir_eval b1s b1c x k + cmb \<gamma>r (shamir_eval (fst q) (snd q) x) k)" for x
    by (rule c1z_shape[OF lq l1])
  show "fviewz C ((r, q), \<gamma>r, e)
       = (case fview C (r, ztr \<gamma>r q e) of (v, g, c1, w, c2, c3, pw) \<Rightarrow>
           ((v, kview pts C q), \<gamma>r, g, c1, w, c2, c3, zpv \<gamma>r (kview pts C q) pw))"
    by (auto simp add: fviewz_def fview_def ztr_def e sh kview_def ksh_def zpv_def fun_eq_iff add.assoc cong: map_cong)
qed

lemma full_ext_z:
  "map_spmf (\<lambda>r'. (fviewz C r', Some (fst r'))) (fmuz :: (_ \<times> ('b, 'w, 'kk::finite) zext) spmf)
   = map_spmf (\<lambda>t. (fGz C (cviewz C (fst t)) (snd t), Some (fst t))) (pair_spmf smuz flkz)"
proof -
  let ?Ug = "spmf_of_set (UNIV :: ('kk \<Rightarrow> 'w \<Rightarrow> gf3329) set)"
  let ?flk = "flk :: ('b, 'kk) fext spmf"
  define Hz where "Hz \<gamma>r kv t = (case t of (v, g, c1, w, c2, c3, pw) \<Rightarrow>
           ((v, kv), \<gamma>r, g, c1, w, c2, c3, zpv \<gamma>r kv pw))"
    for \<gamma>r :: "'kk \<Rightarrow> 'w \<Rightarrow> gf3329" and kv :: "nat \<Rightarrow> ('w \<Rightarrow> gf3329) option" and t :: "('b, 'kk) fvw"
  define K where "K q \<gamma>r x = (Hz \<gamma>r (kview pts C q) (fst x), map_option (\<lambda>r. (r, q)) (snd x))"
    for q :: "('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list" and \<gamma>r :: "'kk \<Rightarrow> 'w \<Rightarrow> gf3329"
    and x :: "('b, 'kk) fvw \<times> (gf3329 list \<times> ('b \<Rightarrow> gf3329) list) option"
  have "map_spmf (\<lambda>r'. (fviewz C r', Some (fst r'))) (fmuz :: (_ \<times> ('b, 'w, 'kk) zext) spmf)
      = map_spmf (\<lambda>r'. (Hz (fst (snd r')) (kview pts C (snd (fst r'))) (fview C (fst (fst r'), ztr (fst (snd r')) (snd (fst r')) (snd (snd r')))),
            Some (fst r'))) fmuz"
  proof (rule map_spmf_cong[OF refl])
    fix r' :: "((gf3329 list \<times> ('b \<Rightarrow> gf3329) list) \<times> (('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list)) \<times> ('b, 'w, 'kk) zext"
    assume s: "r' \<in> set_spmf fmuz"
    obtain r q \<gamma>r e where r': "r' = ((r, q), \<gamma>r, e)" by (cases r') auto
    have "snd q \<in> set_spmf (iid d (spmf_of_set UNIV))" using s by (auto simp add: r' fmuz_def smuz_def rmu_def)
    then have lq: "length (snd q) = d" by (rule set_iid_length)
    have "snd (fst (snd e)) \<in> set_spmf (iid d (spmf_of_set UNIV))" using s by (auto simp add: r' fmuz_def flkz_def flk_def)
    then have le: "length (snd (fst (snd e))) = d" by (rule set_iid_length)
    show "(fviewz C r', Some (fst r'))
        = (Hz (fst (snd r')) (kview pts C (snd (fst r'))) (fview C (fst (fst r'), ztr (fst (snd r')) (snd (fst r')) (snd (snd r')))), Some (fst r'))"
      by (simp add: r' Hz_def fviewz_shape[OF lq le])
  qed
  also have "\<dots> = smu \<bind> (\<lambda>r. rmu \<bind> (\<lambda>q. ?Ug \<bind> (\<lambda>\<gamma>r. map_spmf (ztr \<gamma>r q) ?flk \<bind> (\<lambda>e.
        return_spmf (Hz \<gamma>r (kview pts C q) (fview C (r, e)), Some (r, q))))))"
    by (simp add: fmuz_def flkz_def smuz_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = smu \<bind> (\<lambda>r. rmu \<bind> (\<lambda>q. ?Ug \<bind> (\<lambda>\<gamma>r. ?flk \<bind> (\<lambda>e.
        return_spmf (Hz \<gamma>r (kview pts C q) (fview C (r, e)), Some (r, q))))))"
    by (simp only: ztr_flk)
  also have "\<dots> = rmu \<bind> (\<lambda>q. smu \<bind> (\<lambda>r. ?Ug \<bind> (\<lambda>\<gamma>r. ?flk \<bind> (\<lambda>e.
        return_spmf (Hz \<gamma>r (kview pts C q) (fview C (r, e)), Some (r, q))))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = rmu \<bind> (\<lambda>q. ?Ug \<bind> (\<lambda>\<gamma>r. smu \<bind> (\<lambda>r. ?flk \<bind> (\<lambda>e.
        return_spmf (Hz \<gamma>r (kview pts C q) (fview C (r, e)), Some (r, q))))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = rmu \<bind> (\<lambda>q. ?Ug \<bind> (\<lambda>\<gamma>r. map_spmf (K q \<gamma>r) (map_spmf (\<lambda>r'. (fview C r', Some (fst r'))) (fmu :: ('b, 'kk) frand spmf))))"
    by (simp add: fmu_flk K_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = rmu \<bind> (\<lambda>q. ?Ug \<bind> (\<lambda>\<gamma>r. map_spmf (K q \<gamma>r)
        (map_spmf (\<lambda>t. (fG C (cview C (fst t)) (snd t), Some (fst t))) (pair_spmf smu ?flk))))"
    by (simp only: full_ext_any)
  also have "\<dots> = rmu \<bind> (\<lambda>q. ?Ug \<bind> (\<lambda>\<gamma>r. smu \<bind> (\<lambda>r. ?flk \<bind> (\<lambda>e.
        return_spmf (Hz \<gamma>r (kview pts C q) (fG C (cview C r) e), Some (r, q))))))"
    by (simp add: K_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = rmu \<bind> (\<lambda>q. smu \<bind> (\<lambda>r. ?Ug \<bind> (\<lambda>\<gamma>r. ?flk \<bind> (\<lambda>e.
        return_spmf (Hz \<gamma>r (kview pts C q) (fG C (cview C r) e), Some (r, q))))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = smu \<bind> (\<lambda>r. rmu \<bind> (\<lambda>q. ?Ug \<bind> (\<lambda>\<gamma>r. ?flk \<bind> (\<lambda>e.
        return_spmf (Hz \<gamma>r (kview pts C q) (fG C (cview C r) e), Some (r, q))))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = map_spmf (\<lambda>t. (fGz C (cviewz C (fst t)) (snd t), Some (fst t))) (pair_spmf smuz flkz)"
    by (simp add: flkz_def smuz_def fGz_def cviewz_def Hz_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  finally show ?thesis .
qed

end

end
