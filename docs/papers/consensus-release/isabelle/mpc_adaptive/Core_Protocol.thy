theory Core_Protocol
  imports Adaptive_Sim Share_Through
begin

text \<open>
  The unpacked honest-majority core as an instance of \<open>adaptive_keygen\<close>.

  One session, n parties at the points 1..n of GF(3329), degree d. What is modelled:
  \<^item> the parties hold a degree-d sharing of one nonzero field element x per key bit. Its secret
    is uniform on the nonzero residues and its other coefficients are uniform (this is what the
    deal and its extraction deliver; lemma \<open>uniform_hom_image\<close> of \<open>Share_Through\<close> is the
    statement that one honest contribution to a sum makes the sum uniform);
  \<^item> the squares y = x * x are public;
  \<^item> the bit of x is (x * u + 1) / 2 for the public u = 1 / (canonical root of y), so every
    party's share of the bit is an affine function of its share of x;
  \<^item> the secret vector and the error vector are linear maps \<open>Ls\<close>, \<open>Le\<close> of the bit shares, the
    public vector is \<open>A \<rho> s + e\<close>, and the encapsulation key encodes it together with \<open>\<rho>\<close>;
  \<^item> before the opening a corrupted party gives up its share of every x; nothing else it holds
    at that point is modelled (see the report for what the checks and the masked square shares
    add to its state);
  \<^item> in the opening round every party publishes its share of the public vector; a party keeps
    its share of the secret vector and nothing else.
\<close>

section \<open>The bit of a nonzero residue as a public affine function\<close>

lemma gf_two_nz: "(2 :: gf3329) \<noteq> 0"
proof -
  have "(1 + 1 :: gf3329) \<noteq> 0" by transfer simp
  then show ?thesis by simp
qed

lemma gf_bit_neg:
  assumes "x \<noteq> 0"
  shows "gf_bit (- x) \<longleftrightarrow> \<not> gf_bit x"
proof -
  have "gf_res x \<noteq> 0" using assms by (simp add: gf_res_zero)
  then have r: "0 < rep_gf x" "rep_gf x < 3329" using rep_gf_range[of x] by (simp_all add: gf_res_def)
  have "rep_gf (- x) = 3329 - rep_gf x" using r by (simp add: uminus_gf3329.rep_eq zmod_zminus1_eq_if)
  then show ?thesis using r by (auto simp add: gf_bit_def gf_res_def nat_le_iff)
qed

definition uy :: "gf3329 \<Rightarrow> gf3329" where
  "uy z = inverse (gf_of (mlkem_field.croot (gf_res z)))"

lemma x_uy:
  assumes "x \<noteq> 0"
  shows "x * uy (x * x) = (if gf_bit x then 1 else - 1)"
proof (cases "gf_bit x")
  case True
  then have "gf_res x = mlkem_field.croot (gf_res (x * x))" using gf_bit_iff_canonical_root[OF assms] by simp
  then have "gf_of (mlkem_field.croot (gf_res (x * x))) = x" using gf_of_res[of x] by simp
  then show ?thesis using True assms by (simp add: uy_def)
next
  case False
  have nz: "- x \<noteq> 0" using assms by simp
  have "gf_bit (- x)" using False gf_bit_neg[OF assms] by simp
  then have "gf_res (- x) = mlkem_field.croot (gf_res (- x * - x))" using gf_bit_iff_canonical_root[OF nz] by simp
  then have "gf_of (mlkem_field.croot (gf_res (x * x))) = - x" using gf_of_res[of "- x"] by simp
  then show ?thesis using False assms by (simp add: uy_def)
qed

lemma uy_nz: "x \<noteq> 0 \<Longrightarrow> uy (x * x) \<noteq> 0"
  using x_uy[of x] by (auto split: if_split_asm)

lemma bit_affine: "x \<noteq> 0 \<Longrightarrow> (x * uy (x * x) + 1) / 2 = of_bool (gf_bit x)"
  using gf_two_nz by (simp add: x_uy)

definition bof :: "('b \<Rightarrow> gf3329) \<Rightarrow> ('b \<Rightarrow> gf3329) \<Rightarrow> ('b \<Rightarrow> gf3329)" where
  "bof u v = (\<lambda>b. (v b * u b + 1) / 2)"

definition unb :: "('b \<Rightarrow> gf3329) \<Rightarrow> ('b \<Rightarrow> gf3329) \<Rightarrow> ('b \<Rightarrow> gf3329)" where
  "unb u w = (\<lambda>b. (2 * w b - 1) / u b)"

lemma bof_unb: "(\<And>b. u b \<noteq> 0) \<Longrightarrow> bof u (unb u w) = w"
  using gf_two_nz by (simp add: bof_def unb_def fun_eq_iff)

lemma inj_unb: "(\<And>b. u b \<noteq> 0) \<Longrightarrow> inj (unb u)"
  by (rule inj_on_inverseI[where g="bof u"]) (simp add: bof_unb)

lemma bof_shamir:
  "bof u (shamir_eval s cs x) = shamir_eval (bof u s) (map (\<lambda>c. \<lambda>b. c b * (u b / 2)) cs) x"
proof (rule ext)
  fix b
  let ?M = "map (\<lambda>c. \<lambda>b. c b * (u b / 2)) cs"
  have 1: "bof u v = (\<lambda>b. v b * (u b / 2) + 1 / 2)" for v
    by (simp add: bof_def fun_eq_iff add_divide_distrib)
  have 2: "(\<lambda>b. shamir_eval s cs x b * (u b / 2)) = shamir_eval (\<lambda>b. s b * (u b / 2)) ?M x"
    using shamir_eval_linear[OF vlinear_mult[of "\<lambda>b. u b / 2"], of s cs x] by simp
  have 3: "shamir_eval (\<lambda>b. s b * (u b / 2) + 1 / 2) ?M x = (\<lambda>b. shamir_eval (\<lambda>b. s b * (u b / 2)) ?M x b + 1 / 2)"
    by (rule shamir_eval_secret_add[of "\<lambda>b. s b * (u b / 2)" "\<lambda>_. 1 / 2" ?M x])
  have "bof u (shamir_eval s cs x) b = shamir_eval s cs x b * (u b / 2) + 1 / 2" by (simp add: 1)
  also have "\<dots> = shamir_eval (\<lambda>b. s b * (u b / 2)) ?M x b + 1 / 2" using fun_cong[OF 2, of b] by simp
  also have "\<dots> = shamir_eval (\<lambda>b. s b * (u b / 2) + 1 / 2) ?M x b" using fun_cong[OF 3, of b] by simp
  finally show "bof u (shamir_eval s cs x) b = shamir_eval (bof u s) ?M x b" by (simp add: 1)
qed

section \<open>The session\<close>

locale core_session =
  fixes rho_gen :: "'rho spmf"
    and enc :: "'rho \<Rightarrow> ('m::finite \<Rightarrow> gf3329) \<Rightarrow> 'ek"
    and rho_of :: "'ek \<Rightarrow> 'rho"
    and that_of :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and A :: "'rho \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and Ls Le :: "('b::finite \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and bl :: "'b list"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list"
  assumes cs_distinct_slots: "distinct slot_list"
    and cs_slots_nonempty: "slot_list \<noteq> []"
    and cs_d_less_n: "d < n"
    and cs_n_le: "n \<le> 3328"
    and cs_lossless_rho: "lossless_spmf rho_gen"
    and bl: "distinct bl" "set bl = UNIV"
    and lin: "vlinear Ls" "vlinear Le" "vlinear (A \<rho>)"
    and se_surj: "surj (\<lambda>v. (Ls v, Le v))"
    and enc_rho: "rho_of (enc \<rho> t) = \<rho>"
    and enc_that: "that_of (enc \<rho> t) = t"
begin

definition idx :: "'b \<Rightarrow> nat" where
  "idx b = the (map_of (zip bl [0..<length bl]) b)"

lemma idx: "idx b < length bl" "bl ! idx b = b"
proof -
  have "b \<in> set bl" using bl(2) by simp
  then obtain i where i: "i < length bl" "bl ! i = b" by (auto simp add: in_set_conv_nth)
  have "idx (bl ! i) = i" using i(1) bl(1) by (simp add: idx_def map_of_zip_nth)
  then show "idx b < length bl" "bl ! idx b = b" using i by simp_all
qed

definition bvec :: "bool list \<Rightarrow> 'b \<Rightarrow> gf3329" where
  "bvec bs = (\<lambda>b. of_bool (bs ! idx b))"

definition LT :: "'rho \<Rightarrow> ('b \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)" where
  "LT \<rho> v = (\<lambda>m. A \<rho> (Ls v) m + Le v m)"

text \<open>The key of a seed and a list of bits: the secret vector, and the encoded public vector.\<close>

definition key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m \<Rightarrow> gf3329)" where
  "key_of \<rho> bs = (enc \<rho> (LT \<rho> (bvec bs)), Ls (bvec bs))"

lemma lin_LT: "vlinear (LT \<rho>)"
proof -
  have "LT \<rho> = (\<lambda>v. \<lambda>m. A \<rho> (Ls v) m + Le v m)" by (rule ext) (simp add: LT_def)
  then show ?thesis using vlinear_comp_add[OF lin(1) lin(2) lin(3)[of \<rho>]] by simp
qed

lemma surj_LT: "surj (\<lambda>v. (Ls v, LT \<rho> v))"
proof (rule surjI)
  fix st :: "('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329)"
  define v where "v = inv_into UNIV (\<lambda>v. (Ls v, Le v)) (fst st, \<lambda>m. snd st m - A \<rho> (fst st) m)"
  have "(Ls v, Le v) = (fst st, \<lambda>m. snd st m - A \<rho> (fst st) m)"
    unfolding v_def by (rule surj_f_inv_f[OF se_surj])
  then have a: "Ls v = fst st" and b: "Le v = (\<lambda>m. snd st m - A \<rho> (fst st) m)" by simp_all
  show "(Ls v, LT \<rho> v) = st" by (simp add: LT_def a b prod_eq_iff)
qed

end

sublocale core_session \<subseteq> mpc_release rho_gen key_of "length bl" encaps decaps kem_key_gen n d slot_list
  by unfold_locales
     (simp_all add: cs_distinct_slots cs_slots_nonempty cs_d_less_n cs_n_le cs_lossless_rho)

context core_session
begin

abbreviation pts :: "gf3329 list" where "pts \<equiv> gf_points n"

type_synonym ('b', 'm') crand = "gf3329 list \<times> ('b' \<Rightarrow> gf3329) list"
type_synonym 'b' cvw = "gf3329 list \<times> (nat \<Rightarrow> ('b' \<Rightarrow> gf3329) option)"

text \<open>The randomness of a session up to its checks: the secrets x (one per bit) and the other
  coefficients of their sharings.\<close>

definition smu :: "(gf3329 list \<times> ('b \<Rightarrow> gf3329) list) spmf" where
  "smu = pair_spmf (iid (length bl) (spmf_of_set gf_units)) (iid d (spmf_of_set UNIV))"

definition x0 :: "gf3329 list \<Rightarrow> 'b \<Rightarrow> gf3329" where "x0 xs = (\<lambda>b. xs ! idx b)"
definition sqs :: "gf3329 list \<Rightarrow> gf3329 list" where "sqs xs = map (\<lambda>x. x * x) xs"
definition uof :: "gf3329 list \<Rightarrow> 'b \<Rightarrow> gf3329" where "uof y = (\<lambda>b. uy (y ! idx b))"

definition xsh :: "gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> nat \<Rightarrow> ('b \<Rightarrow> gf3329)" where
  "xsh r k = shamir_eval (x0 (fst r)) (snd r) (pts ! k)"

definition bsh :: "gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> nat \<Rightarrow> ('b \<Rightarrow> gf3329)" where
  "bsh r k = bof (uof (sqs (fst r))) (xsh r k)"

text \<open>Before the opening: the public squares, and the shares of x of the corrupted parties.\<close>

definition cview :: "nat set \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option)" where
  "cview C r = (sqs (fst r), \<lambda>j. if j \<in> C then Some (xsh r j) else None)"

definition cres :: "nat set \<Rightarrow> gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option) \<Rightarrow> gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option)" where
  "cres C v = (fst v, \<lambda>j. if j \<in> C then snd v j else None)"

text \<open>What a party keeps, what the opening publishes, and the key.\<close>

definition cssh :: "'rho \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> gf3329)" where
  "cssh \<pi> r k = Ls (bsh r k)"

definition ctsh :: "'rho \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> gf3329)" where
  "ctsh \<rho> r k = LT \<rho> (bsh r k)"

definition copn :: "'rho \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> ('m \<Rightarrow> gf3329) list" where
  "copn \<rho> r = map (ctsh \<rho> r) [0..<n]"

definition ckp :: "'rho \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> 'ek \<times> ('m \<Rightarrow> gf3329)" where
  "ckp \<rho> r = key_of \<rho> (map gf_bit (fst r))"

text \<open>The simulator's side: fresh coefficients for a sharing of the public vector, and the
  translation of \<open>Share_Through\<close> along the list \<open>padl n d C\<close>.\<close>

definition caux :: "('m \<Rightarrow> gf3329) list spmf" where
  "caux = iid d (spmf_of_set UNIV)"

definition ctr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> gf3329) \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)" where
  "ctr C w g k v = trsh pts (padl n d C) C w g k v"

definition csopn :: "nat set \<Rightarrow> gf3329 list \<times> ('b \<Rightarrow> gf3329) list \<Rightarrow> 'ek \<Rightarrow> ('m \<Rightarrow> gf3329) list \<Rightarrow> ('m \<Rightarrow> gf3329) list" where
  "csopn C r ek \<tau> = map (\<lambda>k. ctr C (ctsh (rho_of ek) r) (\<lambda>j. shamir_eval (that_of ek) \<tau> (pts ! j)) k
      (shamir_eval (that_of ek) \<tau> (pts ! k))) [0..<n]"

subsection \<open>Supports\<close>

lemma units_support:
  assumes "xs \<in> set_spmf (iid (length bl) (spmf_of_set gf_units))"
  shows "length xs = length bl" "x0 xs b \<noteq> 0"
proof -
  show l: "length xs = length bl" using assms by (rule set_iid_length)
  have "xs ! idx b \<in> set xs" using idx(1)[of b] l by simp
  then have "xs ! idx b \<in> set_spmf (spmf_of_set gf_units)" using assms by (rule set_iid_set[rotated])
  then show "x0 xs b \<noteq> 0" by (simp add: x0_def gf_units_def)
qed

lemma uof_nz:
  assumes "length xs = length bl" "\<And>b. x0 xs b \<noteq> 0"
  shows "uof (sqs xs) b \<noteq> 0"
  using uy_nz[OF assms(2)[of b]] idx(1)[of b] assms(1) by (simp add: uof_def sqs_def x0_def)

lemma bof_x0:
  assumes "length xs = length bl" "\<And>b. x0 xs b \<noteq> 0"
  shows "bof (uof (sqs xs)) (x0 xs) = bvec (map gf_bit xs)"
proof (rule ext)
  fix b
  show "bof (uof (sqs xs)) (x0 xs) b = bvec (map gf_bit xs) b"
    using bit_affine[OF assms(2)[of b]] idx(1)[of b] assms(1)
    by (simp add: bof_def uof_def sqs_def x0_def bvec_def)
qed

lemma chg_var:
  fixes ps :: "gf3329 list" and u :: "'b \<Rightarrow> gf3329" and s :: "'b \<Rightarrow> gf3329"
  assumes ev: "evpts ps" and lps: "length ps = d" and unz: "\<And>b. u b \<noteq> 0"
  shows "map_spmf (\<lambda>ws. cat ps s (map (unb u) ws)) (iid d (spmf_of_set UNIV)) = iid d (spmf_of_set UNIV)"
proof -
  have m: "map_spmf (map (unb u)) (iid d (spmf_of_set UNIV)) = iid d (spmf_of_set (UNIV :: ('b \<Rightarrow> gf3329) set))"
    by (simp add: iid_map uniform_translate[OF inj_unb[OF unz]])
  have "map_spmf (\<lambda>ws. cat ps s (map (unb u) ws)) (iid d (spmf_of_set UNIV))
      = map_spmf (cat ps s) (map_spmf (map (unb u)) (iid d (spmf_of_set UNIV)))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (cat ps s) (iid d (spmf_of_set UNIV))" by (simp only: m)
  also have "\<dots> = iid d (spmf_of_set UNIV)" using evpts.cat_uniform[OF ev, of s] by (simp add: lps)
  finally show ?thesis .
qed

lemma sq_bits:
  "map_spmf (\<lambda>xs. (sqs xs, map gf_bit xs)) (iid k (spmf_of_set gf_units))
   = pair_spmf (iid k (spmf_of_set gf_squares)) (iid k coin_spmf)"
proof -
  have "(\<lambda>xs. (sqs xs, map gf_bit xs)) = (\<lambda>xs. (map (\<lambda>x. x * x) xs, (\<lambda>x. x) (map gf_bit xs)))"
    by (simp add: sqs_def fun_eq_iff)
  then show ?thesis using gf_mpc_keygen_exact[of "\<lambda>x. x" k] by simp
qed

lemma sq_only: "map_spmf sqs (iid k (spmf_of_set gf_units)) = iid k (spmf_of_set gf_squares)"
proof -
  have "map_spmf fst (map_spmf (\<lambda>xs. (sqs xs, map gf_bit xs)) (iid k (spmf_of_set gf_units)))
      = map_spmf fst (pair_spmf (iid k (spmf_of_set gf_squares)) (iid k coin_spmf))"
    by (simp only: sq_bits)
  then show ?thesis by (simp add: spmf.map_comp o_def lossless_iid lossless_weight_spmfD)
qed

subsection \<open>The run in the coordinates of d parties\<close>

text \<open>
  A run whose coefficients are fixed by the bit shares \<open>ws\<close> of the d parties of \<open>padl n d C\<close>.
  The shares of the secret vector and of the public vector are then the sharings fixed by their
  secrets and by the images of \<open>ws\<close>.
\<close>

lemma run_shape:
  fixes C :: "nat set" and xs :: "gf3329 list" and ws :: "('b \<Rightarrow> gf3329) list"
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
    and xs: "length xs = length bl" "\<And>b. x0 xs b \<noteq> 0" and lw: "length ws = d"
  defines "ps \<equiv> map ((!) pts) (padl n d C)" and "u \<equiv> uof (sqs xs)"
  defines "r \<equiv> (xs, cat ps (x0 xs) (map (unb u) ws))" and "bv \<equiv> bvec (map gf_bit xs)"
  shows "\<And>i. i < d \<Longrightarrow> xsh r (padl n d C ! i) = unb u (ws ! i)"
    and "\<And>k. cssh \<pi> r k = shamir_eval (Ls bv) (cat ps (Ls bv) (map Ls ws)) (pts ! k)"
    and "\<And>k. ctsh \<rho> r k = shamir_eval (LT \<rho> bv) (cat ps (LT \<rho> bv) (map (LT \<rho>) ws)) (pts ! k)"
    and "\<And>i. i < d \<Longrightarrow> bsh r (padl n d C ! i) = ws ! i"
proof -
  have ev: "evpts ps" unfolding ps_def
    by (rule padl_points[OF gf_points(1)[OF mpc_n_le] gf_points(2)[OF mpc_n_le] gf_points(3)[OF mpc_n_le] C mpc_d_less_n])
  interpret evpts ps by (rule ev)
  note e = padl[OF C mpc_d_less_n]
  have lps: "length ps = d" by (simp add: ps_def e(3))
  have unz: "u b \<noteq> 0" for b unfolding u_def by (rule uof_nz[OF xs])
  define Xc where "Xc = cat ps (x0 xs) (map (unb u) ws)"
  have r: "r = (xs, Xc)" by (simp add: r_def Xc_def)
  have lX: "length Xc = d" unfolding Xc_def using length_cat[of "map (unb u) ws" "x0 xs"] by (simp add: lw lps)
  have eX: "evs ps (x0 xs) Xc = map (unb u) ws" unfolding Xc_def by (rule evs_cat) (simp add: lw lps)
  have fr: "uof (sqs (fst r)) = u" by (simp add: r u_def)
  have xat: "xsh r (padl n d C ! i) = unb u (ws ! i)" if "i < d" for i
  proof -
    have "evs ps (x0 xs) Xc ! i = xsh r (padl n d C ! i)" using that e(3) by (simp add: evs_def ps_def xsh_def r)
    then show ?thesis using that by (simp add: eX lw)
  qed
  have bat: "bsh r (padl n d C ! i) = ws ! i" if "i < d" for i
    by (simp add: bsh_def fr xat[OF that] bof_unb[OF unz])
  define Bc where "Bc = map (\<lambda>c. \<lambda>b. c b * (u b / 2)) Xc"
  have b0: "bof u (x0 xs) = bv" unfolding u_def bv_def by (rule bof_x0[OF xs])
  have uu: "uof (sqs xs) = u" by (simp add: u_def)
  have bx: "bsh r k = shamir_eval bv Bc (pts ! k)" for k
    by (simp add: bsh_def xsh_def r uu bof_shamir b0 Bc_def)
  have gen: "L (bsh r k) = shamir_eval (L bv) (cat ps (L bv) (map L ws)) (pts ! k)"
    if L: "vlinear L" for L :: "('b \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)" and k
  proof -
    have Lx: "L (bsh r k') = shamir_eval (L bv) (map L Bc) (pts ! k')" for k'
      unfolding bx by (rule shamir_eval_linear[OF L])
    have "evs ps (L bv) (map L Bc) = map L ws"
    proof (rule nth_equalityI)
      show "length (evs ps (L bv) (map L Bc)) = length (map L ws)" by (simp add: evs_def lps lw)
      fix i assume "i < length (evs ps (L bv) (map L Bc))"
      then have i: "i < d" by (simp add: evs_def lps)
      have "evs ps (L bv) (map L Bc) ! i = shamir_eval (L bv) (map L Bc) (pts ! (padl n d C ! i))"
        using i e(3) by (simp add: evs_def ps_def)
      also have "\<dots> = L (bsh r (padl n d C ! i))" by (rule Lx[symmetric])
      also have "\<dots> = map L ws ! i" using i by (simp add: bat lw)
      finally show "evs ps (L bv) (map L Bc) ! i = map L ws ! i" .
    qed
    then have "cat ps (L bv) (map L ws) = map L Bc"
      using cat_evs[of "map L Bc" "L bv"] by (simp add: Bc_def lX lps)
    then show ?thesis by (simp add: Lx)
  qed
  show "\<And>i. i < d \<Longrightarrow> xsh r (padl n d C ! i) = unb u (ws ! i)" by (rule xat)
  show "\<And>k. cssh \<pi> r k = shamir_eval (Ls bv) (cat ps (Ls bv) (map Ls ws)) (pts ! k)"
    by (simp add: cssh_def gen[OF lin(1)])
  show "\<And>k. ctsh \<rho> r k = shamir_eval (LT \<rho> bv) (cat ps (LT \<rho> bv) (map (LT \<rho>) ws)) (pts ! k)"
    by (simp add: ctsh_def gen[OF lin_LT])
  show "\<And>i. i < d \<Longrightarrow> bsh r (padl n d C ! i) = ws ! i" by (rule bat)
qed


subsection \<open>Both experiments as one function of independent samples\<close>

text \<open>
  A slot holds what one party of \<open>padl n d C\<close> contributes: for a party of C its bit share (the
  adversary has seen it), for another party only its shares of the secret vector and of the
  public vector. \<open>Om\<close> builds the view of C, the opening, the key and all kept shares from the
  seed, the squares, the bits and d slots.
\<close>

type_synonym ('b', 'm') cslot = "('b' \<Rightarrow> gf3329) + ('m' \<Rightarrow> gf3329) \<times> ('m' \<Rightarrow> gf3329)"

definition SR :: "nat set \<Rightarrow> 'rho \<Rightarrow> ('b \<Rightarrow> gf3329) list \<Rightarrow> (('b \<Rightarrow> gf3329) + ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329)) list" where
  "SR C \<rho> ws = map (\<lambda>i. if padl n d C ! i \<in> C then Inl (ws ! i) else Inr (Ls (ws ! i), LT \<rho> (ws ! i))) [0..<d]"

definition SI :: "nat set \<Rightarrow> ('b \<Rightarrow> gf3329) list \<Rightarrow> ('m \<Rightarrow> gf3329) list \<Rightarrow> ('m \<Rightarrow> gf3329) list
    \<Rightarrow> (('b \<Rightarrow> gf3329) + ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329)) list" where
  "SI C ws zs ts = map (\<lambda>i. if padl n d C ! i \<in> C then Inl (ws ! i) else Inr (zs ! i, ts ! i)) [0..<d]"

definition sval :: "('b \<Rightarrow> gf3329) + ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)" where
  "sval e = (case e of Inl w \<Rightarrow> Ls w | Inr st \<Rightarrow> fst st)"

definition tval :: "'rho \<Rightarrow> ('b \<Rightarrow> gf3329) + ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)" where
  "tval \<rho> e = (case e of Inl w \<Rightarrow> LT \<rho> w | Inr st \<Rightarrow> snd st)"

definition Om :: "nat set \<Rightarrow> 'rho \<Rightarrow> gf3329 list \<Rightarrow> bool list \<Rightarrow> (('b \<Rightarrow> gf3329) + ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329)) list
    \<Rightarrow> 'rho \<times> (gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option)) \<times> ('m \<Rightarrow> gf3329) list \<times> ('ek \<times> ('m \<Rightarrow> gf3329)) \<times> ('m \<Rightarrow> gf3329) list" where
  "Om C \<rho> y bits es =
     (\<rho>, (y, \<lambda>j. if j \<in> C then Some (unb (uof y) (projl (es ! posn (padl n d C) j))) else None),
      map (\<lambda>k. shamir_eval (LT \<rho> (bvec bits)) (cat (map ((!) pts) (padl n d C)) (LT \<rho> (bvec bits)) (map (tval \<rho>) es)) (pts ! k)) [0..<n],
      (enc \<rho> (LT \<rho> (bvec bits)), Ls (bvec bits)),
      map (\<lambda>k. shamir_eval (Ls (bvec bits)) (cat (map ((!) pts) (padl n d C)) (Ls (bvec bits)) (map sval es)) (pts ! k)) [0..<n])"

lemma slot_view:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and lw: "length ws = d"
    and es: "\<And>i. i < d \<Longrightarrow> padl n d C ! i \<in> C \<Longrightarrow> es ! i = Inl (ws ! i)"
    and xat: "\<And>i. i < d \<Longrightarrow> xv (padl n d C ! i) = unb u (ws ! i)"
  shows "(\<lambda>j. if j \<in> C then Some (xv j) else None)
       = (\<lambda>j. if j \<in> C then Some (unb u (projl (es ! posn (padl n d C) j))) else None)"
proof (rule ext)
  fix j
  note e = padl[OF C mpc_d_less_n]
  show "(if j \<in> C then Some (xv j) else None) = (if j \<in> C then Some (unb u (projl (es ! posn (padl n d C) j))) else None)"
  proof (cases "j \<in> C")
    case True
    then have "j \<in> set (padl n d C)" using e(4) by auto
    then obtain i where i: "i < d" "padl n d C ! i = j" using e(3) by (auto simp add: in_set_conv_nth)
    have p: "posn (padl n d C) j = i" using posn_nth[OF e(1), of i] i e(3) by simp
    show ?thesis using True i es[OF i(1)] xat[OF i(1)] by (simp add: p)
  next
    case False then show ?thesis by simp
  qed
qed

lemma real_shape:
  fixes C :: "nat set" and xs :: "gf3329 list" and ws :: "('b \<Rightarrow> gf3329) list"
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
    and xs: "length xs = length bl" "\<And>b. x0 xs b \<noteq> 0" and lw: "length ws = d"
  defines "r \<equiv> (xs, cat (map ((!) pts) (padl n d C)) (x0 xs) (map (unb (uof (sqs xs))) ws))"
  shows "(\<rho>, cview C r, copn \<rho> r, ckp \<rho> r, map (cssh \<rho> r) [0..<n]) = Om C \<rho> (sqs xs) (map gf_bit xs) (SR C \<rho> ws)"
proof -
  note rs = run_shape[OF C xs lw, folded r_def]
  have sv: "map sval (SR C \<rho> ws) = map Ls ws" by (rule nth_equalityI) (simp_all add: SR_def sval_def lw)
  have tv: "map (tval \<rho>) (SR C \<rho> ws) = map (LT \<rho>) ws" by (rule nth_equalityI) (simp_all add: SR_def tval_def lw)
  have vw: "(\<lambda>j. if j \<in> C then Some (xsh r j) else None)
      = (\<lambda>j. if j \<in> C then Some (unb (uof (sqs xs)) (projl (SR C \<rho> ws ! posn (padl n d C) j))) else None)"
    by (rule slot_view[OF C lw]) (simp_all add: SR_def rs(1))
  have fr: "fst r = xs" by (simp add: r_def)
  show ?thesis
    by (simp add: Om_def cview_def copn_def ckp_def key_of_def fr vw sv tv rs(2) rs(3))
qed

lemma ideal_shape:
  fixes C :: "nat set" and xs :: "gf3329 list" and ws :: "('b \<Rightarrow> gf3329) list"
    and zs ts :: "('m \<Rightarrow> gf3329) list" and bs :: "bool list" and \<rho> :: 'rho
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
    and xs: "length xs = length bl" "\<And>b. x0 xs b \<noteq> 0" and lw: "length ws = d"
    and lz: "length zs = d" and lt: "length ts = d"
  defines "ps \<equiv> map ((!) pts) (padl n d C)"
  defines "r \<equiv> (xs, cat ps (x0 xs) (map (unb (uof (sqs xs))) ws))"
    and "dk \<equiv> Ls (bvec bs)" and "t0 \<equiv> LT \<rho> (bvec bs)"
  defines "ek \<equiv> enc \<rho> t0" and "sh \<equiv> map (shamir_eval dk (cat ps dk zs)) pts"
  shows "(rho_of ek, cview C r, csopn C r ek (cat ps t0 ts), (ek, dk),
          map (\<lambda>j. ctr C (cssh (rho_of ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n])
       = Om C \<rho> (sqs xs) bs (SI C ws zs ts)"
proof -
  have ev: "evpts ps" unfolding ps_def
    by (rule padl_points[OF gf_points(1)[OF mpc_n_le] gf_points(2)[OF mpc_n_le] gf_points(3)[OF mpc_n_le] C mpc_d_less_n])
  interpret evpts ps by (rule ev)
  note e = padl[OF C mpc_d_less_n]
  have lps: "length ps = d" by (simp add: ps_def e(3))
  note rs = run_shape[OF C xs lw, folded ps_def, folded r_def]
  have lpts: "length pts = n" by (rule gf_points(3)[OF mpc_n_le])
  text \<open>The translation of a sharing given by its values on the d parties.\<close>
  have thr: "trsh pts (padl n d C) C w (\<lambda>i. shamir_eval s0 (cat ps s0 vs) (pts ! i)) k (shamir_eval s0 (cat ps s0 vs) (pts ! k))
           = shamir_eval s0 (cat ps s0 (map (\<lambda>i. if padl n d C ! i \<in> C then w (padl n d C ! i) else vs ! i) [0..<d])) (pts ! k)"
    if lv: "length vs = d" for w :: "nat \<Rightarrow> 'm \<Rightarrow> gf3329" and s0 :: "'m \<Rightarrow> gf3329" and vs k
  proof -
    have lc: "length (cat ps s0 vs) = length (padl n d C)" using length_cat[of vs s0] by (simp add: lv lps e(3))
    have ec: "evs ps s0 (cat ps s0 vs) = vs" by (rule evs_cat) (simp add: lv lps)
    have at: "shamir_eval s0 (cat ps s0 vs) (pts ! (padl n d C ! i)) = vs ! i" if "i < d" for i
    proof -
      have "evs ps s0 (cat ps s0 vs) ! i = shamir_eval s0 (cat ps s0 vs) (pts ! (padl n d C ! i))"
        using that e(3) by (simp add: evs_def ps_def)
      then show ?thesis by (simp add: ec)
    qed
    have m: "map (\<lambda>j. if j \<in> C then w j else shamir_eval s0 (cat ps s0 vs) (pts ! j)) (padl n d C)
        = map (\<lambda>i. if padl n d C ! i \<in> C then w (padl n d C ! i) else vs ! i) [0..<d]"
      by (rule nth_equalityI) (simp_all add: e(3) at)
    show ?thesis
      using trsh_through[OF ev[unfolded ps_def] lc, where s=s0 and C=C and w=w and k=k] by (simp add: ps_def[symmetric] m)
  qed
  have sv: "map (\<lambda>i. if padl n d C ! i \<in> C then cssh \<pi> r (padl n d C ! i) else zs ! i) [0..<d] = map sval (SI C ws zs ts)" for \<pi>
    unfolding SI_def map_map o_def by (rule map_cong[OF refl]) (simp add: sval_def cssh_def rs(4))
  have tv: "map (\<lambda>i. if padl n d C ! i \<in> C then ctsh \<rho> r (padl n d C ! i) else ts ! i) [0..<d] = map (tval \<rho>) (SI C ws zs ts)"
    unfolding SI_def map_map o_def by (rule map_cong[OF refl]) (simp add: tval_def ctsh_def rs(4))
  have S: "ctr C (cssh \<pi> r) (\<lambda>i. sh ! i) k (sh ! k) = shamir_eval dk (cat ps dk (map sval (SI C ws zs ts))) (pts ! k)"
    if k: "k < n" for k \<pi>
  proof -
    have g: "trsh pts (padl n d C) C w (\<lambda>i. sh ! i) = trsh pts (padl n d C) C w (\<lambda>i. shamir_eval dk (cat ps dk zs) (pts ! i))" for w
      by (rule trsh_local) (use C(1) in \<open>auto simp add: sh_def lpts\<close>)
    have shn: "sh ! k = shamir_eval dk (cat ps dk zs) (pts ! k)" using k by (simp add: sh_def lpts)
    show ?thesis by (simp add: ctr_def g shn thr[OF lz] sv)
  qed
  have T: "ctr C (ctsh \<rho> r) (\<lambda>j. shamir_eval t0 (cat ps t0 ts) (pts ! j)) k (shamir_eval t0 (cat ps t0 ts) (pts ! k))
        = shamir_eval t0 (cat ps t0 (map (tval \<rho>) (SI C ws zs ts))) (pts ! k)" for k
    by (simp add: ctr_def thr[OF lt] tv)
  have vw: "(\<lambda>j. if j \<in> C then Some (xsh r j) else None)
      = (\<lambda>j. if j \<in> C then Some (unb (uof (sqs xs)) (projl (SI C ws zs ts ! posn (padl n d C) j))) else None)"
    by (rule slot_view[OF C lw]) (simp_all add: SI_def rs(1))
  have fr: "fst r = xs" by (simp add: r_def)
  have ro: "rho_of ek = \<rho>" "that_of ek = t0" by (simp_all add: ek_def enc_rho enc_that)
  show ?thesis
    by (simp add: Om_def cview_def csopn_def fr vw ro T S ps_def[symmetric] dk_def[symmetric] t0_def[symmetric] ek_def[symmetric]
        cong: map_cong)
qed

subsection \<open>The slots of the two experiments have one distribution\<close>

lemma slots_eq:
  "map_spmf (SR C \<rho>) (iid d (spmf_of_set UNIV))
   = iid d (spmf_of_set UNIV) \<bind> (\<lambda>ws. iid d (spmf_of_set UNIV) \<bind> (\<lambda>zs. iid d (spmf_of_set UNIV) \<bind> (\<lambda>ts.
       return_spmf (SI C ws zs ts))))"
proof -
  let ?V = "spmf_of_set (UNIV :: ('b \<Rightarrow> gf3329) set)"
  let ?W = "spmf_of_set (UNIV :: ('m \<Rightarrow> gf3329) set)"
  let ?q = "pair_spmf ?V (pair_spmf ?W ?W)"
  define f :: "nat \<Rightarrow> ('b \<Rightarrow> gf3329) \<Rightarrow> ('b \<Rightarrow> gf3329) + ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329)"
    where "f i w = (if padl n d C ! i \<in> C then Inl w else Inr (Ls w, LT \<rho> w))" for i w
  define g :: "nat \<Rightarrow> ('b \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329) \<Rightarrow> ('b \<Rightarrow> gf3329) + ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329)"
    where "g i t = (if padl n d C ! i \<in> C then Inl (fst t) else Inr (snd t))" for i t
  have ST: "map_spmf (\<lambda>w. (Ls w, LT \<rho> w)) ?V = spmf_of_set UNIV"
    by (rule uniform_linear_pair[OF lin(1) lin_LT surj_LT])
  have fg: "map_spmf (f i) ?V = map_spmf (g i) ?q" for i
  proof (cases "padl n d C ! i \<in> C")
    case True
    have fi: "f i = Inl" by (rule ext) (simp add: f_def True)
    have gi: "g i = (\<lambda>t. Inl (fst t))" by (rule ext) (simp add: g_def True)
    have fq: "map_spmf fst ?q = ?V" by (simp add: lossless_weight_spmfD)
    have "map_spmf (f i) ?V = map_spmf Inl ?V" by (simp only: fi)
    also have "\<dots> = map_spmf Inl (map_spmf fst ?q)" by (simp only: fq)
    also have "\<dots> = map_spmf (g i) ?q" unfolding gi by (simp only: spmf.map_comp o_def)
    finally show ?thesis .
  next
    case False
    have fi: "f i = (\<lambda>w. Inr (Ls w, LT \<rho> w))" by (rule ext) (simp add: f_def False)
    have gi: "g i = (\<lambda>t. Inr (snd t))" by (rule ext) (simp add: g_def False)
    have "map_spmf snd ?q = scale_spmf (weight_spmf ?V) (pair_spmf ?W ?W)" by (rule map_snd_pair_spmf)
    also have "\<dots> = pair_spmf ?W ?W" by (simp add: lossless_weight_spmfD)
    also have "\<dots> = spmf_of_set UNIV" by (simp add: pair_spmf_of_set)
    finally have sq: "map_spmf snd ?q = spmf_of_set UNIV" .
    have "map_spmf (f i) ?V = map_spmf Inr (map_spmf (\<lambda>w. (Ls w, LT \<rho> w)) ?V)"
      unfolding fi by (simp only: spmf.map_comp o_def)
    also have "\<dots> = map_spmf Inr (map_spmf snd ?q)" by (simp only: ST sq)
    also have "\<dots> = map_spmf (g i) ?q" unfolding gi by (simp only: spmf.map_comp o_def)
    finally show ?thesis .
  qed
  have "map_spmf (SR C \<rho>) (iid d ?V) = map_spmf (\<lambda>xs. map (\<lambda>i. f i (xs ! i)) [0..<d]) (iid d ?V)"
    by (rule map_spmf_cong[OF refl]) (simp add: SR_def f_def)
  also have "\<dots> = map_spmf (\<lambda>ys. map (\<lambda>i. g i (ys ! i)) [0..<d]) (iid d ?q)"
    by (rule iid_map_pos) (rule fg)
  also have "\<dots> = iid d ?V \<bind> (\<lambda>ws. iid d ?W \<bind> (\<lambda>zs. iid d ?W \<bind> (\<lambda>ts.
       return_spmf (map (\<lambda>i. g i (zip ws (zip zs ts) ! i)) [0..<d]))))"
  proof -
    have z: "iid d ?q = map_spmf (\<lambda>(ws, zt). zip ws zt) (pair_spmf (iid d ?V)
        (map_spmf (\<lambda>(zs, ts). zip zs ts) (pair_spmf (iid d ?W) (iid d ?W))))"
      by (simp only: iid_unzip)
    show ?thesis unfolding z
      by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  qed
  also have "\<dots> = iid d ?V \<bind> (\<lambda>ws. iid d ?W \<bind> (\<lambda>zs. iid d ?W \<bind> (\<lambda>ts. return_spmf (SI C ws zs ts))))"
  proof (intro bind_spmf_cong refl)
    fix ws zs ts
    assume "ws \<in> set_spmf (iid d ?V)" "zs \<in> set_spmf (iid d ?W)" "ts \<in> set_spmf (iid d ?W)"
    then have l: "length ws = d" "length zs = d" "length ts = d" by (auto dest: set_iid_length)
    have "map (\<lambda>i. g i (zip ws (zip zs ts) ! i)) [0..<d] = SI C ws zs ts"
      unfolding SI_def by (rule map_cong[OF refl]) (simp add: g_def l)
    then show "return_spmf (map (\<lambda>i. g i (zip ws (zip zs ts) ! i)) [0..<d]) = return_spmf (SI C ws zs ts)" by simp
  qed
  finally show ?thesis .
qed

subsection \<open>The fact the simulation needs, for a fixed corrupted set\<close>

lemma core_static:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
  shows "map_spmf (\<lambda>(\<pi>, r). (\<pi>, cview C r, copn \<pi> r, ckp \<pi> r, map (cssh \<pi> r) [0..<n])) (pair_spmf rho_gen smu)
       = map_spmf (\<lambda>(r, (ek, dk, sh), x). (rho_of ek, cview C r, csopn C r ek x, (ek, dk),
              map (\<lambda>j. ctr C (cssh (rho_of ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n]))
           (pair_spmf smu (pair_spmf key_and_shares caux))"
proof -
  let ?ps = "map ((!) pts) (padl n d C)"
  let ?U = "iid (length bl) (spmf_of_set gf_units)"
  let ?V = "iid d (spmf_of_set (UNIV :: ('b \<Rightarrow> gf3329) set))"
  let ?W = "iid d (spmf_of_set (UNIV :: ('m \<Rightarrow> gf3329) set))"
  let ?B = "iid (length bl) coin_spmf"
  let ?Q = "iid (length bl) (spmf_of_set gf_squares)"
  have ev: "evpts ?ps"
    by (rule padl_points[OF gf_points(1)[OF mpc_n_le] gf_points(2)[OF mpc_n_le] gf_points(3)[OF mpc_n_le] C mpc_d_less_n])
  have lps: "length ?ps = d" by (simp add: padl(3)[OF C mpc_d_less_n])
  have lp: "length (padl n d C) = d" by (rule padl(3)[OF C mpc_d_less_n])
  have catW: "map_spmf (cat ?ps s) ?W = ?W" for s :: "'m \<Rightarrow> gf3329"
    using evpts.cat_uniform[OF ev, of s] by (simp add: lp)

  text \<open>The session randomness, with the coefficients given by the bit shares of d parties.\<close>
  have smu': "smu = ?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>ws. return_spmf (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws))))"
  proof -
    have "smu = ?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>Xc :: ('b \<Rightarrow> gf3329) list. return_spmf (xs, Xc)))" by (simp add: smu_def pair_spmf_alt_def)
    also have "\<dots> = ?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>ws. return_spmf (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws))))"
    proof (rule bind_spmf_cong[OF refl])
      fix xs assume xs: "xs \<in> set_spmf ?U"
      note sup = units_support[OF xs]
      have "?V \<bind> (\<lambda>Xc :: ('b \<Rightarrow> gf3329) list. return_spmf (xs, Xc))
          = map_spmf (\<lambda>ws. cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)) ?V \<bind> (\<lambda>Xc :: ('b \<Rightarrow> gf3329) list. return_spmf (xs, Xc))"
        by (simp only: chg_var[OF ev lps uof_nz[OF sup]])
      also have "\<dots> = ?V \<bind> (\<lambda>ws. return_spmf (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)))"
        by (simp add: bind_map_spmf o_def)
      finally show "?V \<bind> (\<lambda>Xc :: ('b \<Rightarrow> gf3329) list. return_spmf (xs, Xc))
          = ?V \<bind> (\<lambda>ws. return_spmf (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)))" .
    qed
    finally show ?thesis .
  qed

  text \<open>The functionality's sample and the simulator's coefficients, by their values on d parties.\<close>
  have ka: "pair_spmf key_and_shares caux = rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs. ?W \<bind> (\<lambda>zs. ?W \<bind> (\<lambda>ts.
      return_spmf ((enc \<rho> (LT \<rho> (bvec bs)), Ls (bvec bs),
                    map (shamir_eval (Ls (bvec bs)) (cat ?ps (Ls (bvec bs)) zs)) pts),
                   cat ?ps (LT \<rho> (bvec bs)) ts)))))"
  proof -
    have "pair_spmf key_and_shares caux = rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs. ?W \<bind> (\<lambda>\<sigma>. ?W \<bind> (\<lambda>\<tau> :: ('m \<Rightarrow> gf3329) list.
        return_spmf ((enc \<rho> (LT \<rho> (bvec bs)), Ls (bvec bs), map (shamir_eval (Ls (bvec bs)) \<sigma>) pts), \<tau>)))))"
      unfolding pair_spmf_alt_def key_and_shares_def
      by (simp add: bits_keygen_def key_of_def caux_def shamir_share_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs.
        map_spmf (cat ?ps (Ls (bvec bs))) ?W \<bind> (\<lambda>\<sigma>. map_spmf (cat ?ps (LT \<rho> (bvec bs))) ?W \<bind> (\<lambda>\<tau> :: ('m \<Rightarrow> gf3329) list.
        return_spmf ((enc \<rho> (LT \<rho> (bvec bs)), Ls (bvec bs), map (shamir_eval (Ls (bvec bs)) \<sigma>) pts), \<tau>)))))"
      by (simp only: catW)
    also have "\<dots> = rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs. ?W \<bind> (\<lambda>zs. ?W \<bind> (\<lambda>ts.
      return_spmf ((enc \<rho> (LT \<rho> (bvec bs)), Ls (bvec bs),
                    map (shamir_eval (Ls (bvec bs)) (cat ?ps (Ls (bvec bs)) zs)) pts),
                   cat ?ps (LT \<rho> (bvec bs)) ts)))))"
      by (simp add: bind_map_spmf o_def)
    finally show ?thesis .
  qed

  text \<open>The protocol.\<close>
  have real: "map_spmf (\<lambda>(\<pi>, r). (\<pi>, cview C r, copn \<pi> r, ckp \<pi> r, map (cssh \<pi> r) [0..<n])) (pair_spmf rho_gen smu)
      = rho_gen \<bind> (\<lambda>\<rho>. ?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>ws. return_spmf (Om C \<rho> (sqs xs) (map gf_bit xs) (SR C \<rho> ws)))))"
  proof -
    have "map_spmf (\<lambda>(\<pi>, r). (\<pi>, cview C r, copn \<pi> r, ckp \<pi> r, map (cssh \<pi> r) [0..<n])) (pair_spmf rho_gen smu)
        = rho_gen \<bind> (\<lambda>\<rho>. ?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>ws.
            return_spmf (\<rho>, cview C (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)),
              copn \<rho> (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)),
              ckp \<rho> (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)),
              map (cssh \<rho> (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws))) [0..<n]))))"
      unfolding smu' by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = rho_gen \<bind> (\<lambda>\<rho>. ?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>ws. return_spmf (Om C \<rho> (sqs xs) (map gf_bit xs) (SR C \<rho> ws)))))"
    proof (intro bind_spmf_cong refl)
      fix \<rho> xs ws assume xs: "xs \<in> set_spmf ?U" and w: "ws \<in> set_spmf ?V"
      show "return_spmf (\<rho>, cview C (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)),
              copn \<rho> (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)),
              ckp \<rho> (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)),
              map (cssh \<rho> (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws))) [0..<n])
          = return_spmf (Om C \<rho> (sqs xs) (map gf_bit xs) (SR C \<rho> ws))"
        using real_shape[OF C units_support[OF xs] set_iid_length[OF w], of \<rho>] by simp
    qed
    finally show ?thesis .
  qed

  text \<open>The simulation.\<close>
  have ideal: "map_spmf (\<lambda>(r, (ek, dk, sh), x). (rho_of ek, cview C r, csopn C r ek x, (ek, dk),
              map (\<lambda>j. ctr C (cssh (rho_of ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n]))
           (pair_spmf smu (pair_spmf key_and_shares caux))
      = ?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>ws. rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs. ?W \<bind> (\<lambda>zs. ?W \<bind> (\<lambda>ts.
          return_spmf (Om C \<rho> (sqs xs) bs (SI C ws zs ts))))))))"
  proof -
    have "map_spmf (\<lambda>(r, (ek, dk, sh), x). (rho_of ek, cview C r, csopn C r ek x, (ek, dk),
              map (\<lambda>j. ctr C (cssh (rho_of ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n]))
           (pair_spmf smu (pair_spmf key_and_shares caux))
        = ?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>ws. rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs. ?W \<bind> (\<lambda>zs. ?W \<bind> (\<lambda>ts.
            return_spmf (rho_of (enc \<rho> (LT \<rho> (bvec bs))),
              cview C (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)),
              csopn C (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)) (enc \<rho> (LT \<rho> (bvec bs))) (cat ?ps (LT \<rho> (bvec bs)) ts),
              (enc \<rho> (LT \<rho> (bvec bs)), Ls (bvec bs)),
              map (\<lambda>j. ctr C (cssh (rho_of (enc \<rho> (LT \<rho> (bvec bs)))) (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)))
                    (\<lambda>i. map (shamir_eval (Ls (bvec bs)) (cat ?ps (Ls (bvec bs)) zs)) pts ! i) j
                    (map (shamir_eval (Ls (bvec bs)) (cat ?ps (Ls (bvec bs)) zs)) pts ! j)) [0..<n])))))))"
      unfolding pair_spmf_alt_def[of smu] ka unfolding smu'
      by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = ?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>ws. rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs. ?W \<bind> (\<lambda>zs. ?W \<bind> (\<lambda>ts.
          return_spmf (Om C \<rho> (sqs xs) bs (SI C ws zs ts))))))))"
    proof (intro bind_spmf_cong refl)
      fix xs ws \<rho> bs zs ts
      assume xs: "xs \<in> set_spmf ?U" and w: "ws \<in> set_spmf ?V" and z: "zs \<in> set_spmf ?W" and t: "ts \<in> set_spmf ?W"
      show "return_spmf (rho_of (enc \<rho> (LT \<rho> (bvec bs))),
              cview C (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)),
              csopn C (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)) (enc \<rho> (LT \<rho> (bvec bs))) (cat ?ps (LT \<rho> (bvec bs)) ts),
              (enc \<rho> (LT \<rho> (bvec bs)), Ls (bvec bs)),
              map (\<lambda>j. ctr C (cssh (rho_of (enc \<rho> (LT \<rho> (bvec bs)))) (xs, cat ?ps (x0 xs) (map (unb (uof (sqs xs))) ws)))
                    (\<lambda>i. map (shamir_eval (Ls (bvec bs)) (cat ?ps (Ls (bvec bs)) zs)) pts ! i) j
                    (map (shamir_eval (Ls (bvec bs)) (cat ?ps (Ls (bvec bs)) zs)) pts ! j)) [0..<n])
          = return_spmf (Om C \<rho> (sqs xs) bs (SI C ws zs ts))"
        using ideal_shape[OF C units_support[OF xs] set_iid_length[OF w] set_iid_length[OF z] set_iid_length[OF t], of \<rho> bs]
        by simp
    qed
    finally show ?thesis .
  qed

  text \<open>Both are one experiment: squares and bits are independent, and so are the slots.\<close>
  define T where "T = ?Q \<bind> (\<lambda>y. rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs. map_spmf (SR C \<rho>) ?V \<bind> (\<lambda>es. return_spmf (Om C \<rho> y bs es)))))"
  have rT: "rho_gen \<bind> (\<lambda>\<rho>. ?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>ws. return_spmf (Om C \<rho> (sqs xs) (map gf_bit xs) (SR C \<rho> ws))))) = T"
  proof -
    have "rho_gen \<bind> (\<lambda>\<rho>. ?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>ws. return_spmf (Om C \<rho> (sqs xs) (map gf_bit xs) (SR C \<rho> ws)))))
        = rho_gen \<bind> (\<lambda>\<rho>. map_spmf (\<lambda>xs. (sqs xs, map gf_bit xs)) ?U \<bind> (\<lambda>yb.
            map_spmf (SR C \<rho>) ?V \<bind> (\<lambda>es. return_spmf (Om C \<rho> (fst yb) (snd yb) es))))"
      by (simp add: bind_map_spmf o_def)
    also have "\<dots> = rho_gen \<bind> (\<lambda>\<rho>. ?Q \<bind> (\<lambda>y. ?B \<bind> (\<lambda>bs. map_spmf (SR C \<rho>) ?V \<bind> (\<lambda>es. return_spmf (Om C \<rho> y bs es)))))"
      unfolding sq_bits by (simp add: pair_spmf_alt_def bind_spmf_assoc)
    also have "\<dots> = T" unfolding T_def by (rule bind_commute_spmf)
    finally show ?thesis .
  qed
  have iT: "?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>ws. rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs. ?W \<bind> (\<lambda>zs. ?W \<bind> (\<lambda>ts.
          return_spmf (Om C \<rho> (sqs xs) bs (SI C ws zs ts)))))))) = T"
  proof -
    have "?U \<bind> (\<lambda>xs. ?V \<bind> (\<lambda>ws. rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs. ?W \<bind> (\<lambda>zs. ?W \<bind> (\<lambda>ts.
          return_spmf (Om C \<rho> (sqs xs) bs (SI C ws zs ts))))))))
        = map_spmf sqs ?U \<bind> (\<lambda>y. ?V \<bind> (\<lambda>ws. rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs. ?W \<bind> (\<lambda>zs. ?W \<bind> (\<lambda>ts.
          return_spmf (Om C \<rho> y bs (SI C ws zs ts))))))))"
      by (simp add: bind_map_spmf o_def)
    also have "\<dots> = ?Q \<bind> (\<lambda>y. ?V \<bind> (\<lambda>ws. rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs. ?W \<bind> (\<lambda>zs. ?W \<bind> (\<lambda>ts.
          return_spmf (Om C \<rho> y bs (SI C ws zs ts))))))))"
      by (simp only: sq_only)
    also have "\<dots> = ?Q \<bind> (\<lambda>y. rho_gen \<bind> (\<lambda>\<rho>. ?V \<bind> (\<lambda>ws. ?B \<bind> (\<lambda>bs. ?W \<bind> (\<lambda>zs. ?W \<bind> (\<lambda>ts.
          return_spmf (Om C \<rho> y bs (SI C ws zs ts))))))))"
      by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
    also have "\<dots> = ?Q \<bind> (\<lambda>y. rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bs. ?V \<bind> (\<lambda>ws. ?W \<bind> (\<lambda>zs. ?W \<bind> (\<lambda>ts.
          return_spmf (Om C \<rho> y bs (SI C ws zs ts))))))))"
      by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
    also have "\<dots> = T"
      unfolding T_def slots_eq by (simp add: bind_spmf_assoc)
    finally show ?thesis .
  qed
  show ?thesis unfolding real ideal rT iT ..
qed

end

text \<open>The session is an instance of the interface, so the theorems of \<open>Adaptive_Sim\<close> hold for it.\<close>

sublocale core_session \<subseteq> adaptive_keygen bits_keygen encaps decaps kem_key_gen n d "shamir_share (gf_points n) d" slot_list
    rho_gen rho_of smu cview cres ckp cssh copn caux csopn ctr
proof
  show "cview C r = cres C (cview C' r)" if "C \<subseteq> C'" for C C' r
    using that by (auto simp add: cview_def cres_def fun_eq_iff)
  show "ctr C w g = ctr C w g'" if "\<And>j. j \<in> C \<Longrightarrow> g j = g' j" for C g g' w
    using trsh_local[of C g g' pts "padl n d C" w] that by (simp add: ctr_def fun_eq_iff)
  show "map_spmf (\<lambda>(\<pi>, r). (\<pi>, cview C r, copn \<pi> r, ckp \<pi> r, map (cssh \<pi> r) [0..<n])) (pair_spmf rho_gen smu)
      = map_spmf (\<lambda>(r, (ek, dk, sh), x). (rho_of ek, cview C r, csopn C r ek x, (ek, dk),
            map (\<lambda>j. ctr C (cssh (rho_of ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n]))
          (pair_spmf smu (pair_spmf key_and_shares caux))"
    if "C \<subseteq> {..<n}" "card C \<le> d" for C
    using that by (rule core_static)
qed

context core_session
begin

text \<open>
  The core protocol with adaptive corruptions and erasures is the release game run by the
  simulator, and its advantage is at most the number of slots times an IND-CCA advantage.
  The second form is the one of \<open>mpc_release_secure\<close>: the simulator ignores the squares that
  the leak game hands it, because its own run already contains squares.
\<close>

theorem core_real_is_ideal: "real_game b \<sigma> \<A> = release_game b (sim \<sigma> \<A>)"
  by (rule real_is_ideal)

theorem core_adaptive_secure:
  "real_adv \<sigma> \<A> \<le> length slot_list * cca_adv (release_reduction (sim \<sigma> \<A>))"
  by (rule adaptive_keygen_secure)

theorem core_real_is_leak_game: "real_game b \<sigma> \<A> = leak_game b (\<lambda>_. sim \<sigma> \<A>)"
proof -
  have "(1 :: gf3329) \<in> gf_units" by (simp add: gf_units_def)
  then have "gf_squares \<noteq> {}" by (auto simp add: gf_squares_def)
  then have "lossless_spmf (iid (length slot_list) sq_gen)" by (simp add: sq_gen_def lossless_iid)
  then show ?thesis
    by (simp add: leak_game_release real_is_ideal bind_spmf_const lossless_weight_spmfD)
qed

theorem core_adaptive_secure_leak:
  "real_adv \<sigma> \<A> \<le> length slot_list * cca_adv (leak_reduction (\<lambda>_. sim \<sigma> \<A>))"
  using mpc_release_secure[of "\<lambda>_. sim \<sigma> \<A>"]
  by (simp add: real_adv_def leak_adv_def core_real_is_leak_game)

end

section \<open>An instance\<close>

text \<open>
  Four parties, degree 1, three slots, two bits per key: the secret is the first bit, the error
  the second, the public value their sum, the seed trivial. The KEM is the toy one of
  \<open>GF3329\<close> (insecure, so no advantage is forced to 0).
\<close>

global_interpretation toy_core: core_session "return_spmf ()" "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek. toy_decaps (ek ())" "spmf_of_set UNIV" 4 1 "[0, 1, 2 :: nat]"
proof
  show "vlinear (\<lambda>(v :: bool \<Rightarrow> gf3329) (_ :: unit). v False)" "vlinear (\<lambda>(v :: bool \<Rightarrow> gf3329) (_ :: unit). v True)"
    "vlinear (\<lambda>s :: unit \<Rightarrow> gf3329. s)"
    by (simp_all add: vlinear_def)
  show "surj (\<lambda>v :: bool \<Rightarrow> gf3329. (\<lambda>_ :: unit. v False, \<lambda>_ :: unit. v True))"
    by (rule surjI[where f="\<lambda>st. \<lambda>b. if b then snd st () else fst st ()"]) (auto simp add: fun_eq_iff)
qed (auto simp add: UNIV_bool)

end
