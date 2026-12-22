theory TSKE_Compose
  imports Release_E2E.Composed_Keygen
begin

text \<open>
  The key generation of pqtr-tske composed with release after decision, under adaptive
  corruption with erasures, for the protocol as changed in docs/tske-composable-generation.md
  of the pqtr repository (rules R1 to R5 there; crate commits 343f46a and 46b977a).

  The session of one honest dealer and one slot. The dealer holds a vector k and shares every
  coordinate at degree d among n seats. In the protocol k is (s, e, y, mu): the secret, the
  error, the projection mask (one block per pass of the pool remedy) and the release mask.
  \<open>Ls\<close> selects the s-coordinates, the part a seat keeps. \<open>LT \<pi>\<close> is the public linear image of
  k under the public parameters \<open>\<pi>\<close>: t = A s + e, the projections v = R (s, e) + y, and the
  constant <rho, s> + mu of the release fingerprint. Theory \<open>TSKE_Compose_Shape\<close> has an
  instance of exactly this shape.

  Before the opening (phases 1 to 5 of the changed protocol) a corrupted seat gives up its whole
  row: its share of every coordinate of k. Nothing on the board depends on k at that point:
  the dealer's phase-2 post no longer carries t. In the opening (the dealer's phase-6 post) the
  model publishes \<open>LT \<pi>\<close> of every seat's row, that is the polynomials T(Y) = A S(Y) + E(Y),
  V(Y) = R X(Y) + Y(Y) and H(Y) = <rho, S(Y)> + M(Y) in full. The code publishes H in full, and
  of T and V the constants t and v and one fingerprint each under a challenge; so the model
  publishes more. After the opening the model gives a corrupted seat the s-part of its row.
  When \<open>v \<mapsto> (Ls v, LT \<pi> v)\<close> is injective, as it is for the shape above, the whole row is a
  function of that part and of the opening (\<open>row_from_kept_share\<close>), so this covers a seat
  corrupted while it still holds its rows (phases 6 to 8) as well as one corrupted after it
  has erased them.

  The degree test of phase 2, g = F(sharing) + Z(Y) with Z a sharing of a uniform mask, is on
  the board before the opening. It is not a separate object here: the pair (session
  randomness, g) has the law of (session randomness, uniform) (\<open>degree_test_pad\<close>), so g is a
  uniform polynomial independent of the dealing and may be taken as part of \<open>\<pi>\<close>, and a seat's
  share of the mask is a function of its row and of g.

  Not in the model.
  \<^item> The dealer's own state before the opening. The dealer erases its dealing before its
    phase-6 post leaves (rule R3), so there is none afterwards. A seat that is corrupted
    before its own post gives up its contribution; the theorems are about a dealer for which
    this does not happen, and \<open>undealt\<close> turns an adversary into one whose game has no output
    when it does.
  \<^item> The other dealers. Their contributions and dealings are known to the adversary; the slot
    key is this dealer's contribution plus a public offset under a public sign, and \<open>encaps\<close>
    and \<open>decaps\<close>, which are parameters, are the slot KEM under that key. The offset is fixed
    here. In \<open>TSKE_E2E\<close> the other dealers' contributions are drawn from the public matrices
    (before the honest contribution is visible) and the sign and the offset are functions of
    the public key, the honest projection included. An adversary that chooses its dealers'
    contributions after seeing an honest contribution is not modelled; rule R1 excludes it.
  \<^item> \<open>\<pi>\<close> is drawn independently of the dealing and is known from the start. In the protocol
    the projection matrix and the release challenge are hashes of the board.
  \<^item> Hash commitments (the dealers' Merkle roots, the seats' salted share leaves) and
    signatures.
  \<^item> A pool that is abandoned after the phase-6 posts. A session can be aborted and run again
    only before its opening.
\<close>

section \<open>Two linear maps with a surjective pair\<close>

lemma uniform_linear_pair2:
  fixes L1 :: "('b::finite \<Rightarrow> 'f::{field,finite}) \<Rightarrow> ('m::finite \<Rightarrow> 'f)"
    and L2 :: "('b \<Rightarrow> 'f) \<Rightarrow> ('u::finite \<Rightarrow> 'f)"
  assumes l1: "vlinear L1" and l2: "vlinear L2" and surj: "surj (\<lambda>v. (L1 v, L2 v))"
  shows "map_spmf (\<lambda>v. (L1 v, L2 v)) (spmf_of_set UNIV) = spmf_of_set UNIV"
proof (rule uniform_hom_image[where pg="\<lambda>x t. \<lambda>i. x i + t i"
      and ph="\<lambda>y z. (\<lambda>m. fst y m + fst z m, \<lambda>m. snd y m + snd z m)"])
  show "(L1 (\<lambda>i. x i + t i), L2 (\<lambda>i. x i + t i)) = (\<lambda>m. fst (L1 x, L2 x) m + fst (L1 t, L2 t) m,
      \<lambda>m. snd (L1 x, L2 x) m + snd (L1 t, L2 t) m)" for x t
    by (simp add: vlinear_add[OF l1] vlinear_add[OF l2])
  show "inj (\<lambda>x :: 'b \<Rightarrow> 'f. \<lambda>i. x i + t i)" for t by (rule injI) (simp add: fun_eq_iff)
  show "inj (\<lambda>z :: ('m \<Rightarrow> 'f) \<times> ('u \<Rightarrow> 'f). (\<lambda>m. fst y m + fst z m, \<lambda>m. snd y m + snd z m))" for y
    by (rule injI) (auto simp add: fun_eq_iff prod_eq_iff)
  show "surj (\<lambda>v. (L1 v, L2 v))" by (rule surj)
qed

section \<open>A masked value is uniform and independent of what it masks\<close>

lemma mask_pad:
  fixes X :: "'x spmf" and F :: "'x \<Rightarrow> 'g::{finite,ab_group_add}"
  shows "map_spmf (\<lambda>(x, z). (x, F x + z)) (pair_spmf X (spmf_of_set UNIV)) = pair_spmf X (spmf_of_set UNIV)"
proof -
  have t: "map_spmf (\<lambda>z. a + z) (spmf_of_set (UNIV :: 'g set)) = spmf_of_set UNIV" for a :: 'g
    by (rule uniform_translate) (simp add: inj_on_def)
  have "map_spmf (\<lambda>(x, z). (x, F x + z)) (pair_spmf X (spmf_of_set UNIV))
      = X \<bind> (\<lambda>x. map_spmf (Pair x) (map_spmf (\<lambda>z. F x + z) (spmf_of_set UNIV)))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = X \<bind> (\<lambda>x. map_spmf (Pair x) (spmf_of_set UNIV))" by (simp only: t)
  also have "\<dots> = pair_spmf X (spmf_of_set UNIV)"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf)
  finally show ?thesis .
qed

section \<open>The session\<close>

locale tske_session =
  fixes pgen :: "'pub spmf"
    and kgen :: "('b::finite \<Rightarrow> 'f::{field,finite}) spmf"
    and enc :: "'pub \<Rightarrow> ('u::finite \<Rightarrow> 'f) \<Rightarrow> 'ek"
    and pub_of :: "'ek \<Rightarrow> 'pub"
    and that_of :: "'ek \<Rightarrow> ('u \<Rightarrow> 'f)"
    and Ls :: "('b \<Rightarrow> 'f) \<Rightarrow> ('m::finite \<Rightarrow> 'f)"
    and LT :: "'pub \<Rightarrow> ('b \<Rightarrow> 'f) \<Rightarrow> ('u \<Rightarrow> 'f)"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and pts :: "'f list"
    and slot_list :: "'slot list"
  assumes ts_distinct_slots: "distinct slot_list"
    and ts_slots_nonempty: "slot_list \<noteq> []"
    and ts_d_less_n: "d < n"
    and ts_points: "distinct pts" "0 \<notin> set pts" "length pts = n"
    and ts_lossless_pgen: "lossless_spmf pgen"
    and ts_lossless_kgen: "lossless_spmf kgen"
    and ts_lin: "vlinear Ls" "vlinear (LT \<pi>)"
    and ts_surj: "surj (\<lambda>v. (Ls v, LT \<pi> v))"
    and enc_pub: "pub_of (enc \<pi> t) = \<pi>"
    and enc_that: "that_of (enc \<pi> t) = t"
begin

text \<open>The key of the session: the public parameters and the dealer's public contribution, and
  the s-part of its vector. This is the key generation the release game runs.\<close>

definition tske_keygen :: "('ek \<times> ('m \<Rightarrow> 'f)) spmf" where
  "tske_keygen = do { \<pi> \<leftarrow> pgen; k \<leftarrow> kgen; return_spmf (enc \<pi> (LT \<pi> k), Ls k) }"

end

sublocale tske_session \<subseteq> shamir_release tske_keygen encaps decaps kem_key_gen n d pts slot_list
  by unfold_locales
     (simp_all add: ts_distinct_slots ts_slots_nonempty ts_d_less_n ts_points tske_keygen_def
        ts_lossless_pgen ts_lossless_kgen)

context tske_session
begin

text \<open>The randomness of a session: the dealer's vector and the other coefficients of its
  sharing.\<close>

definition tmu :: "(('b \<Rightarrow> 'f) \<times> ('b \<Rightarrow> 'f) list) spmf" where
  "tmu = pair_spmf kgen (iid d (spmf_of_set UNIV))"

text \<open>The row of seat j.\<close>

definition xsh :: "('b \<Rightarrow> 'f) \<times> ('b \<Rightarrow> 'f) list \<Rightarrow> nat \<Rightarrow> ('b \<Rightarrow> 'f)" where
  "xsh r j = shamir_eval (fst r) (snd r) (pts ! j)"

text \<open>Before the opening: the rows of the corrupted seats.\<close>

definition tview :: "nat set \<Rightarrow> ('b \<Rightarrow> 'f) \<times> ('b \<Rightarrow> 'f) list \<Rightarrow> (nat \<Rightarrow> ('b \<Rightarrow> 'f) option)" where
  "tview C r = (\<lambda>j. if j \<in> C then Some (xsh r j) else None)"

definition tres :: "nat set \<Rightarrow> (nat \<Rightarrow> ('b \<Rightarrow> 'f) option) \<Rightarrow> (nat \<Rightarrow> ('b \<Rightarrow> 'f) option)" where
  "tres C v = (\<lambda>j. if j \<in> C then v j else None)"

text \<open>What a seat keeps, what the opening publishes, and the key.\<close>

definition tssh :: "'pub \<Rightarrow> ('b \<Rightarrow> 'f) \<times> ('b \<Rightarrow> 'f) list \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "tssh \<pi> r j = Ls (xsh r j)"

definition ttsh :: "'pub \<Rightarrow> ('b \<Rightarrow> 'f) \<times> ('b \<Rightarrow> 'f) list \<Rightarrow> nat \<Rightarrow> ('u \<Rightarrow> 'f)" where
  "ttsh \<pi> r j = LT \<pi> (xsh r j)"

definition topn :: "'pub \<Rightarrow> ('b \<Rightarrow> 'f) \<times> ('b \<Rightarrow> 'f) list \<Rightarrow> ('u \<Rightarrow> 'f) list" where
  "topn \<pi> r = map (ttsh \<pi> r) [0..<n]"

definition tkp :: "'pub \<Rightarrow> ('b \<Rightarrow> 'f) \<times> ('b \<Rightarrow> 'f) list \<Rightarrow> 'ek \<times> ('m \<Rightarrow> 'f)" where
  "tkp \<pi> r = (enc \<pi> (LT \<pi> (fst r)), Ls (fst r))"

text \<open>The simulator's side: fresh coefficients for a sharing of the public contribution, and the
  translation of \<open>Share_Through\<close> along the list \<open>padl n d C\<close>.\<close>

definition taux :: "('u \<Rightarrow> 'f) list spmf" where
  "taux = iid d (spmf_of_set UNIV)"

definition ttr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "ttr C w g j v = trsh pts (padl n d C) C w g j v"

definition tsopn :: "nat set \<Rightarrow> ('b \<Rightarrow> 'f) \<times> ('b \<Rightarrow> 'f) list \<Rightarrow> 'ek \<Rightarrow> ('u \<Rightarrow> 'f) list \<Rightarrow> ('u \<Rightarrow> 'f) list" where
  "tsopn C r ek \<tau> = map (\<lambda>j. trsh pts (padl n d C) C (ttsh (pub_of ek) r)
      (\<lambda>i. shamir_eval (that_of ek) \<tau> (pts ! i)) j (shamir_eval (that_of ek) \<tau> (pts ! j))) [0..<n]"

text \<open>The session randomness together with a polynomial that masks a function of it by a
  uniform mask: the masked polynomial is uniform and independent of the session.\<close>

lemma degree_test_pad:
  fixes F :: "('b \<Rightarrow> 'f) \<times> ('b \<Rightarrow> 'f) list \<Rightarrow> 'g::{finite,ab_group_add}"
  shows "map_spmf (\<lambda>(r, z). (r, F r + z)) (pair_spmf tmu (spmf_of_set UNIV)) = pair_spmf tmu (spmf_of_set UNIV)"
  by (rule mask_pad)

text \<open>The whole row of a seat is a function of the part it keeps and of the opening.\<close>

lemma row_from_kept_share:
  assumes inj: "inj (\<lambda>v. (Ls v, LT \<pi> v))" and j: "j < n"
  shows "xsh r j = inv_into UNIV (\<lambda>v. (Ls v, LT \<pi> v)) (tssh \<pi> r j, topn \<pi> r ! j)"
  using j inv_into_f_f[OF inj UNIV_I, of "xsh r j"] by (simp add: tssh_def topn_def ttsh_def)

subsection \<open>The run in the coordinates of d seats\<close>

lemma run_shape:
  fixes C :: "nat set" and k :: "'b \<Rightarrow> 'f" and ws :: "('b \<Rightarrow> 'f) list"
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and lw: "length ws = d"
  defines "qs \<equiv> map ((!) pts) (padl n d C)"
  defines "r \<equiv> (k, cat qs k ws)"
  shows "\<And>i. i < d \<Longrightarrow> xsh r (padl n d C ! i) = ws ! i"
    and "\<And>(L :: ('b \<Rightarrow> 'f) \<Rightarrow> ('x::finite \<Rightarrow> 'f)) j. vlinear L
          \<Longrightarrow> L (xsh r j) = shamir_eval (L k) (cat qs (L k) (map L ws)) (pts ! j)"
proof -
  have ev: "evpts qs" unfolding qs_def by (rule padl_points[OF ts_points C ts_d_less_n])
  interpret evpts qs by (rule ev)
  note e = padl[OF C ts_d_less_n]
  have lps: "length qs = d" by (simp add: qs_def e(3))
  define Xc where "Xc = cat qs k ws"
  have r: "r = (k, Xc)" by (simp add: r_def Xc_def)
  have lX: "length Xc = d" unfolding Xc_def using length_cat[of ws k] by (simp add: lw lps)
  have eX: "evs qs k Xc = ws" unfolding Xc_def by (rule evs_cat) (simp add: lw lps)
  have xat: "xsh r (padl n d C ! i) = ws ! i" if "i < d" for i
  proof -
    have "evs qs k Xc ! i = xsh r (padl n d C ! i)" using that e(3) by (simp add: evs_def qs_def xsh_def r)
    then show ?thesis by (simp add: eX)
  qed
  have gen: "L (xsh r j) = shamir_eval (L k) (cat qs (L k) (map L ws)) (pts ! j)"
    if L: "vlinear L" for L :: "('b \<Rightarrow> 'f) \<Rightarrow> ('x \<Rightarrow> 'f)" and j
  proof -
    have Lx: "L (xsh r j') = shamir_eval (L k) (map L Xc) (pts ! j')" for j'
      unfolding xsh_def r fst_conv snd_conv by (rule shamir_eval_linear[OF L])
    have "evs qs (L k) (map L Xc) = map L ws"
    proof (rule nth_equalityI)
      show "length (evs qs (L k) (map L Xc)) = length (map L ws)" by (simp add: evs_def lps lw)
      fix i assume "i < length (evs qs (L k) (map L Xc))"
      then have i: "i < d" by (simp add: evs_def lps)
      have "evs qs (L k) (map L Xc) ! i = shamir_eval (L k) (map L Xc) (pts ! (padl n d C ! i))"
        using i e(3) by (simp add: evs_def qs_def)
      also have "\<dots> = L (xsh r (padl n d C ! i))" by (rule Lx[symmetric])
      also have "\<dots> = map L ws ! i" using i by (simp add: xat lw)
      finally show "evs qs (L k) (map L Xc) ! i = map L ws ! i" .
    qed
    then have "cat qs (L k) (map L ws) = map L Xc"
      using cat_evs[of "map L Xc" "L k"] by (simp add: lX lps)
    then show ?thesis by (simp add: Lx)
  qed
  show "\<And>i. i < d \<Longrightarrow> xsh r (padl n d C ! i) = ws ! i" by (rule xat)
  show "\<And>(L :: ('b \<Rightarrow> 'f) \<Rightarrow> ('x \<Rightarrow> 'f)) j. vlinear L
          \<Longrightarrow> L (xsh r j) = shamir_eval (L k) (cat qs (L k) (map L ws)) (pts ! j)" by (rule gen)
qed

text \<open>The translation of a sharing given by its values on the d seats of \<open>padl n d C\<close>.\<close>

lemma trsh_padl:
  fixes C :: "nat set" and w :: "nat \<Rightarrow> 'x::finite \<Rightarrow> 'f" and s0 :: "'x \<Rightarrow> 'f" and vs :: "('x \<Rightarrow> 'f) list"
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and lv: "length vs = d"
  defines "qs \<equiv> map ((!) pts) (padl n d C)"
  shows "trsh pts (padl n d C) C w (\<lambda>i. shamir_eval s0 (cat qs s0 vs) (pts ! i)) j (shamir_eval s0 (cat qs s0 vs) (pts ! j))
       = shamir_eval s0 (cat qs s0 (map (\<lambda>i. if padl n d C ! i \<in> C then w (padl n d C ! i) else vs ! i) [0..<d])) (pts ! j)"
proof -
  have ev: "evpts qs" unfolding qs_def by (rule padl_points[OF ts_points C ts_d_less_n])
  interpret evpts qs by (rule ev)
  note e = padl[OF C ts_d_less_n]
  have lps: "length qs = d" by (simp add: qs_def e(3))
  have lc: "length (cat qs s0 vs) = length (padl n d C)" using length_cat[of vs s0] by (simp add: lv lps e(3))
  have ec: "evs qs s0 (cat qs s0 vs) = vs" by (rule evs_cat) (simp add: lv lps)
  have at: "shamir_eval s0 (cat qs s0 vs) (pts ! (padl n d C ! i)) = vs ! i" if "i < d" for i
  proof -
    have "evs qs s0 (cat qs s0 vs) ! i = shamir_eval s0 (cat qs s0 vs) (pts ! (padl n d C ! i))"
      using that e(3) by (simp add: evs_def qs_def)
    then show ?thesis by (simp add: ec)
  qed
  have m: "map (\<lambda>j. if j \<in> C then w j else shamir_eval s0 (cat qs s0 vs) (pts ! j)) (padl n d C)
      = map (\<lambda>i. if padl n d C ! i \<in> C then w (padl n d C ! i) else vs ! i) [0..<d]"
    by (rule nth_equalityI) (simp_all add: e(3) at)
  show ?thesis
    using trsh_through[OF ev[unfolded qs_def] lc, where s=s0 and C=C and w=w and k=j] by (simp add: qs_def[symmetric] m)
qed

subsection \<open>Both experiments as one function of independent samples\<close>

text \<open>
  A slot holds what one seat of \<open>padl n d C\<close> contributes: for a seat of C its row (the adversary
  has seen it), for another seat only its share of the s-part and its value of the public
  image. \<open>tOm\<close> builds the view of C, the opening, the key and all kept shares from the public
  parameters, the dealer's vector and d slots.
\<close>

definition tSR :: "nat set \<Rightarrow> 'pub \<Rightarrow> ('b \<Rightarrow> 'f) list \<Rightarrow> (('b \<Rightarrow> 'f) + ('m \<Rightarrow> 'f) \<times> ('u \<Rightarrow> 'f)) list" where
  "tSR C \<pi> ws = map (\<lambda>i. if padl n d C ! i \<in> C then Inl (ws ! i) else Inr (Ls (ws ! i), LT \<pi> (ws ! i))) [0..<d]"

definition tSI :: "nat set \<Rightarrow> ('b \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('u \<Rightarrow> 'f) list
    \<Rightarrow> (('b \<Rightarrow> 'f) + ('m \<Rightarrow> 'f) \<times> ('u \<Rightarrow> 'f)) list" where
  "tSI C ws zs ts = map (\<lambda>i. if padl n d C ! i \<in> C then Inl (ws ! i) else Inr (zs ! i, ts ! i)) [0..<d]"

definition svl :: "('b \<Rightarrow> 'f) + ('m \<Rightarrow> 'f) \<times> ('u \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "svl e = (case e of Inl w \<Rightarrow> Ls w | Inr st \<Rightarrow> fst st)"

definition tvl :: "'pub \<Rightarrow> ('b \<Rightarrow> 'f) + ('m \<Rightarrow> 'f) \<times> ('u \<Rightarrow> 'f) \<Rightarrow> ('u \<Rightarrow> 'f)" where
  "tvl \<pi> e = (case e of Inl w \<Rightarrow> LT \<pi> w | Inr st \<Rightarrow> snd st)"

definition tOm :: "nat set \<Rightarrow> 'pub \<Rightarrow> ('b \<Rightarrow> 'f) \<Rightarrow> (('b \<Rightarrow> 'f) + ('m \<Rightarrow> 'f) \<times> ('u \<Rightarrow> 'f)) list
    \<Rightarrow> 'pub \<times> (nat \<Rightarrow> ('b \<Rightarrow> 'f) option) \<times> ('u \<Rightarrow> 'f) list \<times> ('ek \<times> ('m \<Rightarrow> 'f)) \<times> ('m \<Rightarrow> 'f) list" where
  "tOm C \<pi> k es =
     (\<pi>, (\<lambda>j. if j \<in> C then Some (projl (es ! posn (padl n d C) j)) else None),
      map (\<lambda>j. shamir_eval (LT \<pi> k) (cat (map ((!) pts) (padl n d C)) (LT \<pi> k) (map (tvl \<pi>) es)) (pts ! j)) [0..<n],
      (enc \<pi> (LT \<pi> k), Ls k),
      map (\<lambda>j. shamir_eval (Ls k) (cat (map ((!) pts) (padl n d C)) (Ls k) (map svl es)) (pts ! j)) [0..<n])"

lemma slot_view:
  fixes es :: "(('b \<Rightarrow> 'f) + ('m \<Rightarrow> 'f) \<times> ('u \<Rightarrow> 'f)) list"
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
    and es: "\<And>i. i < d \<Longrightarrow> padl n d C ! i \<in> C \<Longrightarrow> es ! i = Inl (ws ! i)"
    and xat: "\<And>i. i < d \<Longrightarrow> xv (padl n d C ! i) = ws ! i"
  shows "(\<lambda>j. if j \<in> C then Some (xv j) else None)
       = (\<lambda>j. if j \<in> C then Some (projl (es ! posn (padl n d C) j)) else None)"
proof (rule ext)
  fix j
  note e = padl[OF C ts_d_less_n]
  show "(if j \<in> C then Some (xv j) else None) = (if j \<in> C then Some (projl (es ! posn (padl n d C) j)) else None)"
  proof (cases "j \<in> C")
    case True
    then have "j \<in> set (padl n d C)" using e(4) by auto
    then obtain i where i: "i < d" "padl n d C ! i = j" using e(3) by (auto simp add: in_set_conv_nth)
    have p: "posn (padl n d C) j = i" using posn_nth[OF e(1), of i] i e(3) by simp
    have "padl n d C ! i \<in> C" using True i(2) by simp
    then show ?thesis using True i es[OF i(1)] xat[OF i(1)] by (simp add: p)
  next
    case False then show ?thesis by simp
  qed
qed

lemma real_shape:
  fixes C :: "nat set" and k :: "'b \<Rightarrow> 'f" and ws :: "('b \<Rightarrow> 'f) list"
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and lw: "length ws = d"
  defines "r \<equiv> (k, cat (map ((!) pts) (padl n d C)) k ws)"
  shows "(\<pi>, tview C r, topn \<pi> r, tkp \<pi> r, map (tssh \<pi> r) [0..<n]) = tOm C \<pi> k (tSR C \<pi> ws)"
proof -
  note rs = run_shape[OF C lw, where k=k, folded r_def]
  have sv: "map svl (tSR C \<pi> ws) = map Ls ws" by (rule nth_equalityI) (simp_all add: tSR_def svl_def lw)
  have tv: "map (tvl \<pi>) (tSR C \<pi> ws) = map (LT \<pi>) ws" by (rule nth_equalityI) (simp_all add: tSR_def tvl_def lw)
  have vw: "(\<lambda>j. if j \<in> C then Some (xsh r j) else None)
      = (\<lambda>j. if j \<in> C then Some (projl (tSR C \<pi> ws ! posn (padl n d C) j)) else None)"
    by (rule slot_view[OF C]) (simp_all add: tSR_def rs(1))
  have fr: "fst r = k" by (simp add: r_def)
  have S: "tssh \<pi> r j = shamir_eval (Ls k) (cat (map ((!) pts) (padl n d C)) (Ls k) (map Ls ws)) (pts ! j)" for j
    by (simp add: tssh_def rs(2)[OF ts_lin(1)])
  have T: "ttsh \<pi> r j = shamir_eval (LT \<pi> k) (cat (map ((!) pts) (padl n d C)) (LT \<pi> k) (map (LT \<pi>) ws)) (pts ! j)" for j
    by (simp add: ttsh_def rs(2)[OF ts_lin(2)])
  show ?thesis
    by (simp add: tOm_def tview_def topn_def tkp_def fr vw sv tv S T)
qed

lemma ideal_shape:
  fixes C :: "nat set" and k k' :: "'b \<Rightarrow> 'f" and ws :: "('b \<Rightarrow> 'f) list"
    and zs :: "('m \<Rightarrow> 'f) list" and ts :: "('u \<Rightarrow> 'f) list" and \<pi> :: 'pub
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
    and lw: "length ws = d" and lz: "length zs = d" and lt: "length ts = d"
  defines "qs \<equiv> map ((!) pts) (padl n d C)"
  defines "r \<equiv> (k', cat qs k' ws)"
    and "dk \<equiv> Ls k" and "t0 \<equiv> LT \<pi> k"
  defines "ek \<equiv> enc \<pi> t0" and "sh \<equiv> map (shamir_eval dk (cat qs dk zs)) pts"
  shows "(pub_of ek, tview C r, tsopn C r ek (cat qs t0 ts), (ek, dk),
          map (\<lambda>j. ttr C (tssh (pub_of ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n])
       = tOm C \<pi> k (tSI C ws zs ts)"
proof -
  note e = padl[OF C ts_d_less_n]
  note rs = run_shape[OF C lw, where k=k', folded qs_def, folded r_def]
  note thr = trsh_padl[OF C, folded qs_def]
  have lpts: "length pts = n" by (rule ts_points(3))
  have sv: "map (\<lambda>i. if padl n d C ! i \<in> C then tssh \<pi>' r (padl n d C ! i) else zs ! i) [0..<d] = map svl (tSI C ws zs ts)" for \<pi>'
    unfolding tSI_def map_map o_def by (rule map_cong[OF refl]) (simp add: svl_def tssh_def rs(1))
  have tv: "map (\<lambda>i. if padl n d C ! i \<in> C then ttsh \<pi> r (padl n d C ! i) else ts ! i) [0..<d] = map (tvl \<pi>) (tSI C ws zs ts)"
    unfolding tSI_def map_map o_def by (rule map_cong[OF refl]) (simp add: tvl_def ttsh_def rs(1))
  have S: "ttr C (tssh \<pi>' r) (\<lambda>i. sh ! i) j (sh ! j) = shamir_eval dk (cat qs dk (map svl (tSI C ws zs ts))) (pts ! j)"
    if j: "j < n" for j \<pi>'
  proof -
    have g: "trsh pts (padl n d C) C w (\<lambda>i. sh ! i) = trsh pts (padl n d C) C w (\<lambda>i. shamir_eval dk (cat qs dk zs) (pts ! i))"
      for w :: "nat \<Rightarrow> 'm \<Rightarrow> 'f"
      by (rule trsh_local) (use C(1) in \<open>auto simp add: sh_def lpts\<close>)
    have shn: "sh ! j = shamir_eval dk (cat qs dk zs) (pts ! j)" using j by (simp add: sh_def lpts)
    show ?thesis by (simp add: ttr_def g shn thr[OF lz] sv)
  qed
  have T: "trsh pts (padl n d C) C (ttsh \<pi> r) (\<lambda>i. shamir_eval t0 (cat qs t0 ts) (pts ! i)) j (shamir_eval t0 (cat qs t0 ts) (pts ! j))
        = shamir_eval t0 (cat qs t0 (map (tvl \<pi>) (tSI C ws zs ts))) (pts ! j)" for j
    by (simp add: thr[OF lt] tv)
  have vw: "(\<lambda>j. if j \<in> C then Some (xsh r j) else None)
      = (\<lambda>j. if j \<in> C then Some (projl (tSI C ws zs ts ! posn (padl n d C) j)) else None)"
    by (rule slot_view[OF C]) (simp_all add: tSI_def rs(1))
  have ro: "pub_of ek = \<pi>" "that_of ek = t0" by (simp_all add: ek_def enc_pub enc_that)
  show ?thesis
    by (simp add: tOm_def tview_def tsopn_def vw ro T S qs_def[symmetric] dk_def[symmetric] t0_def[symmetric] ek_def[symmetric]
        cong: map_cong)
qed

subsection \<open>The slots of the two experiments have one distribution\<close>

lemma slots_eq:
  "map_spmf (tSR C \<pi>) (iid d (spmf_of_set UNIV))
   = iid d (spmf_of_set UNIV) \<bind> (\<lambda>ws. iid d (spmf_of_set UNIV) \<bind> (\<lambda>zs. iid d (spmf_of_set UNIV) \<bind> (\<lambda>ts.
       return_spmf (tSI C ws zs ts))))"
proof -
  let ?V = "spmf_of_set (UNIV :: ('b \<Rightarrow> 'f) set)"
  let ?W1 = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  let ?W2 = "spmf_of_set (UNIV :: ('u \<Rightarrow> 'f) set)"
  let ?q = "pair_spmf ?V (pair_spmf ?W1 ?W2)"
  define f :: "nat \<Rightarrow> ('b \<Rightarrow> 'f) \<Rightarrow> ('b \<Rightarrow> 'f) + ('m \<Rightarrow> 'f) \<times> ('u \<Rightarrow> 'f)"
    where "f i w = (if padl n d C ! i \<in> C then Inl w else Inr (Ls w, LT \<pi> w))" for i w
  define g :: "nat \<Rightarrow> ('b \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) \<times> ('u \<Rightarrow> 'f) \<Rightarrow> ('b \<Rightarrow> 'f) + ('m \<Rightarrow> 'f) \<times> ('u \<Rightarrow> 'f)"
    where "g i t = (if padl n d C ! i \<in> C then Inl (fst t) else Inr (snd t))" for i t
  have ST: "map_spmf (\<lambda>w. (Ls w, LT \<pi> w)) ?V = spmf_of_set UNIV"
    by (rule uniform_linear_pair2[OF ts_lin(1) ts_lin(2) ts_surj])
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
    have fi: "f i = (\<lambda>w. Inr (Ls w, LT \<pi> w))" by (rule ext) (simp add: f_def False)
    have gi: "g i = (\<lambda>t. Inr (snd t))" by (rule ext) (simp add: g_def False)
    have "map_spmf snd ?q = scale_spmf (weight_spmf ?V) (pair_spmf ?W1 ?W2)" by (rule map_snd_pair_spmf)
    also have "\<dots> = pair_spmf ?W1 ?W2" by (simp add: lossless_weight_spmfD)
    also have "\<dots> = spmf_of_set UNIV" by (simp add: pair_spmf_of_set)
    finally have sq: "map_spmf snd ?q = spmf_of_set UNIV" .
    have "map_spmf (f i) ?V = map_spmf Inr (map_spmf (\<lambda>w. (Ls w, LT \<pi> w)) ?V)"
      unfolding fi by (simp only: spmf.map_comp o_def)
    also have "\<dots> = map_spmf Inr (map_spmf snd ?q)" by (simp only: ST sq)
    also have "\<dots> = map_spmf (g i) ?q" unfolding gi by (simp only: spmf.map_comp o_def)
    finally show ?thesis .
  qed
  have "map_spmf (tSR C \<pi>) (iid d ?V) = map_spmf (\<lambda>xs. map (\<lambda>i. f i (xs ! i)) [0..<d]) (iid d ?V)"
    by (rule map_spmf_cong[OF refl]) (simp add: tSR_def f_def)
  also have "\<dots> = map_spmf (\<lambda>ys. map (\<lambda>i. g i (ys ! i)) [0..<d]) (iid d ?q)"
    by (rule iid_map_pos) (rule fg)
  also have "\<dots> = iid d ?V \<bind> (\<lambda>ws. iid d ?W1 \<bind> (\<lambda>zs. iid d ?W2 \<bind> (\<lambda>ts.
       return_spmf (map (\<lambda>i. g i (zip ws (zip zs ts) ! i)) [0..<d]))))"
  proof -
    have z: "iid d ?q = map_spmf (\<lambda>(ws, zt). zip ws zt) (pair_spmf (iid d ?V)
        (map_spmf (\<lambda>(zs, ts). zip zs ts) (pair_spmf (iid d ?W1) (iid d ?W2))))"
      by (simp only: iid_unzip)
    show ?thesis unfolding z
      by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  qed
  also have "\<dots> = iid d ?V \<bind> (\<lambda>ws. iid d ?W1 \<bind> (\<lambda>zs. iid d ?W2 \<bind> (\<lambda>ts. return_spmf (tSI C ws zs ts))))"
  proof (intro bind_spmf_cong refl)
    fix ws zs ts
    assume "ws \<in> set_spmf (iid d ?V)" "zs \<in> set_spmf (iid d ?W1)" "ts \<in> set_spmf (iid d ?W2)"
    then have l: "length ws = d" "length zs = d" "length ts = d" by (auto dest: set_iid_length)
    have "map (\<lambda>i. g i (zip ws (zip zs ts) ! i)) [0..<d] = tSI C ws zs ts"
      unfolding tSI_def by (rule map_cong[OF refl]) (simp add: g_def l)
    then show "return_spmf (map (\<lambda>i. g i (zip ws (zip zs ts) ! i)) [0..<d]) = return_spmf (tSI C ws zs ts)" by simp
  qed
  finally show ?thesis .
qed

subsection \<open>The fact the simulation needs, for a fixed corrupted set\<close>

lemma tske_static:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
  shows "map_spmf (\<lambda>(\<pi>, r). (\<pi>, tview C r, topn \<pi> r, tkp \<pi> r, map (tssh \<pi> r) [0..<n])) (pair_spmf pgen tmu)
       = map_spmf (\<lambda>(r, (ek, dk, sh), x). (pub_of ek, tview C r, tsopn C r ek x, (ek, dk),
              map (\<lambda>j. ttr C (tssh (pub_of ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n]))
           (pair_spmf tmu (pair_spmf key_and_shares taux))"
proof -
  let ?ps = "map ((!) pts) (padl n d C)"
  let ?V = "iid d (spmf_of_set (UNIV :: ('b \<Rightarrow> 'f) set))"
  let ?W1 = "iid d (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set))"
  let ?W2 = "iid d (spmf_of_set (UNIV :: ('u \<Rightarrow> 'f) set))"
  have ev: "evpts ?ps" by (rule padl_points[OF ts_points C ts_d_less_n])
  have lp: "length (padl n d C) = d" by (rule padl(3)[OF C ts_d_less_n])
  have catV: "map_spmf (cat ?ps s) ?V = ?V" for s :: "'b \<Rightarrow> 'f"
    using evpts.cat_uniform[OF ev, of s] by (simp add: lp)
  have catW1: "map_spmf (cat ?ps s) ?W1 = ?W1" for s :: "'m \<Rightarrow> 'f"
    using evpts.cat_uniform[OF ev, of s] by (simp add: lp)
  have catW2: "map_spmf (cat ?ps s) ?W2 = ?W2" for s :: "'u \<Rightarrow> 'f"
    using evpts.cat_uniform[OF ev, of s] by (simp add: lp)

  text \<open>The session randomness, with the coefficients given by the rows of d seats.\<close>
  have tmu': "tmu = kgen \<bind> (\<lambda>k. ?V \<bind> (\<lambda>ws. return_spmf (k, cat ?ps k ws)))"
  proof -
    have "tmu = kgen \<bind> (\<lambda>k. ?V \<bind> (\<lambda>Xc :: ('b \<Rightarrow> 'f) list. return_spmf (k, Xc)))"
      by (simp add: tmu_def pair_spmf_alt_def)
    also have "\<dots> = kgen \<bind> (\<lambda>k. map_spmf (cat ?ps k) ?V \<bind> (\<lambda>Xc :: ('b \<Rightarrow> 'f) list. return_spmf (k, Xc)))"
      by (simp only: catV)
    also have "\<dots> = kgen \<bind> (\<lambda>k. ?V \<bind> (\<lambda>ws. return_spmf (k, cat ?ps k ws)))"
      by (simp add: bind_map_spmf o_def)
    finally show ?thesis .
  qed

  text \<open>The functionality's sample and the simulator's coefficients, by their values on d seats.\<close>
  have ka: "pair_spmf key_and_shares taux = pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?W1 \<bind> (\<lambda>zs. ?W2 \<bind> (\<lambda>ts.
      return_spmf ((enc \<pi> (LT \<pi> k), Ls k, map (shamir_eval (Ls k) (cat ?ps (Ls k) zs)) pts),
                   cat ?ps (LT \<pi> k) ts)))))"
  proof -
    have "pair_spmf key_and_shares taux = pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?W1 \<bind> (\<lambda>\<sigma>. ?W2 \<bind> (\<lambda>\<tau> :: ('u \<Rightarrow> 'f) list.
        return_spmf ((enc \<pi> (LT \<pi> k), Ls k, map (shamir_eval (Ls k) \<sigma>) pts), \<tau>)))))"
      unfolding pair_spmf_alt_def key_and_shares_def
      by (simp add: tske_keygen_def taux_def shamir_share_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k.
        map_spmf (cat ?ps (Ls k)) ?W1 \<bind> (\<lambda>\<sigma>. map_spmf (cat ?ps (LT \<pi> k)) ?W2 \<bind> (\<lambda>\<tau> :: ('u \<Rightarrow> 'f) list.
        return_spmf ((enc \<pi> (LT \<pi> k), Ls k, map (shamir_eval (Ls k) \<sigma>) pts), \<tau>)))))"
      by (simp only: catW1 catW2)
    also have "\<dots> = pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?W1 \<bind> (\<lambda>zs. ?W2 \<bind> (\<lambda>ts.
      return_spmf ((enc \<pi> (LT \<pi> k), Ls k, map (shamir_eval (Ls k) (cat ?ps (Ls k) zs)) pts),
                   cat ?ps (LT \<pi> k) ts)))))"
      by (simp add: bind_map_spmf o_def)
    finally show ?thesis .
  qed

  text \<open>The protocol.\<close>
  have real: "map_spmf (\<lambda>(\<pi>, r). (\<pi>, tview C r, topn \<pi> r, tkp \<pi> r, map (tssh \<pi> r) [0..<n])) (pair_spmf pgen tmu)
      = pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?V \<bind> (\<lambda>ws. return_spmf (tOm C \<pi> k (tSR C \<pi> ws)))))"
  proof -
    have "map_spmf (\<lambda>(\<pi>, r). (\<pi>, tview C r, topn \<pi> r, tkp \<pi> r, map (tssh \<pi> r) [0..<n])) (pair_spmf pgen tmu)
        = pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?V \<bind> (\<lambda>ws.
            return_spmf (\<pi>, tview C (k, cat ?ps k ws), topn \<pi> (k, cat ?ps k ws), tkp \<pi> (k, cat ?ps k ws),
              map (tssh \<pi> (k, cat ?ps k ws)) [0..<n]))))"
      unfolding tmu' by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?V \<bind> (\<lambda>ws. return_spmf (tOm C \<pi> k (tSR C \<pi> ws)))))"
    proof (intro bind_spmf_cong refl)
      fix \<pi> k ws assume w: "ws \<in> set_spmf ?V"
      show "return_spmf (\<pi>, tview C (k, cat ?ps k ws), topn \<pi> (k, cat ?ps k ws), tkp \<pi> (k, cat ?ps k ws),
              map (tssh \<pi> (k, cat ?ps k ws)) [0..<n])
          = return_spmf (tOm C \<pi> k (tSR C \<pi> ws))"
        using real_shape[OF C set_iid_length[OF w], where \<pi>=\<pi> and k=k] by simp
    qed
    finally show ?thesis .
  qed

  text \<open>The simulation.\<close>
  have ideal: "map_spmf (\<lambda>(r, (ek, dk, sh), x). (pub_of ek, tview C r, tsopn C r ek x, (ek, dk),
              map (\<lambda>j. ttr C (tssh (pub_of ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n]))
           (pair_spmf tmu (pair_spmf key_and_shares taux))
      = kgen \<bind> (\<lambda>k' :: 'b \<Rightarrow> 'f. ?V \<bind> (\<lambda>ws. pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?W1 \<bind> (\<lambda>zs. ?W2 \<bind> (\<lambda>ts.
          return_spmf (tOm C \<pi> k (tSI C ws zs ts))))))))"
  proof -
    have "map_spmf (\<lambda>(r, (ek, dk, sh), x). (pub_of ek, tview C r, tsopn C r ek x, (ek, dk),
              map (\<lambda>j. ttr C (tssh (pub_of ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n]))
           (pair_spmf tmu (pair_spmf key_and_shares taux))
        = kgen \<bind> (\<lambda>k' :: 'b \<Rightarrow> 'f. ?V \<bind> (\<lambda>ws. pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?W1 \<bind> (\<lambda>zs. ?W2 \<bind> (\<lambda>ts.
            return_spmf (pub_of (enc \<pi> (LT \<pi> k)),
              tview C (k', cat ?ps k' ws),
              tsopn C (k', cat ?ps k' ws) (enc \<pi> (LT \<pi> k)) (cat ?ps (LT \<pi> k) ts),
              (enc \<pi> (LT \<pi> k), Ls k),
              map (\<lambda>j. ttr C (tssh (pub_of (enc \<pi> (LT \<pi> k))) (k', cat ?ps k' ws))
                    (\<lambda>i. map (shamir_eval (Ls k) (cat ?ps (Ls k) zs)) pts ! i) j
                    (map (shamir_eval (Ls k) (cat ?ps (Ls k) zs)) pts ! j)) [0..<n])))))))"
      unfolding pair_spmf_alt_def[of tmu] ka unfolding tmu'
      by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = kgen \<bind> (\<lambda>k' :: 'b \<Rightarrow> 'f. ?V \<bind> (\<lambda>ws. pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?W1 \<bind> (\<lambda>zs. ?W2 \<bind> (\<lambda>ts.
          return_spmf (tOm C \<pi> k (tSI C ws zs ts))))))))"
    proof (intro bind_spmf_cong refl)
      fix k' ws \<pi> k zs ts
      assume w: "ws \<in> set_spmf ?V" and z: "zs \<in> set_spmf ?W1" and t: "ts \<in> set_spmf ?W2"
      show "return_spmf (pub_of (enc \<pi> (LT \<pi> k)),
              tview C (k', cat ?ps k' ws),
              tsopn C (k', cat ?ps k' ws) (enc \<pi> (LT \<pi> k)) (cat ?ps (LT \<pi> k) ts),
              (enc \<pi> (LT \<pi> k), Ls k),
              map (\<lambda>j. ttr C (tssh (pub_of (enc \<pi> (LT \<pi> k))) (k', cat ?ps k' ws))
                    (\<lambda>i. map (shamir_eval (Ls k) (cat ?ps (Ls k) zs)) pts ! i) j
                    (map (shamir_eval (Ls k) (cat ?ps (Ls k) zs)) pts ! j)) [0..<n])
          = return_spmf (tOm C \<pi> k (tSI C ws zs ts))"
        using ideal_shape[OF C set_iid_length[OF w] set_iid_length[OF z] set_iid_length[OF t],
            where \<pi>=\<pi> and k=k and k'=k']
        by simp
    qed
    finally show ?thesis .
  qed

  text \<open>Both are one experiment: the dealer's vector of the simulator's own run does not
    matter, and the slots have one distribution.\<close>
  define T where "T = pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. map_spmf (tSR C \<pi>) ?V \<bind> (\<lambda>es. return_spmf (tOm C \<pi> k es))))"
  have rT: "pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?V \<bind> (\<lambda>ws. return_spmf (tOm C \<pi> k (tSR C \<pi> ws))))) = T"
    unfolding T_def by (simp add: bind_map_spmf o_def)
  have iT: "kgen \<bind> (\<lambda>k' :: 'b \<Rightarrow> 'f. ?V \<bind> (\<lambda>ws. pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?W1 \<bind> (\<lambda>zs. ?W2 \<bind> (\<lambda>ts.
          return_spmf (tOm C \<pi> k (tSI C ws zs ts)))))))) = T"
  proof -
    have "kgen \<bind> (\<lambda>k' :: 'b \<Rightarrow> 'f. ?V \<bind> (\<lambda>ws. pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?W1 \<bind> (\<lambda>zs. ?W2 \<bind> (\<lambda>ts.
          return_spmf (tOm C \<pi> k (tSI C ws zs ts))))))))
        = ?V \<bind> (\<lambda>ws. pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?W1 \<bind> (\<lambda>zs. ?W2 \<bind> (\<lambda>ts.
          return_spmf (tOm C \<pi> k (tSI C ws zs ts)))))))"
      by (simp add: bind_spmf_const ts_lossless_kgen lossless_weight_spmfD)
    also have "\<dots> = pgen \<bind> (\<lambda>\<pi>. ?V \<bind> (\<lambda>ws. kgen \<bind> (\<lambda>k. ?W1 \<bind> (\<lambda>zs. ?W2 \<bind> (\<lambda>ts.
          return_spmf (tOm C \<pi> k (tSI C ws zs ts)))))))"
      by (rule bind_commute_spmf)
    also have "\<dots> = pgen \<bind> (\<lambda>\<pi>. kgen \<bind> (\<lambda>k. ?V \<bind> (\<lambda>ws. ?W1 \<bind> (\<lambda>zs. ?W2 \<bind> (\<lambda>ts.
          return_spmf (tOm C \<pi> k (tSI C ws zs ts)))))))"
      by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
    also have "\<dots> = T"
      unfolding T_def slots_eq by (simp add: bind_spmf_assoc)
    finally show ?thesis .
  qed
  show ?thesis unfolding real ideal rT iT ..
qed

end

text \<open>The session is an instance of the interface of \<open>Adaptive_Core\<close>.\<close>

sublocale tske_session \<subseteq> adaptive_keygen tske_keygen encaps decaps kem_key_gen n d "shamir_share pts d" slot_list
    pgen pub_of tmu tview tres tkp tssh topn taux tsopn ttr
proof
  show "tview C r = tres C (tview C' r)" if "C \<subseteq> C'" for C C' r
    using that by (auto simp add: tview_def tres_def fun_eq_iff)
  show "ttr C w g = ttr C w g'" if "\<And>j. j \<in> C \<Longrightarrow> g j = g' j" for C g g' w
    using trsh_local[of C g g' pts "padl n d C" w] that by (simp add: ttr_def fun_eq_iff)
  show "map_spmf (\<lambda>(\<pi>, r). (\<pi>, tview C r, topn \<pi> r, tkp \<pi> r, map (tssh \<pi> r) [0..<n])) (pair_spmf pgen tmu)
      = map_spmf (\<lambda>(r, (ek, dk, sh), x). (pub_of ek, tview C r, tsopn C r ek x, (ek, dk),
            map (\<lambda>j. ttr C (tssh (pub_of ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n]))
          (pair_spmf tmu (pair_spmf key_and_shares taux))"
    if "C \<subseteq> {..<n}" "card C \<le> d" for C
    using that by (rule tske_static)
qed

context tske_session
begin

text \<open>
  Generation with adaptive corruptions and erasure, then the release game: the protocol game is
  the release game with the ideal generation \<open>tske_keygen\<close> and a fresh Shamir sharing, run by
  the simulator of \<open>Adaptive_Sim\<close>.
\<close>

theorem tske_real_is_ideal: "real_game b \<sigma> \<A> = release_game b (sim \<sigma> \<A>)"
  by (rule real_is_ideal)

theorem tske_adaptive_secure:
  "real_adv \<sigma> \<A> \<le> length slot_list * cca_adv (release_reduction (sim \<sigma> \<A>))"
  by (rule adaptive_keygen_secure)

end

section \<open>A dealer that is not corrupted before its post\<close>

text \<open>The adversary whose game has no output when seat \<open>i0\<close> is among those corrupted before the
  opening.\<close>

definition undealt :: "nat \<Rightarrow> (aidx \<Rightarrow> 'vs \<Rightarrow> 'os \<Rightarrow> ('a, 'q, 'r) gpv) \<Rightarrow> aidx \<Rightarrow> 'vs \<Rightarrow> 'os \<Rightarrow> ('a, 'q, 'r) gpv" where
  "undealt i0 \<P> = (\<lambda>\<iota> vs ops. if i0 \<in> fst \<iota> then Fail else \<P> \<iota> vs ops)"

context composed_release
begin

text \<open>With the dealer's seat among those corrupted before the opening the second stage of the
  guarded adversary has no output, and otherwise it is the adversary itself.\<close>

lemma undealt_corrupted:
  "i0 \<in> fst \<iota> \<Longrightarrow> comp_body2 chk b (undealt i0 \<P>) \<iota> vs ops K' okb = return_pmf None"
  by (cases okb; cases "cstart (fst \<iota>)") (simp_all add: comp_body2_def undealt_def)

lemma undealt_honest:
  "i0 \<notin> fst \<iota> \<Longrightarrow> comp_body2 chk b (undealt i0 \<P>) \<iota> vs ops K' okb = comp_body2 chk b \<P> \<iota> vs ops K' okb"
  by (simp add: comp_body2_def undealt_def)

end

section \<open>Generation, then the Tendermint model with release after decision\<close>

text \<open>
  n = 3f + 1 seats, sharing degree d with f \<le> d (the protocol has d = 2f), up to \<open>\<kappa>\<close> re-runs of
  a session before its opening, each with a fresh dealing. A slot is a value; a seat sends its
  share of the key of v only after it has decided v.
\<close>

locale tske_tendermint =
  tske_session pgen kgen enc pub_of that_of Ls LT encaps decaps kem_key_gen "3 * f + 1" d pts slot_list
  for pgen :: "'pub spmf"
    and kgen :: "('b::finite \<Rightarrow> 'f::{field,finite}) spmf"
    and enc :: "'pub \<Rightarrow> ('u::finite \<Rightarrow> 'f) \<Rightarrow> 'ek"
    and pub_of :: "'ek \<Rightarrow> 'pub"
    and that_of :: "'ek \<Rightarrow> ('u \<Rightarrow> 'f)"
    and Ls :: "('b \<Rightarrow> 'f) \<Rightarrow> ('m::finite \<Rightarrow> 'f)"
    and LT :: "'pub \<Rightarrow> ('b \<Rightarrow> 'f) \<Rightarrow> ('u \<Rightarrow> 'f)"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and f d :: nat
    and pts :: "'f list"
    and slot_list :: "'val list" +
  fixes \<kappa> :: nat
  assumes tt_f_le_d: "f \<le> d"

sublocale tske_tendermint \<subseteq> aa: adaptive_attempts tske_keygen encaps decaps kem_key_gen "3 * f + 1" d
    "shamir_share pts d" slot_list pgen pub_of tmu tview tres tkp tssh topn taux tsopn ttr \<kappa>
  by unfold_locales (simp add: tmu_def pair_spmf_alt_def ts_lossless_kgen lossless_iid)

sublocale tske_tendermint \<subseteq> tk: tendermint_attempts tske_keygen encaps decaps kem_key_gen f d
    "shamir_share pts d" slot_list pgen pub_of tmu tview tres "\<lambda>_. True" tkp tssh topn taux tsopn ttr "{}" \<kappa>
  by (intro tendermint_attempts.intro aa.att.attempt_keygen_axioms tendermint_attempts_axioms.intro tt_f_le_d)

context tske_tendermint
begin

text \<open>
  The composed statements. Stage 1: the adversary corrupts seats and aborts sessions, each move
  a function of the rows it has seen; all sessions open. Stage 2: it drives the consensus on
  the keys the sessions produced, with the seats corrupted in stage 1 corrupted from the first
  consensus state, and reads exactly the shares the consensus state entitles it to.

  Sealed while undecided: the challenge is for a value that no seat has decided, and the game
  refuses a consensus step in which a seat decides it. Sealed once decided otherwise: the
  challenge is for a value such that a different value has been decided, and no step is
  refused. In both, the advantage is at most the number of values times the IND-CCA advantage
  of an explicit adversary against the KEM with keys from \<open>tske_keygen\<close>.
\<close>

theorem tske_generation_release_is_ideal:
  "tk.und.comp_game True b \<sigma> \<P> = release_game b (aa.att.sim \<sigma> (tk.und.wrap \<P>))"
  by (rule tk.und.composed_is_ideal)

theorem tske_sealed_while_undecided:
  "tk.und.comp_adv True \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (aa.att.sim \<sigma> (tk.und.wrap \<P>)))"
  by (rule tk.und.composed_secure)

theorem tske_sealed_once_decided_otherwise:
  "tk.oth.comp_adv False \<sigma> \<P> \<le> length slot_list * cca_adv (release_reduction (aa.att.sim \<sigma> (tk.oth.wrap \<P>)))"
  by (rule tk.oth.composed_secure_unchecked)

end

section \<open>An instance\<close>

text \<open>f = 1 (four seats at the points 1..4 of GF(3329)), d = 2 = 2f, two values, one re-run. The
  dealer's vector is (s, e) with one coordinate each, the public parameter is a field element a,
  and the public contribution is a s + e.\<close>

interpretation toy_tske: tske_tendermint "spmf_of_set (UNIV :: gf3329 set)" "spmf_of_set (UNIV :: (bool \<Rightarrow> gf3329) set)"
  "\<lambda>(a :: gf3329) (t :: unit \<Rightarrow> gf3329). (a, t ())" fst "\<lambda>ek _. snd ek"
  "\<lambda>v _. v False" "\<lambda>a v _. a * v False + v True"
  "\<lambda>ek. toy_encaps (snd ek)" "\<lambda>ek. toy_decaps (snd ek)" "spmf_of_set UNIV" 1 2 "gf_points 4" "[False, True]" 1
proof
  show "vlinear (\<lambda>(v :: bool \<Rightarrow> gf3329) (_ :: unit). v False)"
    by (simp add: vlinear_def)
  show "vlinear (\<lambda>(v :: bool \<Rightarrow> gf3329) (_ :: unit). a * v False + v True)" for a :: gf3329
    by (simp add: vlinear_def fun_eq_iff algebra_simps)
  show "surj (\<lambda>v :: bool \<Rightarrow> gf3329. (\<lambda>_ :: unit. v False, \<lambda>_ :: unit. a * v False + v True))" for a :: gf3329
    by (rule surjI[where f="\<lambda>st. \<lambda>b. if b then snd st () - a * fst st () else fst st ()"]) (auto simp add: fun_eq_iff)
qed (use gf_points[of 4] in \<open>auto simp add: UNIV_bool fun_eq_iff\<close>)

end
