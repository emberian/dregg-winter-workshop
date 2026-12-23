theory Assembled_Blind
  imports Late_Check
begin

text \<open>
  Late-corruption soundness beyond a single unique-decoding degree check:

  1. \<^bold>\<open>Theorem 2 (\<open>assembled_blind_late_sound\<close>, \<open>assembled_blind_late_sound_3329\<close>)\<close>:
     Unpacked key generation deals every sharing at degree \<open>f\<close> (covered by the first check C1)
     and computes the blind of the degree-\<open>2f\<close> square check C3 locally from \<open>13 * f\<close> degree-\<open>f\<close>
     rows (\<open>Party::square_blind\<close> in \<open>protocol.rs\<close>):
       \<open>Z_c(X) = (\<Sum>l<f. X^(l+1) * b_{l,c}(X))\<close>.
     Because \<open>2e + f + 1 \<le> |H|\<close>, passing C1 outside \<open>E_deg\<close> pins every dealt row to one
     unique polynomial of degree at most \<open>f\<close> \<^emph>\<open>before\<close> the late corruption set \<open>S \<subseteq> H\<close>
     (\<open>|S| \<le> e\<close>) is chosen (\<open>unique_decoding_on\<close>, \<open>decoded_poly\<close>). The remaining \<open>\<ge> 2f + 1\<close>
     honest validators \<open>H - S\<close> therefore post evaluations of one fixed degree-\<open>2f\<close> polynomial
     \<open>G_c(X)\<close>, which determines \<open>G_c\<close> completely (\<open>assembled_blind_poly_fixed\<close>). Late
     corruption selects nothing, collapsing joint C1 + C3 late-corruption soundness to
     \<open>Pr[E_deg] + 1 / |F|^K \<le> (R * ((2e + f + 1) * e + 1) + e + 1) / 3329^13\<close>, with no
     independence assumption between the two checks' challenges. We also prove exact coset
     uniformity of the assembled blind (\<open>asm_blind_freedom_uniform\<close>).

  2. \<^bold>\<open>Theorem 3 (\<open>precoin_bound_check_late_sound\<close>, \<open>precoin_bound_check_late_sound_3329\<close>,
     \<open>precoin_bound_poly_check_late_sound\<close>)\<close>:
     Packed key generation checks degrees \<open>D, D_s, D_c \<le> 2f\<close> that exceed the unique-decoding
     radius at \<open>e = f\<close>. When every validator honest at the pre-coin commitment (\<open>H_c\<close>) is
     bound to its predetermined check vector up to \<open>\<epsilon>_bind\<close> (or \<open>None\<close>, which aborts an
     all-or-abort check), late corruption of any \<open>S \<subseteq> H_c\<close> (\<open>|S| \<le> e\<close>) passes an invalid
     polynomial tuple with probability at most \<open>\<epsilon>_bind + \<epsilon>_static\<close> at \<^emph>\<open>every\<close> degree
     \<open>k \<le> 2f\<close>. We also prove without-replacement column-opening soundness for the interleaved
     Reed--Solomon linear commitment of \<open>ligero.rs\<close> (\<open>ligero_honest_committer_subset_sound\<close>,
     \<open>ligero_numbers_3329\<close>: \<open>(293 / 3072)^39 < 2^-132\<close>) and the two-words-to-many-rows
     mutual-correlated-agreement reduction (\<open>two_words_to_many_rows\<close>).
\<close>

section \<open>Probability and measure tools\<close>

lemma measure_spmf_inter_set:
  "measure (measure_spmf p) A = measure (measure_spmf p) (A \<inter> set_spmf p)"
  by (rule measure_eq_AE) (auto simp add: AE_measure_spmf_iff)

lemma map_fst_pair_lossless:
  "lossless_spmf q \<Longrightarrow> map_spmf fst (pair_spmf p q) = p"
  by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_const lossless_spmf_def)

lemma map_snd_pair_lossless:
  "lossless_spmf p \<Longrightarrow> map_spmf snd (pair_spmf p q) = q"
  by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc bind_spmf_const lossless_spmf_def)

lemma measure_map_fst_Un_le:
  fixes \<mu> :: "('a \<times> 'b) spmf"
  assumes sub: "W \<subseteq> {z. fst z \<in> E1} \<union> {z. snd z \<in> E2}"
  shows "measure (measure_spmf \<mu>) W
       \<le> measure (measure_spmf (map_spmf fst \<mu>)) E1 + measure (measure_spmf (map_spmf snd \<mu>)) E2"
proof -
  have p1: "fst -` E1 = {z :: 'a \<times> 'b. fst z \<in> E1}" by auto
  have p2: "snd -` E2 = {z :: 'a \<times> 'b. snd z \<in> E2}" by auto
  have "measure (measure_spmf \<mu>) W \<le> measure (measure_spmf \<mu>) ({z. fst z \<in> E1} \<union> {z. snd z \<in> E2})"
    by (rule measure_spmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> \<le> measure (measure_spmf \<mu>) {z. fst z \<in> E1} + measure (measure_spmf \<mu>) {z. snd z \<in> E2}"
    by (rule measure_Un_le) simp_all
  also have "\<dots> = measure (measure_spmf (map_spmf fst \<mu>)) E1 + measure (measure_spmf (map_spmf snd \<mu>)) E2"
    by (simp only: measure_map_spmf p1 p2)
  finally show ?thesis .
qed

lemma bind_fst_bound:
  fixes p :: "'a spmf" and F :: "'a \<Rightarrow> 'b spmf"
  shows "measure (measure_spmf (p \<bind> (\<lambda>x. map_spmf (Pair x) (F x)))) {z. bad (fst z)}
       \<le> measure (measure_spmf p) {x. bad x}"
proof -
  let ?M = "p \<bind> (\<lambda>x. map_spmf (Pair x) (F x))"
  let ?I = "\<lambda>x. indicator {x. bad x} x :: real"
  have m: "map_spmf (\<lambda>z. bad (fst z)) ?M = p \<bind> (\<lambda>x. map_spmf (\<lambda>_. bad x) (F x))"
    by (simp add: map_spmf_bind_spmf spmf.map_comp o_def)
  have pre: "(\<lambda>z :: 'a \<times> 'b. bad (fst z)) -` {True} = {z. bad (fst z)}" by auto
  have ptw: "spmf (map_spmf (\<lambda>_. bad x) (F x)) True \<le> ?I x" for x
  proof (cases "bad x")
    case True
    have u: "(\<lambda>_ :: 'b. True) -` {True} = UNIV" by auto
    have "spmf (map_spmf (\<lambda>_. bad x) (F x)) True = measure (measure_spmf (F x)) UNIV"
      using True by (simp only: spmf_map u)
    also have "\<dots> \<le> 1"
      using measure_spmf.subprob_measure_le_1[of "F x"] by (simp add: space_measure_spmf)
    also have "\<dots> = ?I x" using True by simp
    finally show ?thesis .
  next
    case False
    have e: "(\<lambda>_ :: 'b. False) -` {True} = {}" by auto
    show ?thesis using False by (simp only: spmf_map e) simp
  qed
  have "measure (measure_spmf ?M) {z. bad (fst z)} = spmf (map_spmf (\<lambda>z. bad (fst z)) ?M) True"
    by (simp only: spmf_map pre)
  also have "\<dots> = (\<integral>x. spmf (map_spmf (\<lambda>_. bad x) (F x)) True \<partial>measure_spmf p)"
    by (simp only: m spmf_bind)
  also have "\<dots> \<le> (\<integral>x. ?I x \<partial>measure_spmf p)"
  proof (rule integral_mono_AE)
    show "integrable (measure_spmf p) (\<lambda>x. spmf (map_spmf (\<lambda>_. bad x) (F x)) True)"
      by (rule measure_spmf.integrable_const_bound[where B = 1]) (auto simp add: pmf_le_1)
    show "integrable (measure_spmf p) ?I"
      by (rule measure_spmf.integrable_const_bound[where B = 1]) (auto simp add: indicator_def)
    show "AE x in measure_spmf p. spmf (map_spmf (\<lambda>_. bad x) (F x)) True \<le> ?I x"
      using ptw by simp
  qed
  also have "\<dots> = measure (measure_spmf p) {x. bad x}" by (simp add: space_measure_spmf)
  finally show ?thesis .
qed

section \<open>Unique decoding on \<open>H - S\<close>\<close>

definition close_on :: "nat \<Rightarrow> nat \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> 'f::field) \<Rightarrow> ('i \<Rightarrow> 'f) \<Rightarrow> bool" where
  "close_on k e H pt w \<longleftrightarrow> (\<exists>S. S \<subseteq> H \<and> card S \<le> e \<and> w \<in> deg_on k (H - S) pt)"

lemma unique_decoding_on:
  fixes p1 p2 :: "'f::field poly"
  assumes finH: "finite H" and inj: "inj_on pt H" and room: "2 * e + k + 1 \<le> card H"
    and S1: "S1 \<subseteq> H" "card S1 \<le> e" and S2: "S2 \<subseteq> H" "card S2 \<le> e"
    and p1: "degree p1 \<le> k" "\<And>i. i \<in> H - S1 \<Longrightarrow> w i = poly p1 (pt i)"
    and p2: "degree p2 \<le> k" "\<And>i. i \<in> H - S2 \<Longrightarrow> w i = poly p2 (pt i)"
  shows "p1 = p2"
proof (rule poly_eq_on[where H = "H - (S1 \<union> S2)" and pt = pt and k = k])
  have finS1: "finite S1" and finS2: "finite S2"
    using S1(1) S2(1) finH by (auto intro: finite_subset)
  have subU: "S1 \<union> S2 \<subseteq> H" using S1(1) S2(1) by simp
  have finU: "finite (S1 \<union> S2)" using finS1 finS2 by simp
  have cU: "card (S1 \<union> S2) \<le> 2 * e"
    using card_Un_le[of S1 S2] S1(2) S2(2) by linarith
  show "finite (H - (S1 \<union> S2))" using finH by simp
  show "inj_on pt (H - (S1 \<union> S2))" using inj by (rule inj_on_subset) blast
  have "card (H - (S1 \<union> S2)) = card H - card (S1 \<union> S2)"
    using card_Diff_subset[OF finU subU] .
  then show "k < card (H - (S1 \<union> S2))" using room cU by linarith
  show "degree p1 \<le> k" and "degree p2 \<le> k" by (rule p1(1), rule p2(1))
  fix i assume i: "i \<in> H - (S1 \<union> S2)"
  then have "w i = poly p1 (pt i)" and "w i = poly p2 (pt i)"
    using p1(2)[of i] p2(2)[of i] by auto
  then show "poly p1 (pt i) = poly p2 (pt i)" by simp
qed

definition decoded_poly :: "nat \<Rightarrow> nat \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> 'f::field) \<Rightarrow> ('i \<Rightarrow> 'f) \<Rightarrow> 'f poly" where
  "decoded_poly k e H pt w =
     (THE p. degree p \<le> k \<and> (\<exists>S. S \<subseteq> H \<and> card S \<le> e \<and> (\<forall>i\<in>H - S. w i = poly p (pt i))))"

lemma decoded_poly_unique:
  assumes finH: "finite H" and inj: "inj_on pt H" and room: "2 * e + k + 1 \<le> card H"
    and S: "S \<subseteq> H" "card S \<le> e"
    and p: "degree p \<le> k" "\<And>i. i \<in> H - S \<Longrightarrow> w i = poly p (pt i)"
  shows "decoded_poly k e H pt w = p"
  unfolding decoded_poly_def
proof (rule the_equality)
  show "degree p \<le> k \<and> (\<exists>S. S \<subseteq> H \<and> card S \<le> e \<and> (\<forall>i\<in>H - S. w i = poly p (pt i)))"
    using S p by blast
  fix q assume "degree q \<le> k \<and> (\<exists>S'. S' \<subseteq> H \<and> card S' \<le> e \<and> (\<forall>i\<in>H - S'. w i = poly q (pt i)))"
  then obtain S' where S': "S' \<subseteq> H" "card S' \<le> e"
    and q: "degree q \<le> k" "\<And>i. i \<in> H - S' \<Longrightarrow> w i = poly q (pt i)" by blast
  show "q = p" by (rule unique_decoding_on[OF finH inj room S' S q p])
qed

lemma decoded_poly_agrees:
  assumes finH: "finite H" and inj: "inj_on pt H" and room: "2 * e + k + 1 \<le> card H"
    and S: "S \<subseteq> H" "card S \<le> e" and deg: "w \<in> deg_on k (H - S) pt"
  shows "degree (decoded_poly k e H pt w) \<le> k"
    and "\<And>i. i \<in> H - S \<Longrightarrow> w i = poly (decoded_poly k e H pt w) (pt i)"
proof -
  from deg obtain p where p: "degree p \<le> k" "\<And>i. i \<in> H - S \<Longrightarrow> w i = poly p (pt i)"
    by (auto simp add: deg_on_def)
  have eq: "decoded_poly k e H pt w = p"
    by (rule decoded_poly_unique[OF finH inj room S p])
  show "degree (decoded_poly k e H pt w) \<le> k" using eq p(1) by simp
  show "w i = poly (decoded_poly k e H pt w) (pt i)" if "i \<in> H - S" for i
    using eq p(2)[OF that] by simp
qed

section \<open>The assembled square blind: degree, zero at zero, and coset uniformity\<close>

text \<open>
  \<open>Party::square_blind\<close> in \<open>protocol.rs\<close>: validator \<open>i\<close> evaluates
  \<open>Z_c(pt i) = (\<Sum>l<f. (pt i)^(l+1) * b_{l,c}(pt i))\<close> from \<open>f\<close> extracted rows \<open>b_{l,c}\<close>
  per challenge coordinate \<open>c\<close>.
\<close>

definition asm_blind_val :: "nat \<Rightarrow> ('i \<Rightarrow> 'f::field) \<Rightarrow> (nat \<Rightarrow> 'k \<Rightarrow> 'i \<Rightarrow> 'f) \<Rightarrow> 'k \<Rightarrow> 'i \<Rightarrow> 'f" where
  "asm_blind_val f pt bw c i = (\<Sum>l<f. pt i ^ Suc l * bw l c i)"

definition asm_blind_poly :: "nat \<Rightarrow> (nat \<Rightarrow> 'k \<Rightarrow> 'f::field poly) \<Rightarrow> 'k \<Rightarrow> 'f poly" where
  "asm_blind_poly f bp c = (\<Sum>l<f. monom 1 (Suc l) * bp l c)"

lemma degree_asm_blind_poly:
  fixes bp :: "nat \<Rightarrow> 'k \<Rightarrow> 'f::field poly"
  assumes db: "\<And>l. l < f \<Longrightarrow> degree (bp l c) \<le> f"
  shows "degree (asm_blind_poly f bp c) \<le> 2 * f"
  unfolding asm_blind_poly_def
proof (rule degree_sum_le)
  show "finite {..<f}" by simp
  fix l assume l: "l \<in> {..<f}"
  then have lf: "Suc l \<le> f" and dl: "degree (bp l c) \<le> f" using db by auto
  have dm: "degree (monom (1 :: 'f) (Suc l)) \<le> Suc l" by (rule degree_monom_le)
  have "degree (monom (1 :: 'f) (Suc l) * bp l c) \<le> degree (monom (1 :: 'f) (Suc l)) + degree (bp l c)"
    by (rule degree_mult_le)
  also have "\<dots> \<le> f + f" using dm lf dl by linarith
  finally show "degree (monom (1 :: 'f) (Suc l) * bp l c) \<le> 2 * f" by simp
qed

lemma poly_asm_blind_poly_0: "poly (asm_blind_poly f bp c) 0 = 0"
  by (simp add: asm_blind_poly_def poly_sum poly_monom)

lemma poly_asm_blind_poly:
  "poly (asm_blind_poly f bp c) x = (\<Sum>l<f. x ^ Suc l * poly (bp l c) x)"
  by (simp add: asm_blind_poly_def poly_sum poly_monom)

lemma asm_blind_in_deg0_on:
  fixes bp :: "nat \<Rightarrow> 'k \<Rightarrow> 'f::field poly"
  assumes db: "\<And>l. l < f \<Longrightarrow> degree (bp l c) \<le> f"
  shows "(\<lambda>i. poly (asm_blind_poly f bp c) (pt i)) \<in> deg0_on (2 * f) D pt"
  unfolding deg0_on_def
  using degree_asm_blind_poly[of f bp c, OF db] poly_asm_blind_poly_0[of f bp c] by blast

text \<open>
  Privacy of the assembled blind: given \<open>c_cor \<le> f\<close> corrupted shares, each degree-\<open>f\<close> blind
  row is uniform up to \<open>V_C(X) * h_l(X)\<close> with \<open>h_l\<close> uniform of degree \<open>\<le> f - c_cor\<close>.
  The map \<open>(h_0, \<dots>, h_{f-1}) \<mapsto> (\<Sum>l<f. X^l * h_l(X))\<close> is a linear surjection onto all
  polynomials of degree \<open>\<le> 2f - c_cor - 1\<close>, so its image under the uniform distribution on
  \<open>f\<close>-tuples is \<^emph>\<open>exactly\<close> uniform.
\<close>

definition blind_freedom_space :: "nat \<Rightarrow> nat \<Rightarrow> ('f::field poly) list set" where
  "blind_freedom_space f c_cor = {hs. length hs = f \<and> (\<forall>p\<in>set hs. degree p \<le> f - c_cor)}"

definition blind_combine :: "('f::field poly) list \<Rightarrow> 'f poly" where
  "blind_combine hs = (\<Sum>l<length hs. monom 1 l * hs ! l)"

lemma finite_poly_deg_le:
  "finite {p :: 'f::{field,finite} poly. degree p \<le> m}"
proof -
  have "{p :: 'f poly. degree p \<le> m} \<subseteq> Poly ` {cs :: 'f list. set cs \<subseteq> UNIV \<and> length cs = Suc m}"
  proof
    fix p :: "'f poly" assume pm: "p \<in> {p. degree p \<le> m}"
    then have dm: "degree p \<le> m" by simp
    have eq: "p = Poly (map (coeff p) [0..<Suc m])" by (rule Poly_coeffs_upto[OF dm, symmetric])
    show "p \<in> Poly ` {cs. set cs \<subseteq> UNIV \<and> length cs = Suc m}"
      by (subst eq, rule image_eqI[where x = "map (coeff p) [0..<Suc m]"]) simp_all
  qed
  then show ?thesis
    by (rule finite_subset) (rule finite_imageI[OF finite_lists_length_eq]; simp)
qed

lemma finite_blind_freedom_space:
  "finite (blind_freedom_space f c_cor :: ('f::{field,finite} poly) list set)"
  unfolding blind_freedom_space_def
  by (rule finite_subset[where B = "{hs. set hs \<subseteq> {p. degree p \<le> f - c_cor} \<and> length hs = f}"])
     (auto simp add: finite_lists_length_eq finite_poly_deg_le)

lemma degree_blind_combine:
  fixes hs :: "('f::field poly) list"
  assumes f0: "0 < f" and cf: "c_cor \<le> f" and hs: "hs \<in> blind_freedom_space f c_cor"
  shows "degree (blind_combine hs) \<le> 2 * f - c_cor - 1"
  unfolding blind_combine_def
proof (rule degree_sum_le)
  show "finite {..<length hs}" by simp
  fix l assume l: "l \<in> {..<length hs}"
  have len: "length hs = f" and degs: "\<forall>p\<in>set hs. degree p \<le> f - c_cor"
    using hs by (auto simp add: blind_freedom_space_def)
  have lf: "l < f" using l len by simp
  then have dhl: "degree (hs ! l) \<le> f - c_cor" using degs len by auto
  have dm: "degree (monom (1 :: 'f) l) \<le> l" by (rule degree_monom_le)
  have "degree (monom (1 :: 'f) l * hs ! l) \<le> degree (monom (1 :: 'f) l) + degree (hs ! l)"
    by (rule degree_mult_le)
  also have "\<dots> \<le> l + (f - c_cor)" using dm dhl by linarith
  also have "\<dots> \<le> 2 * f - c_cor - 1" using lf f0 cf by linarith
  finally show "degree (monom (1 :: 'f) l * hs ! l) \<le> 2 * f - c_cor - 1" .
qed

lemma blind_combine_add:
  assumes "length hs1 = f" "length hs2 = f"
  shows "blind_combine (map2 (+) hs1 hs2) = blind_combine hs1 + blind_combine hs2"
  using assms by (simp add: blind_combine_def distrib_left sum.distrib)

lemma blind_combine_diff:
  assumes "length hs1 = f" "length hs2 = f"
  shows "blind_combine (map2 (-) hs1 hs2) = blind_combine hs1 - blind_combine hs2"
  using assms by (simp add: blind_combine_def right_diff_distrib sum_subtractf)

lemma asm_blind_freedom_surj:
  fixes q :: "'f::field poly"
  assumes f0: "0 < f" and cf: "c_cor \<le> f" and dq: "degree q \<le> 2 * f - c_cor - 1"
  shows "\<exists>hs \<in> blind_freedom_space f c_cor. blind_combine hs = q"
proof -
  define M where "M = 2 * f - c_cor - 1"
  define hs_k where "hs_k k = map (\<lambda>l. if l = min k (f - 1) then monom (coeff q k) (k - min k (f - 1)) else 0) [0..<f]"
    for k :: nat
  have hsk_space: "hs_k k \<in> blind_freedom_space f c_cor" if kM: "k \<le> M" for k
  proof -
    have "k - min k (f - 1) \<le> f - c_cor" using kM f0 cf unfolding M_def by linarith
    then have "degree (monom (coeff q k) (k - min k (f - 1))) \<le> f - c_cor"
      using degree_monom_le[of "coeff q k" "k - min k (f - 1)"] by linarith
    then show ?thesis by (auto simp add: hs_k_def blind_freedom_space_def)
  qed
  have hsk_comb: "blind_combine (hs_k k) = monom (coeff q k) k" if kM: "k \<le> M" for k
  proof -
    define l0 where "l0 = min k (f - 1)"
    have l0f: "l0 < f" and le_k: "l0 \<le> k" using f0 unfolding l0_def by linarith+
    have l_len: "length (hs_k k) = f" by (simp add: hs_k_def)
    have term_eq: "monom 1 l * hs_k k ! l = (if l = l0 then monom 1 l0 * monom (coeff q k) (k - l0) else 0)"
      if "l \<in> {..<f}" for l
      using that by (simp add: hs_k_def l0_def)
    have "blind_combine (hs_k k) = (\<Sum>l<f. if l = l0 then monom 1 l0 * monom (coeff q k) (k - l0) else 0)"
      unfolding blind_combine_def l_len by (rule sum.cong[OF refl term_eq])
    also have "\<dots> = monom 1 l0 * monom (coeff q k) (k - l0)"
      using l0f by simp
    also have "\<dots> = monom (coeff q k) (l0 + (k - l0))"
      by (simp add: mult_monom)
    also have "\<dots> = monom (coeff q k) k" using le_k by simp
    finally show ?thesis .
  qed
  have "\<exists>hs \<in> blind_freedom_space f c_cor. blind_combine hs = (\<Sum>k\<le>m. monom (coeff q k) k)"
    if "m \<le> M" for m
    using that
  proof (induction m)
    case 0
    have "0 \<le> M" by simp
    from hsk_space[OF this] hsk_comb[OF this]
    show ?case by auto
  next
    case (Suc m)
    then obtain hs0 where hs0: "hs0 \<in> blind_freedom_space f c_cor"
      and c0: "blind_combine hs0 = (\<Sum>k\<le>m. monom (coeff q k) k)" by auto
    have sm: "Suc m \<le> M" using Suc.prems by simp
    define hs1 where "hs1 = map2 (+) hs0 (hs_k (Suc m))"
    have l0: "length hs0 = f" and l1: "length (hs_k (Suc m)) = f"
      using hs0 hsk_space[OF sm] by (auto simp add: blind_freedom_space_def)
    have "hs1 \<in> blind_freedom_space f c_cor"
      unfolding hs1_def blind_freedom_space_def
    proof (intro CollectI conjI ballI)
      show "length (map2 (+) hs0 (hs_k (Suc m))) = f" using l0 l1 by simp
      fix p assume "p \<in> set (map2 (+) hs0 (hs_k (Suc m)))"
      then obtain i where i: "i < f" "p = hs0 ! i + hs_k (Suc m) ! i"
        using l0 l1 by (auto simp add: set_zip in_set_conv_nth)
      have "degree (hs0 ! i) \<le> f - c_cor" and "degree (hs_k (Suc m) ! i) \<le> f - c_cor"
        using hs0 hsk_space[OF sm] i(1) l0 l1 by (auto simp add: blind_freedom_space_def)
      then show "degree p \<le> f - c_cor" unfolding i(2) by (rule degree_add_le)
    qed
    moreover have "blind_combine hs1 = (\<Sum>k\<le>Suc m. monom (coeff q k) k)"
      unfolding hs1_def blind_combine_add[OF l0 l1] c0 hsk_comb[OF sm] by simp
    ultimately show ?case by blast
  qed
  from this[of M, OF le_refl] obtain hs where hs: "hs \<in> blind_freedom_space f c_cor"
    and eq: "blind_combine hs = (\<Sum>k\<le>M. monom (coeff q k) k)" by blast
  have "(\<Sum>k\<le>M. monom (coeff q k) k) = q"
    by (rule poly_as_sum_of_monoms') (use dq M_def in simp)
  with hs eq show ?thesis by auto
qed

theorem asm_blind_freedom_uniform:
  assumes f0: "0 < f" and cf: "c_cor \<le> f"
  shows "map_spmf blind_combine
           (spmf_of_set (blind_freedom_space f c_cor :: ('f::{field,finite} poly) list set))
       = spmf_of_set {q :: 'f poly. degree q \<le> 2 * f - c_cor - 1}"
proof (rule spmf_eqI)
  let ?H = "blind_freedom_space f c_cor :: ('f poly) list set"
  let ?Q = "{q :: 'f poly. degree q \<le> 2 * f - c_cor - 1}"
  let ?K = "{hs \<in> ?H. blind_combine hs = 0}"
  have finH: "finite ?H" by (rule finite_blind_freedom_space)
  have finQ: "finite ?Q" by (rule finite_poly_deg_le)
  have zH: "replicate f 0 \<in> ?H" by (auto simp add: blind_freedom_space_def)
  then have neH: "?H \<noteq> {}" by blast
  have zQ: "0 \<in> ?Q" by simp
  then have neQ: "?Q \<noteq> {}" by blast
  have im: "blind_combine ` ?H = ?Q"
    using degree_blind_combine[OF f0 cf] asm_blind_freedom_surj[OF f0 cf] by auto
  have fiber_card: "card {hs \<in> ?H. blind_combine hs = q} = card ?K" if q: "q \<in> ?Q" for q
  proof -
    from asm_blind_freedom_surj[OF f0 cf, of q] q obtain h0 where h0: "h0 \<in> ?H" "blind_combine h0 = q"
      by auto
    have lh0: "length h0 = f" using h0(1) by (simp add: blind_freedom_space_def)
    have add_in: "map2 (+) h0 k \<in> ?H" if k: "k \<in> ?K" for k
    proof -
      have lk: "length k = f" using k by (simp add: blind_freedom_space_def)
      show ?thesis unfolding blind_freedom_space_def
      proof (intro CollectI conjI ballI)
        show "length (map2 (+) h0 k) = f" using lh0 lk by simp
        fix p assume "p \<in> set (map2 (+) h0 k)"
        then obtain i where i: "i < f" "p = h0 ! i + k ! i"
          using lh0 lk by (auto simp add: set_zip in_set_conv_nth)
        have "degree (h0 ! i) \<le> f - c_cor" and "degree (k ! i) \<le> f - c_cor"
          using h0(1) k i(1) lh0 lk by (auto simp add: blind_freedom_space_def)
        then show "degree p \<le> f - c_cor" unfolding i(2) by (rule degree_add_le)
      qed
    qed
    have sub_in: "map2 (-) hs h0 \<in> ?H" if hs: "hs \<in> ?H" for hs
    proof -
      have lhs: "length hs = f" using hs by (simp add: blind_freedom_space_def)
      show ?thesis unfolding blind_freedom_space_def
      proof (intro CollectI conjI ballI)
        show "length (map2 (-) hs h0) = f" using lhs lh0 by simp
        fix p assume "p \<in> set (map2 (-) hs h0)"
        then obtain i where i: "i < f" "p = hs ! i - h0 ! i"
          using lhs lh0 by (auto simp add: set_zip in_set_conv_nth)
        have "degree (hs ! i) \<le> f - c_cor" and "degree (h0 ! i) \<le> f - c_cor"
          using hs h0(1) i(1) lhs lh0 by (auto simp add: blind_freedom_space_def)
        then show "degree p \<le> f - c_cor" unfolding i(2) by (rule degree_diff_le)
      qed
    qed
    have bij: "bij_betw (\<lambda>k. map2 (+) h0 k) ?K {hs \<in> ?H. blind_combine hs = q}"
    proof (rule bij_betwI[where g = "\<lambda>hs. map2 (-) hs h0"])
      show "(\<lambda>k. map2 (+) h0 k) \<in> ?K \<rightarrow> {hs \<in> ?H. blind_combine hs = q}"
      proof
        fix k assume k: "k \<in> ?K"
        then have lk: "length k = f" by (simp add: blind_freedom_space_def)
        show "map2 (+) h0 k \<in> {hs \<in> ?H. blind_combine hs = q}"
          using add_in[OF k] blind_combine_add[OF lh0 lk] h0(2) k by simp
      qed
      show "(\<lambda>hs. map2 (-) hs h0) \<in> {hs \<in> ?H. blind_combine hs = q} \<rightarrow> ?K"
      proof
        fix hs assume hs: "hs \<in> {hs \<in> ?H. blind_combine hs = q}"
        then have lhs: "length hs = f" by (simp add: blind_freedom_space_def)
        show "map2 (-) hs h0 \<in> ?K"
          using sub_in[of hs] hs blind_combine_diff[OF lhs lh0] h0(2) by simp
      qed
      fix k assume "k \<in> ?K"
      then have lk: "length k = f" by (simp add: blind_freedom_space_def)
      show "map2 (-) (map2 (+) h0 k) h0 = k"
        by (rule nth_equalityI) (simp_all add: lh0 lk)
    next
      fix hs assume "hs \<in> {hs \<in> ?H. blind_combine hs = q}"
      then have lhs: "length hs = f" by (simp add: blind_freedom_space_def)
      show "map2 (+) h0 (map2 (-) hs h0) = hs"
        by (rule nth_equalityI) (simp_all add: lh0 lhs)
    qed
    show ?thesis by (rule bij_betw_same_card[OF bij, symmetric])
  qed
  have card_split: "card ?H = card ?Q * card ?K"
  proof -
    have "?H = (\<Union>q\<in>?Q. {hs \<in> ?H. blind_combine hs = q})" using im by auto
    then have "card ?H = card (\<Union>q\<in>?Q. {hs \<in> ?H. blind_combine hs = q})" by simp
    also have "\<dots> = (\<Sum>q\<in>?Q. card {hs \<in> ?H. blind_combine hs = q})"
      by (rule card_UN_disjoint[OF finQ]) (use finH in auto)
    also have "\<dots> = (\<Sum>q\<in>?Q. card ?K)"
      by (rule sum.cong[OF refl]) (rule fiber_card)
    also have "\<dots> = card ?Q * card ?K" by simp
    finally show ?thesis .
  qed
  have cK0: "0 < card ?K"
  proof -
    have "replicate f 0 \<in> ?K" using zH by (simp add: blind_combine_def)
    moreover have "finite ?K" using finH by simp
    ultimately show ?thesis by (auto simp add: card_gt_0_iff)
  qed
  fix q :: "'f poly"
  have pre1: "blind_combine -` {q} \<inter> ?H = {hs \<in> ?H. blind_combine hs = q}" by auto
  have pre2: "?H \<inter> blind_combine -` {q} = {hs \<in> ?H. blind_combine hs = q}" by auto
  show "spmf (map_spmf blind_combine (spmf_of_set ?H)) q = spmf (spmf_of_set ?Q) q"
  proof (cases "q \<in> ?Q")
    case True
    have "spmf (map_spmf blind_combine (spmf_of_set ?H)) q = real (card {hs \<in> ?H. blind_combine hs = q}) / real (card ?H)"
      using finH neH by (simp add: spmf_map measure_spmf_of_set pre1 pre2)
    also have "\<dots> = real (card ?K) / real (card ?Q * card ?K)"
      by (simp only: fiber_card[OF True] card_split)
    also have "\<dots> = 1 / real (card ?Q)" using cK0 by simp
    also have "\<dots> = spmf (spmf_of_set ?Q) q" using True finQ by (simp add: spmf_of_set)
    finally show ?thesis .
  next
    case False
    then have "{hs \<in> ?H. blind_combine hs = q} = {}" using im by auto
    then show ?thesis using False finH finQ by (simp add: spmf_map measure_spmf_of_set pre1 pre2 spmf_of_set)
  qed
qed

section \<open>Theorem 2: unpacked late-corruption soundness with the assembled blind\<close>

definition c1_post :: "('k \<Rightarrow> 'i \<Rightarrow> 'f::field) \<Rightarrow> ('b::finite \<Rightarrow> 'i \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'b \<Rightarrow> 'f) \<Rightarrow> 'k \<Rightarrow> 'i \<Rightarrow> 'f" where
  "c1_post w0 w \<gamma>1 c i = w0 c i + (\<Sum>b\<in>UNIV. \<gamma>1 c b * w b i)"

definition c3_asm_post :: "nat \<Rightarrow> ('i \<Rightarrow> 'f::field) \<Rightarrow> ('b \<Rightarrow> 'i \<Rightarrow> 'f) \<Rightarrow> ('m::finite \<Rightarrow> 'b)
    \<Rightarrow> (nat \<Rightarrow> 'k \<Rightarrow> 'b) \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> 'k \<Rightarrow> 'i \<Rightarrow> 'f" where
  "c3_asm_post f pt w ix_x ix_b y \<gamma>s c i =
     (\<Sum>l<f. pt i ^ Suc l * w (ix_b l c) i)
     + (\<Sum>m\<in>UNIV. \<gamma>s c m * (w (ix_x m) i * w (ix_x m) i - y m))"

text \<open>
  The core deterministic step of Theorem 2: once C1 pins the degree-\<open>f\<close> rows on \<open>H - S\<close>,
  the degree-\<open>2f\<close> polynomial \<open>G_c\<close> of the square check is uniquely determined before \<open>S\<close>
  is chosen, and acceptance on \<open>H - S\<close> forces \<open>G_c(0) = 0\<close>.
\<close>

lemma assembled_blind_poly_fixed:
  fixes pt :: "'i \<Rightarrow> 'f::field" and w :: "'b \<Rightarrow> 'i \<Rightarrow> 'f"
    and ix_x :: "'m::finite \<Rightarrow> 'b" and ix_b :: "nat \<Rightarrow> 'k \<Rightarrow> 'b"
    and y :: "'m \<Rightarrow> 'f" and \<gamma>s :: "'k \<Rightarrow> 'm \<Rightarrow> 'f"
  assumes finH: "finite H" and inj: "inj_on pt H"
    and room_deg: "2 * e + f + 1 \<le> card H" and room_sq: "2 * f + 1 + e \<le> card H"
    and S: "S \<subseteq> H" "card S \<le> e"
    and x_deg: "\<And>m. w (ix_x m) \<in> deg_on f (H - S) pt"
    and b_deg: "\<And>l. l < f \<Longrightarrow> w (ix_b l c) \<in> deg_on f (H - S) pt"
    and pass_sq: "c3_asm_post f pt w ix_x ix_b y \<gamma>s c \<in> deg0_on (2 * f) (H - S) pt"
  defines "P \<equiv> \<lambda>m. decoded_poly f e H pt (w (ix_x m))"
    and "BP \<equiv> \<lambda>l c'. decoded_poly f e H pt (w (ix_b l c'))"
  shows "degree (asm_blind_poly f BP c + (\<Sum>m\<in>UNIV. smult (\<gamma>s c m) (P m * P m - [:y m:]))) \<le> 2 * f"
    and "\<And>q. degree q \<le> 2 * f \<Longrightarrow> (\<forall>i\<in>H - S. c3_asm_post f pt w ix_x ix_b y \<gamma>s c i = poly q (pt i))
           \<Longrightarrow> q = asm_blind_poly f BP c + (\<Sum>m\<in>UNIV. smult (\<gamma>s c m) (P m * P m - [:y m:]))"
    and "(\<Sum>m\<in>UNIV. \<gamma>s c m * (poly (P m) 0 * poly (P m) 0 - y m)) = 0"
proof -
  define G where "G = asm_blind_poly f BP c + (\<Sum>m\<in>UNIV. smult (\<gamma>s c m) (P m * P m - [:y m:]))"
  have dP: "degree (P m) \<le> f" and agP: "\<And>i. i \<in> H - S \<Longrightarrow> w (ix_x m) i = poly (P m) (pt i)" for m
    unfolding P_def using decoded_poly_agrees[OF finH inj room_deg S x_deg[of m]] by simp_all
  have dBP: "degree (BP l c) \<le> f" and agBP: "\<And>i. i \<in> H - S \<Longrightarrow> w (ix_b l c) i = poly (BP l c) (pt i)"
    if "l < f" for l
    unfolding BP_def using decoded_poly_agrees[OF finH inj room_deg S b_deg[OF that]] by simp_all
  have dZ: "degree (asm_blind_poly f BP c) \<le> 2 * f"
    by (rule degree_asm_blind_poly[of f BP c, OF dBP])
  have dterm: "degree (smult (\<gamma>s c m) (P m * P m - [:y m:])) \<le> 2 * f" for m
  proof -
    have "degree (P m * P m) \<le> degree (P m) + degree (P m)" by (rule degree_mult_le)
    then have "degree (P m * P m) \<le> 2 * f" using dP[of m] by linarith
    then have "degree (P m * P m - [:y m:]) \<le> 2 * f" by (rule degree_diff_le) simp
    then show ?thesis using degree_smult_le[of "\<gamma>s c m" "P m * P m - [:y m:]"] by linarith
  qed
  have dG: "degree G \<le> 2 * f"
    unfolding G_def by (rule degree_add_le[OF dZ degree_sum_le]) (use dterm in simp_all)
  then show "degree (asm_blind_poly f BP c + (\<Sum>m\<in>UNIV. smult (\<gamma>s c m) (P m * P m - [:y m:]))) \<le> 2 * f"
    unfolding G_def .
  have evalG: "c3_asm_post f pt w ix_x ix_b y \<gamma>s c i = poly G (pt i)" if i: "i \<in> H - S" for i
  proof -
    have z: "(\<Sum>l<f. pt i ^ Suc l * w (ix_b l c) i) = poly (asm_blind_poly f BP c) (pt i)"
      unfolding poly_asm_blind_poly
    proof (rule sum.cong[OF refl])
      fix l assume "l \<in> {..<f}"
      then have "w (ix_b l c) i = poly (BP l c) (pt i)" using agBP[OF _ i] by simp
      then show "pt i ^ Suc l * w (ix_b l c) i = pt i ^ Suc l * poly (BP l c) (pt i)" by simp
    qed
    have s: "(\<Sum>m\<in>UNIV. \<gamma>s c m * (w (ix_x m) i * w (ix_x m) i - y m))
        = poly (\<Sum>m\<in>UNIV. smult (\<gamma>s c m) (P m * P m - [:y m:])) (pt i)"
      by (simp add: poly_sum agP[OF i])
    show ?thesis unfolding c3_asm_post_def G_def z s by simp
  qed
  have finS: "finite S" using S(1) finH by (rule finite_subset)
  have cHS: "2 * f < card (H - S)"
    using card_Diff_subset[OF finS S(1)] room_sq S(2) by linarith
  have uniqG: "q = G"
    if dq: "degree q \<le> 2 * f"
      and agq: "\<forall>i\<in>H - S. c3_asm_post f pt w ix_x ix_b y \<gamma>s c i = poly q (pt i)" for q
  proof (rule poly_eq_on[where H = "H - S" and pt = pt and k = "2 * f"])
    show "finite (H - S)" using finH by simp
    show "inj_on pt (H - S)" using inj by (rule inj_on_subset) blast
    show "2 * f < card (H - S)" by (rule cHS)
    show "degree q \<le> 2 * f" and "degree G \<le> 2 * f" by (rule dq, rule dG)
    fix i assume i: "i \<in> H - S"
    show "poly q (pt i) = poly G (pt i)" using agq evalG[OF i] i by simp
  qed
  show "q = asm_blind_poly f BP c + (\<Sum>m\<in>UNIV. smult (\<gamma>s c m) (P m * P m - [:y m:]))"
    if "degree q \<le> 2 * f" "\<forall>i\<in>H - S. c3_asm_post f pt w ix_x ix_b y \<gamma>s c i = poly q (pt i)" for q
    using uniqG[OF that] unfolding G_def .
  from pass_sq obtain q where dq: "degree q \<le> 2 * f" and q0: "poly q 0 = 0"
    and agq: "\<forall>i\<in>H - S. c3_asm_post f pt w ix_x ix_b y \<gamma>s c i = poly q (pt i)"
    by (auto simp add: deg0_on_def)
  have "G = q" using uniqG[OF dq agq] by simp
  then have "poly G 0 = 0" using q0 by simp
  then show "(\<Sum>m\<in>UNIV. \<gamma>s c m * (poly (P m) 0 * poly (P m) 0 - y m)) = 0"
    by (simp add: G_def poly_asm_blind_poly_0 poly_sum)
qed

text \<open>
  Bad predicate on \<open>H - S\<close>: either some family-0 row is off degree \<open>f\<close> on \<open>H - S\<close>, or some
  bit-candidate polynomial held on \<open>H - S\<close> fails \<open>p(0)^2 = y_m\<close>.
\<close>

definition unpacked_bad_on :: "nat \<Rightarrow> 'i set \<Rightarrow> ('i \<Rightarrow> 'f::field) \<Rightarrow> ('b \<Rightarrow> 'i \<Rightarrow> 'f)
    \<Rightarrow> ('m \<Rightarrow> 'b) \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> bool" where
  "unpacked_bad_on f D pt w ix_x y \<longleftrightarrow>
     (\<exists>b0. w b0 \<notin> deg_on f D pt)
     \<or> (\<exists>m0 p. degree p \<le> f \<and> (\<forall>i\<in>D. w (ix_x m0) i = poly p (pt i)) \<and> y m0 \<noteq> poly p 0 * poly p 0)"

theorem assembled_blind_late_sound_of_c1:
  fixes \<mu> :: "(('k::finite \<Rightarrow> 'b::finite \<Rightarrow> 'f::{field,finite}) \<times> ('k \<Rightarrow> 'm::finite \<Rightarrow> 'f)) spmf"
    and pt :: "'i \<Rightarrow> 'f" and w0 :: "'k \<Rightarrow> 'i \<Rightarrow> 'f" and w :: "'b \<Rightarrow> 'i \<Rightarrow> 'f"
    and ix_x :: "'m \<Rightarrow> 'b" and ix_b :: "nat \<Rightarrow> 'k \<Rightarrow> 'b" and y :: "'m \<Rightarrow> 'f"
  assumes snd_unif: "map_spmf snd \<mu> = spmf_of_set UNIV"
    and finH: "finite H" and inj: "inj_on pt H"
    and room_deg: "2 * e + f + 1 \<le> card H" and room_sq: "2 * f + 1 + e \<le> card H"
  shows "measure (measure_spmf \<mu>)
           {(\<gamma>1, \<gamma>s). \<exists>S. S \<subseteq> H \<and> card S \<le> e
               \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt)
               \<and> (\<forall>c. c3_asm_post f pt w ix_x ix_b y \<gamma>s c \<in> deg0_on (2 * f) (H - S) pt)
               \<and> unpacked_bad_on f (H - S) pt w ix_x y}
       \<le> measure (measure_spmf (map_spmf fst \<mu>))
           {\<gamma>1. \<exists>S. S \<subseteq> H \<and> card S \<le> e
               \<and> (\<exists>b0. w b0 \<notin> deg_on f (H - S) pt)
               \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt)}
         + 1 / real (CARD('f) ^ CARD('k))"
proof -
  let ?E_deg = "{\<gamma>1 :: 'k \<Rightarrow> 'b \<Rightarrow> 'f. \<exists>S. S \<subseteq> H \<and> card S \<le> e
                   \<and> (\<exists>b0. w b0 \<notin> deg_on f (H - S) pt)
                   \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt)}"
  let ?Bad = "{(\<gamma>1, \<gamma>s). \<exists>S. S \<subseteq> H \<and> card S \<le> e
                 \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt)
                 \<and> (\<forall>c. c3_asm_post f pt w ix_x ix_b y \<gamma>s c \<in> deg0_on (2 * f) (H - S) pt)
                 \<and> unpacked_bad_on f (H - S) pt w ix_x y}"
  define P where "P m = decoded_poly f e H pt (w (ix_x m))" for m
  define \<delta> where "\<delta> m = poly (P m) 0 * poly (P m) 0 - y m" for m
  show ?thesis
  proof (cases "\<exists>m0. \<delta> m0 \<noteq> 0")
    case False
    then have all_eq: "y m = poly (P m) 0 * poly (P m) 0" for m by (simp add: \<delta>_def)
    have sub: "?Bad \<subseteq> {z. fst z \<in> ?E_deg}"
    proof
      fix z assume "z \<in> ?Bad"
      then obtain \<gamma>1 \<gamma>s S where z: "z = (\<gamma>1, \<gamma>s)" and S: "S \<subseteq> H" "card S \<le> e"
        and c1: "\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt"
        and bad: "unpacked_bad_on f (H - S) pt w ix_x y" by auto
      have "\<exists>b0. w b0 \<notin> deg_on f (H - S) pt"
      proof (rule ccontr)
        assume "\<not> (\<exists>b0. w b0 \<notin> deg_on f (H - S) pt)"
        then have all_deg: "\<forall>b. w b \<in> deg_on f (H - S) pt" by blast
        with bad obtain m0 p where p: "degree p \<le> f" "\<forall>i\<in>H - S. w (ix_x m0) i = poly p (pt i)"
          and ne: "y m0 \<noteq> poly p 0 * poly p 0"
          by (auto simp add: unpacked_bad_on_def)
        have "P m0 = p" unfolding P_def
          by (rule decoded_poly_unique[OF finH inj room_deg S p(1)]) (use p(2) in simp)
        with ne all_eq[of m0] show False by simp
      qed
      then have "\<gamma>1 \<in> ?E_deg" using S c1 by blast
      then show "z \<in> {z. fst z \<in> ?E_deg}" using z by simp
    qed
    have p1: "fst -` ?E_deg = {z :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) \<times> ('k \<Rightarrow> 'm \<Rightarrow> 'f). fst z \<in> ?E_deg}" by auto
    have "measure (measure_spmf \<mu>) ?Bad \<le> measure (measure_spmf \<mu>) {z. fst z \<in> ?E_deg}"
      by (rule measure_spmf.finite_measure_mono[OF sub]) simp
    also have "\<dots> = measure (measure_spmf (map_spmf fst \<mu>)) ?E_deg"
      by (simp only: measure_map_spmf p1)
    also have "\<dots> \<le> measure (measure_spmf (map_spmf fst \<mu>)) ?E_deg + 1 / real (CARD('f) ^ CARD('k))"
      by simp
    finally show ?thesis .
  next
    case True
    then obtain m0 where m0: "\<delta> m0 \<noteq> 0" ..
    let ?E_sq = "{\<gamma>s :: 'k \<Rightarrow> 'm \<Rightarrow> 'f. \<forall>c. (\<Sum>m\<in>UNIV. \<gamma>s c m * \<delta> m) = 0}"
    have sub: "?Bad \<subseteq> {z. fst z \<in> ?E_deg} \<union> {z. snd z \<in> ?E_sq}"
    proof
      fix z assume "z \<in> ?Bad"
      then obtain \<gamma>1 \<gamma>s S where z: "z = (\<gamma>1, \<gamma>s)" and S: "S \<subseteq> H" "card S \<le> e"
        and c1: "\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt"
        and c3: "\<forall>c. c3_asm_post f pt w ix_x ix_b y \<gamma>s c \<in> deg0_on (2 * f) (H - S) pt"
        and bad: "unpacked_bad_on f (H - S) pt w ix_x y" by auto
      show "z \<in> {z. fst z \<in> ?E_deg} \<union> {z. snd z \<in> ?E_sq}"
      proof (cases "\<exists>b0. w b0 \<notin> deg_on f (H - S) pt")
        case True
        then have "\<gamma>1 \<in> ?E_deg" using S c1 by blast
        then show ?thesis using z by simp
      next
        case False
        then have all_deg: "w b \<in> deg_on f (H - S) pt" for b by blast
        have xd: "w (ix_x m) \<in> deg_on f (H - S) pt" for m by (rule all_deg)
        have bd: "w (ix_b l c) \<in> deg_on f (H - S) pt" if "l < f" for l c by (rule all_deg)
        have "(\<Sum>m\<in>UNIV. \<gamma>s c m * \<delta> m) = 0" for c
        proof -
          have c3c: "c3_asm_post f pt w ix_x ix_b y \<gamma>s c \<in> deg0_on (2 * f) (H - S) pt"
            using c3 by blast
          show ?thesis
            unfolding \<delta>_def P_def
            by (rule assembled_blind_poly_fixed(3)[where pt = pt and w = w and ix_x = ix_x
                  and ix_b = ix_b and y = y and \<gamma>s = \<gamma>s and f = f and e = e and H = H and S = S and c = c,
                  OF finH inj room_deg room_sq S xd bd[of _ c] c3c])
        qed
        with z show ?thesis by simp
      qed
    qed
    have sq_bnd: "measure (measure_spmf (map_spmf snd \<mu>)) ?E_sq \<le> 1 / real (CARD('f) ^ CARD('k))"
      unfolding snd_unif
      using linear_test_sound[where e = \<delta> and ?b0.0 = m0 and eb = "\<lambda>_ :: 'k. 0", OF m0] by simp
    have "measure (measure_spmf \<mu>) ?Bad
        \<le> measure (measure_spmf (map_spmf fst \<mu>)) ?E_deg + measure (measure_spmf (map_spmf snd \<mu>)) ?E_sq"
      by (rule measure_map_fst_Un_le[OF sub])
    also have "\<dots> \<le> measure (measure_spmf (map_spmf fst \<mu>)) ?E_deg + 1 / real (CARD('f) ^ CARD('k))"
      using sq_bnd by linarith
    finally show ?thesis .
  qed
qed

theorem (in ext_basis) assembled_blind_late_sound:
  fixes \<mu> :: "(('k \<Rightarrow> 'b::finite \<Rightarrow> 'f) \<times> ('k \<Rightarrow> 'm::finite \<Rightarrow> 'f)) spmf"
    and X :: "'b \<Rightarrow> 'f poly" and B :: "'k \<Rightarrow> 'f poly"
    and err :: "'b \<Rightarrow> 'i \<Rightarrow> 'f" and eb :: "'i \<Rightarrow> 'k \<Rightarrow> 'f" and pt :: "'i \<Rightarrow> 'f"
    and ix_x :: "'m \<Rightarrow> 'b" and ix_b :: "nat \<Rightarrow> 'k \<Rightarrow> 'b" and y :: "'m \<Rightarrow> 'f"
  assumes fst_unif: "map_spmf fst \<mu> = spmf_of_set UNIV"
    and snd_unif: "map_spmf snd \<mu> = spmf_of_set UNIV"
    and finH: "finite H" and inj: "inj_on pt H"
    and room_deg: "2 * e + f + 1 \<le> card H" and room_sq: "2 * f + 1 + e \<le> card H"
  defines "w \<equiv> \<lambda>b i. poly (X b) (pt i) + err b i"
    and "w0 \<equiv> \<lambda>c i. poly (B c) (pt i) + eb i c"
  shows "measure (measure_spmf \<mu>)
           {(\<gamma>1, \<gamma>s). \<exists>S. S \<subseteq> H \<and> card S \<le> e
               \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt)
               \<and> (\<forall>c. c3_asm_post f pt w ix_x ix_b y \<gamma>s c \<in> deg0_on (2 * f) (H - S) pt)
               \<and> unpacked_bad_on f (H - S) pt w ix_x y}
       \<le> real (CARD('b) * ((2 * e + f + 1) * e + 1) + e + 1) / real (CARD('f) ^ CARD('k))"
proof -
  let ?Q = "real (CARD('f) ^ CARD('k))"
  have b1: "measure (measure_spmf \<mu>)
              {(\<gamma>1, \<gamma>s). \<exists>S. S \<subseteq> H \<and> card S \<le> e
                  \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt)
                  \<and> (\<forall>c. c3_asm_post f pt w ix_x ix_b y \<gamma>s c \<in> deg0_on (2 * f) (H - S) pt)
                  \<and> unpacked_bad_on f (H - S) pt w ix_x y}
          \<le> measure (measure_spmf (map_spmf fst \<mu>))
              {\<gamma>1. \<exists>S. S \<subseteq> H \<and> card S \<le> e
                  \<and> (\<exists>b0. w b0 \<notin> deg_on f (H - S) pt)
                  \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt)}
            + 1 / ?Q"
    by (rule assembled_blind_late_sound_of_c1[OF snd_unif finH inj room_deg room_sq])
  have b2: "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
              {\<gamma>1. \<exists>S. S \<subseteq> H \<and> card S \<le> e
                  \<and> (\<exists>b0. w b0 \<notin> deg_on f (H - S) pt)
                  \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt)}
          \<le> real (CARD('b) * ((2 * e + f + 1) * e + 1) + e) / ?Q"
    unfolding w_def w0_def c1_post_def
    by (rule c1_error_caught_late[OF finH inj room_deg])
  from b1 b2 show ?thesis
    unfolding fst_unif by (simp add: add_divide_distrib)
qed

theorem assembled_blind_late_sound_3329:
  fixes \<mu> :: "(('k::finite \<Rightarrow> 'b::finite \<Rightarrow> gf3329) \<times> ('k \<Rightarrow> 'm::finite \<Rightarrow> gf3329)) spmf"
    and X :: "'b \<Rightarrow> gf3329 poly" and B :: "'k \<Rightarrow> gf3329 poly"
    and err :: "'b \<Rightarrow> 'i \<Rightarrow> gf3329" and eb :: "'i \<Rightarrow> 'k \<Rightarrow> gf3329" and pt :: "'i \<Rightarrow> gf3329"
    and ix_x :: "'m \<Rightarrow> 'b" and ix_b :: "nat \<Rightarrow> 'k \<Rightarrow> 'b" and y :: "'m \<Rightarrow> gf3329"
  assumes K: "CARD('k) = 13"
    and fst_unif: "map_spmf fst \<mu> = spmf_of_set UNIV"
    and snd_unif: "map_spmf snd \<mu> = spmf_of_set UNIV"
    and finH: "finite H" and inj: "inj_on pt H"
    and room_deg: "2 * e + f + 1 \<le> card H" and room_sq: "2 * f + 1 + e \<le> card H"
  defines "w \<equiv> \<lambda>b i. poly (X b) (pt i) + err b i"
    and "w0 \<equiv> \<lambda>c i. poly (B c) (pt i) + eb i c"
  shows "measure (measure_spmf \<mu>)
           {(\<gamma>1, \<gamma>s). \<exists>S. S \<subseteq> H \<and> card S \<le> e
               \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt)
               \<and> (\<forall>c. c3_asm_post f pt w ix_x ix_b y \<gamma>s c \<in> deg0_on (2 * f) (H - S) pt)
               \<and> unpacked_bad_on f (H - S) pt w ix_x y}
       \<le> real (CARD('b) * ((2 * e + f + 1) * e + 1) + e + 1) / 3329 ^ 13"
proof -
  obtain ix :: "'k \<Rightarrow> nat" where ix0: "bij_betw ix (UNIV :: 'k set) {0..<CARD('k)}"
    using ex_bij_betw_finite_nat[of "UNIV :: 'k set"] by auto
  have ix: "bij_betw ix UNIV {..<13}" using ix0 K by (simp add: atLeast0LessThan)
  interpret E: ext_basis "\<lambda>x. abs13 [:x:]" "\<lambda>c. abs13 (monom 1 (ix c))" by (rule gf13_basis[OF ix])
  have "measure (measure_spmf \<mu>)
          {(\<gamma>1, \<gamma>s). \<exists>S. S \<subseteq> H \<and> card S \<le> e
              \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt)
              \<and> (\<forall>c. c3_asm_post f pt w ix_x ix_b y \<gamma>s c \<in> deg0_on (2 * f) (H - S) pt)
              \<and> unpacked_bad_on f (H - S) pt w ix_x y}
      \<le> real (CARD('b) * ((2 * e + f + 1) * e + 1) + e + 1) / real (CARD(gf3329) ^ CARD('k))"
    unfolding w_def w0_def
    by (rule E.assembled_blind_late_sound[OF fst_unif snd_unif finH inj room_deg room_sq])
  then show ?thesis by (simp add: card_gf3329 K)
qed

text \<open>
  All-or-abort over all \<open>n\<close> validators (\<open>deg_evals\<close> and \<open>deg_evals0\<close>): whatever the corrupted
  validators outside \<open>H - S\<close> post after reading the challenges and the honest posts, acceptance
  on all positions implies acceptance on \<open>H - S\<close>.
\<close>

corollary assembled_blind_all_posts_late_sound_3329:
  fixes \<mu> :: "(('k::finite \<Rightarrow> 'b::finite \<Rightarrow> gf3329) \<times> ('k \<Rightarrow> 'm::finite \<Rightarrow> gf3329)) spmf"
    and X :: "'b \<Rightarrow> gf3329 poly" and B :: "'k \<Rightarrow> gf3329 poly"
    and err :: "'b \<Rightarrow> 'i \<Rightarrow> gf3329" and eb :: "'i \<Rightarrow> 'k \<Rightarrow> gf3329" and pt :: "'i \<Rightarrow> gf3329"
    and ix_x :: "'m \<Rightarrow> 'b" and ix_b :: "nat \<Rightarrow> 'k \<Rightarrow> 'b" and y :: "'m \<Rightarrow> gf3329"
  assumes K: "CARD('k) = 13"
    and fst_unif: "map_spmf fst \<mu> = spmf_of_set UNIV"
    and snd_unif: "map_spmf snd \<mu> = spmf_of_set UNIV"
    and finH: "finite H" and inj: "inj_on pt H"
    and room_deg: "2 * e + f + 1 \<le> card H" and room_sq: "2 * f + 1 + e \<le> card H"
  defines "w \<equiv> \<lambda>b i. poly (X b) (pt i) + err b i"
    and "w0 \<equiv> \<lambda>c i. poly (B c) (pt i) + eb i c"
  shows "measure (measure_spmf \<mu>)
           {(\<gamma>1, \<gamma>s). \<exists>S u1 u3. S \<subseteq> H \<and> card S \<le> e
               \<and> (\<forall>c. u1 c \<in> deg_evals f pt \<and> (\<forall>i\<in>H - S. u1 c i = c1_post w0 w \<gamma>1 c i))
               \<and> (\<forall>c. u3 c \<in> deg_evals0 (2 * f) pt \<and> (\<forall>i\<in>H - S. u3 c i = c3_asm_post f pt w ix_x ix_b y \<gamma>s c i))
               \<and> unpacked_bad_on f (H - S) pt w ix_x y}
       \<le> real (CARD('b) * ((2 * e + f + 1) * e + 1) + e + 1) / 3329 ^ 13"
proof -
  let ?E1 = "{(\<gamma>1, \<gamma>s). \<exists>S u1 u3. S \<subseteq> H \<and> card S \<le> e
               \<and> (\<forall>c. u1 c \<in> deg_evals f pt \<and> (\<forall>i\<in>H - S. u1 c i = c1_post w0 w \<gamma>1 c i))
               \<and> (\<forall>c. u3 c \<in> deg_evals0 (2 * f) pt \<and> (\<forall>i\<in>H - S. u3 c i = c3_asm_post f pt w ix_x ix_b y \<gamma>s c i))
               \<and> unpacked_bad_on f (H - S) pt w ix_x y}"
  let ?E2 = "{(\<gamma>1, \<gamma>s). \<exists>S. S \<subseteq> H \<and> card S \<le> e
               \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt)
               \<and> (\<forall>c. c3_asm_post f pt w ix_x ix_b y \<gamma>s c \<in> deg0_on (2 * f) (H - S) pt)
               \<and> unpacked_bad_on f (H - S) pt w ix_x y}"
  have sub: "?E1 \<subseteq> ?E2"
  proof
    fix z assume "z \<in> ?E1"
    then obtain \<gamma>1 \<gamma>s S u1 u3 where z: "z = (\<gamma>1, \<gamma>s)" and S: "S \<subseteq> H" "card S \<le> e"
      and u1: "\<forall>c. u1 c \<in> deg_evals f pt \<and> (\<forall>i\<in>H - S. u1 c i = c1_post w0 w \<gamma>1 c i)"
      and u3: "\<forall>c. u3 c \<in> deg_evals0 (2 * f) pt \<and> (\<forall>i\<in>H - S. u3 c i = c3_asm_post f pt w ix_x ix_b y \<gamma>s c i)"
      and bad: "unpacked_bad_on f (H - S) pt w ix_x y" by auto
    have c1_ok: "c1_post w0 w \<gamma>1 c \<in> deg_on f (H - S) pt" for c
    proof (rule posts_pass_only_if_honest_pass[where u = "u1 c"])
      show "u1 c \<in> deg_evals f pt" using u1 by blast
      show "u1 c i = c1_post w0 w \<gamma>1 c i" if "i \<in> H - S" for i using u1 that by blast
    qed
    have c3_ok: "c3_asm_post f pt w ix_x ix_b y \<gamma>s c \<in> deg0_on (2 * f) (H - S) pt" for c
    proof (rule posts_pass_only_if_honest_pass0[where u = "u3 c"])
      show "u3 c \<in> deg_evals0 (2 * f) pt" using u3 by blast
      show "u3 c i = c3_asm_post f pt w ix_x ix_b y \<gamma>s c i" if "i \<in> H - S" for i using u3 that by blast
    qed
    show "z \<in> ?E2" using z S c1_ok c3_ok bad by auto
  qed
  have "measure (measure_spmf \<mu>) ?E1 \<le> measure (measure_spmf \<mu>) ?E2"
    by (rule measure_spmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> \<le> real (CARD('b) * ((2 * e + f + 1) * e + 1) + e + 1) / 3329 ^ 13"
    unfolding w_def w0_def
    by (rule assembled_blind_late_sound_3329[OF K fst_unif snd_unif finH inj room_deg room_sq])
  finally show ?thesis .
qed

lemma late_quorum_room: "a \<le> f \<Longrightarrow> 2 * f + 1 + (f - a) \<le> (3 * f + 1) - (a :: nat)"
  by simp

text \<open>
  Unpacked protocol numbers at \<open>n = 100, f = 33, a = 0, e = 33\<close>, session of 8 keys
  (\<open>late-soundness.out\<close>: \<open>R = 50043\<close> checked rows in family 0, assembled blind rows included):
  \<open>50043 * ((2 * 33 + 33 + 1) * 33 + 1) + 34 = 165,191,977 < 2^28\<close>, against \<open>3329^13 > 2^152\<close>,
  so per-attempt late-corruption error is strictly below \<open>2^-124\<close>.
\<close>

lemma unpacked_late_numbers_100:
  "50043 * ((2 * 33 + 33 + 1) * 33 + 1) + 33 + (1 :: nat) < 2 ^ 28"
  "real (50043 * ((2 * 33 + 33 + 1) * 33 + 1) + 33 + 1) / 3329 ^ 13 < (1 / 2) ^ 124"
  by (simp_all add: field_simps)

section \<open>Theorem 3: pre-coin check binding at arbitrary degree \<open>k \<le> 2f\<close>\<close>

text \<open>
  In the packed protocol (\<open>packed.rs\<close>, \<open>ligero.rs\<close>), every validator honest when \<open>Round::Commit\<close>
  closes (\<open>H_c \<subseteq> P\<close>) commits to its check witness before the coins are revealed. After seeing
  the coins \<open>\<gamma>\<close>, an adaptive adversary \<open>\<A> \<gamma>\<close> chooses a late corruption set \<open>S \<subseteq> H_c\<close>
  (\<open>card S \<le> e\<close>) and produces check posts \<open>post :: 'i \<Rightarrow> 'v option\<close> (\<open>None\<close> if missing or
  rejected by \<open>PrecoinBinding\<close>). Because \<open>packed::check_values\<close> is all-or-abort over \<open>P\<close>
  (\<open>\<forall>i\<in>P. post i \<noteq> None\<close>), unless \<open>post\<close> breaks pre-coin binding on some \<open>j \<in> H_c\<close>, the
  accepted check vector on \<open>H_c\<close> equals the pre-committed static vector \<open>u_true \<gamma>\<close> at every
  position of \<open>H_c\<close> — even on the late-corrupted set \<open>S\<close>!
\<close>

theorem precoin_bound_poly_check_late_sound:
  fixes \<mu> :: "'g spmf"
    and \<A> :: "'g \<Rightarrow> ('i set \<times> ('i \<Rightarrow> 'v option)) spmf"
    and u_true :: "'g \<Rightarrow> 'i \<Rightarrow> 'v"
    and Acc_P :: "'g \<Rightarrow> ('i \<Rightarrow> 'v) \<Rightarrow> bool"
    and Acc_Hc :: "'g \<Rightarrow> ('i \<Rightarrow> 'v) \<Rightarrow> bool"
  assumes Hc_sub: "H_c \<subseteq> P"
    and restrict_acc: "\<And>\<gamma> u v. \<gamma> \<in> set_spmf \<mu> \<Longrightarrow> Acc_P \<gamma> u \<Longrightarrow> (\<forall>j\<in>H_c. u j = v j) \<Longrightarrow> Acc_Hc \<gamma> v"
    and bind_sound:
      "measure (measure_spmf (\<mu> \<bind> (\<lambda>\<gamma>. map_spmf (Pair \<gamma>) (\<A> \<gamma>))))
         {(\<gamma>, (S, post)). S \<subseteq> H_c \<and> card S \<le> e \<and> (\<exists>j\<in>H_c. \<exists>v. post j = Some v \<and> v \<noteq> u_true \<gamma> j)}
       \<le> \<epsilon>_bind"
    and static_sound:
      "measure (measure_spmf \<mu>) {\<gamma>. Acc_Hc \<gamma> (u_true \<gamma>)} \<le> \<epsilon>_static"
  shows "measure (measure_spmf (\<mu> \<bind> (\<lambda>\<gamma>. map_spmf (Pair \<gamma>) (\<A> \<gamma>))))
           {(\<gamma>, (S, post)). S \<subseteq> H_c \<and> card S \<le> e \<and> (\<forall>i\<in>P. post i \<noteq> None)
               \<and> Acc_P \<gamma> (\<lambda>i. the (post i))}
       \<le> \<epsilon>_bind + \<epsilon>_static"
proof -
  let ?M = "\<mu> \<bind> (\<lambda>\<gamma>. map_spmf (Pair \<gamma>) (\<A> \<gamma>))"
  let ?Pass = "{(\<gamma>, (S, post)). S \<subseteq> H_c \<and> card S \<le> e \<and> (\<forall>i\<in>P. post i \<noteq> None)
                 \<and> Acc_P \<gamma> (\<lambda>i. the (post i))}"
  let ?Brk = "{(\<gamma>, (S, post)). S \<subseteq> H_c \<and> card S \<le> e \<and> (\<exists>j\<in>H_c. \<exists>v. post j = Some v \<and> v \<noteq> u_true \<gamma> j)}"
  let ?St = "{z :: 'g \<times> ('i set \<times> ('i \<Rightarrow> 'v option)). Acc_Hc (fst z) (u_true (fst z))}"
  have sub: "?Pass \<inter> set_spmf ?M \<subseteq> ?Brk \<union> ?St"
  proof
    fix z assume "z \<in> ?Pass \<inter> set_spmf ?M"
    then obtain \<gamma> S post where z: "z = (\<gamma>, (S, post))" and gm: "\<gamma> \<in> set_spmf \<mu>"
      and S: "S \<subseteq> H_c" "card S \<le> e" and all_some: "\<forall>i\<in>P. post i \<noteq> None"
      and accP: "Acc_P \<gamma> (\<lambda>i. the (post i))" by auto
    show "z \<in> ?Brk \<union> ?St"
    proof (cases "\<exists>j\<in>H_c. \<exists>v. post j = Some v \<and> v \<noteq> u_true \<gamma> j")
      case True
      then show ?thesis using z S by auto
    next
      case False
      have ag: "the (post j) = u_true \<gamma> j" if j: "j \<in> H_c" for j
      proof -
        from j Hc_sub all_some obtain v where "post j = Some v" by auto
        with False j show ?thesis by auto
      qed
      have "Acc_Hc \<gamma> (u_true \<gamma>)"
        by (rule restrict_acc[OF gm accP]) (use ag in simp)
      with z show ?thesis by simp
    qed
  qed
  have "measure (measure_spmf ?M) ?Pass = measure (measure_spmf ?M) (?Pass \<inter> set_spmf ?M)"
    by (rule measure_spmf_inter_set)
  also have "\<dots> \<le> measure (measure_spmf ?M) (?Brk \<union> ?St)"
    by (rule measure_spmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> \<le> measure (measure_spmf ?M) ?Brk + measure (measure_spmf ?M) ?St"
    by (rule measure_Un_le) simp_all
  also have "\<dots> \<le> \<epsilon>_bind + measure (measure_spmf \<mu>) {\<gamma>. Acc_Hc \<gamma> (u_true \<gamma>)}"
    using bind_sound bind_fst_bound[where p = \<mu> and F = \<A> and bad = "\<lambda>\<gamma>. Acc_Hc \<gamma> (u_true \<gamma>)"]
    by linarith
  also have "\<dots> \<le> \<epsilon>_bind + \<epsilon>_static" using static_sound by linarith
  finally show ?thesis .
qed

text \<open>
  Specialization to any linear degree-\<open>k\<close> check (\<open>deg_on k\<close>) over any finite field \<open>'f\<close> with
  \<open>CARD('k)\<close> challenge coordinates, at \<^emph>\<open>every\<close> degree \<open>k\<close> (no unique-decoding condition on \<open>k\<close>):
  covers all packed degrees \<open>D, D_s, D_c \<le> 2f\<close>.
\<close>

theorem precoin_bound_check_late_sound:
  fixes \<A> :: "('k::finite \<Rightarrow> 'b::finite \<Rightarrow> 'f::{field,finite}) \<Rightarrow> ('i set \<times> ('i \<Rightarrow> ('k \<Rightarrow> 'f) option)) spmf"
    and X :: "'b \<Rightarrow> 'f poly" and B :: "'k \<Rightarrow> 'f poly"
    and err :: "'b \<Rightarrow> 'i \<Rightarrow> 'f" and eb :: "'i \<Rightarrow> 'k \<Rightarrow> 'f" and pt :: "'i \<Rightarrow> 'f"
  assumes Hc_sub: "H_c \<subseteq> P"
    and dX: "\<And>b. degree (X b) \<le> k" and dB: "\<And>c. degree (B c) \<le> k"
    and bad_row: "(\<lambda>j. poly (X b0) (pt j) + err b0 j) \<notin> deg_on k H_c pt"
    and bind_sound:
      "measure (measure_spmf (spmf_of_set UNIV \<bind> (\<lambda>\<gamma>. map_spmf (Pair \<gamma>) (\<A> \<gamma>))))
         {(\<gamma>, (S, post)). S \<subseteq> H_c \<and> card S \<le> e
             \<and> (\<exists>j\<in>H_c. \<exists>v. post j = Some v
                 \<and> v \<noteq> (\<lambda>c. poly (B c) (pt j) + eb j c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt j) + err b j))))}
       \<le> \<epsilon>_bind"
  shows "measure (measure_spmf (spmf_of_set UNIV \<bind> (\<lambda>\<gamma>. map_spmf (Pair \<gamma>) (\<A> \<gamma>))))
           {(\<gamma>, (S, post)). S \<subseteq> H_c \<and> card S \<le> e \<and> (\<forall>i\<in>P. post i \<noteq> None)
               \<and> (\<forall>c. (\<lambda>i. the (post i) c) \<in> deg_on k P pt)}
       \<le> \<epsilon>_bind + 1 / real (CARD('f) ^ CARD('k))"
proof (rule precoin_bound_poly_check_late_sound[where H_c = H_c
      and u_true = "\<lambda>\<gamma> j c. poly (B c) (pt j) + eb j c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt j) + err b j))"
      and Acc_P = "\<lambda>_ u. \<forall>c. (\<lambda>i. u i c) \<in> deg_on k P pt"
      and Acc_Hc = "\<lambda>_ u. \<forall>c. (\<lambda>i. u i c) \<in> deg_on k H_c pt",
      OF Hc_sub _ bind_sound])
  fix \<gamma> :: "'k \<Rightarrow> 'b \<Rightarrow> 'f" and u v :: "'i \<Rightarrow> 'k \<Rightarrow> 'f"
  assume accP: "\<forall>c. (\<lambda>i. u i c) \<in> deg_on k P pt" and ag: "\<forall>j\<in>H_c. u j = v j"
  show "\<forall>c. (\<lambda>i. v i c) \<in> deg_on k H_c pt"
  proof
    fix c
    from accP have "(\<lambda>i. u i c) \<in> deg_on k H_c pt"
      using deg_on_mono[OF Hc_sub, of k pt] by blast
    then obtain p where "degree p \<le> k" "\<forall>j\<in>H_c. u j c = poly p (pt j)"
      by (auto simp add: deg_on_def)
    then show "(\<lambda>i. v i c) \<in> deg_on k H_c pt"
      using ag unfolding deg_on_def by auto
  qed
next
  have err_bad: "err b0 \<notin> deg_on k H_c pt"
  proof
    assume e_in: "err b0 \<in> deg_on k H_c pt"
    have x_in: "(\<lambda>j. poly (X b0) (pt j)) \<in> deg_on k H_c pt"
      unfolding deg_on_def using dX[of b0] by blast
    from deg_on_add[OF x_in e_in] bad_row show False by simp
  qed
  show "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
          {\<gamma>. \<forall>c. (\<lambda>i. poly (B c) (pt i) + eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) + err b i))) \<in> deg_on k H_c pt}
        \<le> 1 / real (CARD('f) ^ CARD('k))"
    by (rule c1_error_caught[where X = X and B = B and err = err and eb = eb
          and ?b0.0 = b0 and k = k and H = H_c and pt = pt, OF dX dB err_bad])
qed

corollary precoin_bound_check_late_sound_3329:
  fixes \<A> :: "('k::finite \<Rightarrow> 'b::finite \<Rightarrow> gf3329) \<Rightarrow> ('i set \<times> ('i \<Rightarrow> ('k \<Rightarrow> gf3329) option)) spmf"
    and X :: "'b \<Rightarrow> gf3329 poly" and B :: "'k \<Rightarrow> gf3329 poly"
    and err :: "'b \<Rightarrow> 'i \<Rightarrow> gf3329" and eb :: "'i \<Rightarrow> 'k \<Rightarrow> gf3329" and pt :: "'i \<Rightarrow> gf3329"
  assumes K: "CARD('k) = 13" and Hc_sub: "H_c \<subseteq> P"
    and dX: "\<And>b. degree (X b) \<le> k" and dB: "\<And>c. degree (B c) \<le> k"
    and bad_row: "(\<lambda>j. poly (X b0) (pt j) + err b0 j) \<notin> deg_on k H_c pt"
    and bind_sound:
      "measure (measure_spmf (spmf_of_set UNIV \<bind> (\<lambda>\<gamma>. map_spmf (Pair \<gamma>) (\<A> \<gamma>))))
         {(\<gamma>, (S, post)). S \<subseteq> H_c \<and> card S \<le> e
             \<and> (\<exists>j\<in>H_c. \<exists>v. post j = Some v
                 \<and> v \<noteq> (\<lambda>c. poly (B c) (pt j) + eb j c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt j) + err b j))))}
       \<le> \<epsilon>_bind"
  shows "measure (measure_spmf (spmf_of_set UNIV \<bind> (\<lambda>\<gamma>. map_spmf (Pair \<gamma>) (\<A> \<gamma>))))
           {(\<gamma>, (S, post)). S \<subseteq> H_c \<and> card S \<le> e \<and> (\<forall>i\<in>P. post i \<noteq> None)
               \<and> (\<forall>c. (\<lambda>i. the (post i) c) \<in> deg_on k P pt)}
       \<le> \<epsilon>_bind + 1 / 3329 ^ 13"
  using precoin_bound_check_late_sound[OF Hc_sub dX dB bad_row bind_sound]
  by (simp add: card_gf3329 K)

text \<open>
  Per-validator \<open>\<delta>\<close>-binding union bound: if each \<open>j \<in> H_c\<close> breaks pre-coin binding with
  probability at most \<open>\<delta>\<close>, then \<open>\<epsilon>_bind \<le> |H_c| * \<delta>\<close>.
\<close>

lemma per_validator_binding_union:
  fixes \<nu> :: "('g \<times> ('i set \<times> ('i \<Rightarrow> 'v option))) spmf"
  assumes finHc: "finite H_c"
    and per_j: "\<And>j. j \<in> H_c \<Longrightarrow>
      measure (measure_spmf \<nu>)
        {(\<gamma>, (S, post)). S \<subseteq> H_c \<and> card S \<le> e \<and> (\<exists>v. post j = Some v \<and> v \<noteq> u_true \<gamma> j)} \<le> \<delta>"
  shows "measure (measure_spmf \<nu>)
           {(\<gamma>, (S, post)). S \<subseteq> H_c \<and> card S \<le> e \<and> (\<exists>j\<in>H_c. \<exists>v. post j = Some v \<and> v \<noteq> u_true \<gamma> j)}
       \<le> real (card H_c) * \<delta>"
proof -
  have eq: "{(\<gamma>, (S, post)). S \<subseteq> H_c \<and> card S \<le> e \<and> (\<exists>j\<in>H_c. \<exists>v. post j = Some v \<and> v \<noteq> u_true \<gamma> j)}
          = {z. \<exists>j\<in>H_c. case z of (\<gamma>, (S, post)) \<Rightarrow> S \<subseteq> H_c \<and> card S \<le> e \<and> (\<exists>v. post j = Some v \<and> v \<noteq> u_true \<gamma> j)}"
    by auto
  show ?thesis unfolding eq
    by (rule measure_family_bound[OF finHc]) (use per_j in \<open>simp add: split_def\<close>)
qed

section \<open>Honest-committer interleaved-RS column opening (\<open>ligero.rs\<close>)\<close>

lemma suc_times_choose_eq:
  "Suc t * (n choose Suc t) = (n - t) * (n choose t)"
proof (induction n arbitrary: t)
  case 0
  show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "t = 0")
    case True
    then show ?thesis by simp
  next
    case False
    then obtain k where tk: "t = Suc k" by (cases t) auto
    show ?thesis
    proof (cases "Suc k \<le> n")
      case True
      have lhs: "Suc (Suc k) * (Suc n choose Suc (Suc k))
               = Suc (Suc k) * (n choose Suc k) + Suc (Suc k) * (n choose Suc (Suc k))"
        by (simp add: algebra_simps)
      also have "Suc (Suc k) * (n choose Suc (Suc k)) = (n - Suc k) * (n choose Suc k)"
        by (rule Suc.IH)
      also have "Suc (Suc k) * (n choose Suc k) + (n - Suc k) * (n choose Suc k)
               = (Suc (Suc k) + (n - Suc k)) * (n choose Suc k)"
        by (simp add: algebra_simps)
      also have "Suc (Suc k) + (n - Suc k) = Suc n" using True by linarith
      finally have l: "Suc (Suc k) * (Suc n choose Suc (Suc k)) = Suc n * (n choose Suc k)" .
      have rhs: "(Suc n - Suc k) * (Suc n choose Suc k)
               = (n - k) * (n choose k) + (n - k) * (n choose Suc k)"
        by (simp add: algebra_simps)
      also have "(n - k) * (n choose k) = Suc k * (n choose Suc k)"
        by (rule Suc.IH[symmetric])
      also have "Suc k * (n choose Suc k) + (n - k) * (n choose Suc k)
               = (Suc k + (n - k)) * (n choose Suc k)"
        by (simp add: algebra_simps)
      also have "Suc k + (n - k) = Suc n" using True by linarith
      finally show ?thesis using l unfolding tk by simp
    next
      case False
      then consider "n = k" | "n < k" by linarith
      then show ?thesis
      proof cases
        case 1
        have "Suc k < Suc (Suc k)" by simp
        then show ?thesis unfolding 1 tk by (simp add: binomial_eq_0)
      next
        case 2
        then have "Suc n < Suc k" and "n < Suc k" and "Suc n < Suc (Suc k)" by linarith+
        then show ?thesis unfolding tk by (simp add: binomial_eq_0)
      qed
    qed
  qed
qed

lemma choose_ratio_le_pow:
  assumes ab: "a \<le> (b :: nat)"
  shows "(a choose t) * b ^ t \<le> (b choose t) * a ^ t"
proof (induction t)
  case 0
  show ?case by simp
next
  case (Suc t)
  show ?case
  proof (cases "Suc t \<le> a")
    case False
    then have "a < Suc t" by linarith
    then show ?thesis by (simp add: binomial_eq_0)
  next
    case True
    then have ta: "t < a" and tb: "t < b" using ab by linarith+
    have factor: "(a - t) * b \<le> (b - t) * a"
    proof -
      have "(a - t) * b + t * b = (a - t + t) * b" by (simp add: algebra_simps)
      also have "\<dots> = a * b" using ta by simp
      finally have e1: "(a - t) * b + t * b = a * b" .
      have "(b - t) * a + t * a = (b - t + t) * a" by (simp add: algebra_simps)
      also have "\<dots> = a * b" using tb by (simp add: mult.commute)
      finally have e2: "(b - t) * a + t * a = a * b" .
      have "t * a \<le> t * b" using ab by simp
      with e1 e2 show ?thesis by linarith
    qed
    have "Suc t * ((a choose Suc t) * b ^ Suc t) = (Suc t * (a choose Suc t)) * b * b ^ t"
      by (simp add: algebra_simps)
    also have "\<dots> = ((a - t) * b) * ((a choose t) * b ^ t)"
      by (simp only: suc_times_choose_eq) (simp add: algebra_simps)
    also have "\<dots> \<le> ((b - t) * a) * ((b choose t) * a ^ t)"
      by (rule mult_mono[OF factor Suc.IH]) simp_all
    also have "\<dots> = (Suc t * (b choose Suc t)) * a * a ^ t"
      by (simp only: suc_times_choose_eq) (simp add: algebra_simps)
    also have "\<dots> = Suc t * ((b choose Suc t) * a ^ Suc t)"
      by (simp add: algebra_simps)
    finally have "Suc t * ((a choose Suc t) * b ^ Suc t) \<le> Suc t * ((b choose Suc t) * a ^ Suc t)" .
    then show ?thesis by (simp only: mult_le_cancel1 zero_less_Suc)
  qed
qed

text \<open>
  \<open>ligero.rs\<close> opens \<open>t = T_COLS = 39\<close> distinct columns drawn uniformly without replacement from
  \<open>Cols\<close> (\<open>card Cols = N_COLS = 3072\<close>). For an honest committer, the committed columns lie on
  \<open>q_true\<close> of degree at most \<open>d = Q_LEN - 1 = 293\<close>. Any \<open>q' \<noteq> q_true\<close> of degree at most \<open>d\<close>
  agrees with \<open>q_true\<close> on at most \<open>d\<close> columns, so a uniform \<open>t\<close>-subset of \<open>Cols\<close> misses the
  disagreement with probability at most \<open>(d choose t) / (N choose t) \<le> (d / N)^t\<close>.
\<close>

theorem ligero_honest_committer_subset_sound:
  fixes q_true q' :: "'f::field poly"
  assumes finC: "finite Cols" and tC: "t \<le> card Cols" and C0: "0 < card Cols"
    and dt: "degree q_true \<le> d" and dq: "degree q' \<le> d" and ne: "q' \<noteq> q_true"
  shows "measure (measure_spmf (spmf_of_set {I. I \<subseteq> Cols \<and> card I = t}))
           {I. \<forall>x\<in>I. poly q' x = poly q_true x}
       \<le> (real d / real (card Cols)) ^ t"
proof -
  let ?Subs = "{I. I \<subseteq> Cols \<and> card I = t}"
  define A where "A = {x \<in> Cols. poly q' x = poly q_true x}"
  have finA: "finite A" using finC by (auto simp add: A_def)
  have subA: "A \<subseteq> Cols" by (auto simp add: A_def)
  have cA_C: "card A \<le> card Cols" by (rule card_mono[OF finC subA])
  have nz: "q' - q_true \<noteq> 0" using ne by simp
  have "A \<subseteq> {x. poly (q' - q_true) x = 0}" by (auto simp add: A_def)
  then have "card A \<le> card {x. poly (q' - q_true) x = 0}"
    by (rule card_mono[OF poly_roots_finite[OF nz]])
  also have "\<dots> \<le> degree (q' - q_true)" by (rule poly_roots_degree[OF nz])
  also have "\<dots> \<le> d" using dq dt by (rule degree_diff_le)
  finally have cA_d: "card A \<le> d" .
  have finSubs: "finite ?Subs" using finC by simp
  have cSubs: "card ?Subs = card Cols choose t" by (rule n_subsets[OF finC])
  have cSubs0: "0 < card ?Subs" using cSubs tC by (simp add: zero_less_binomial_iff)
  have hit_eq1: "{I. \<forall>x\<in>I. poly q' x = poly q_true x} \<inter> ?Subs = {I. I \<subseteq> A \<and> card I = t}"
    by (auto simp add: A_def)
  have hit_eq2: "?Subs \<inter> {I. \<forall>x\<in>I. poly q' x = poly q_true x} = {I. I \<subseteq> A \<and> card I = t}"
    by (auto simp add: A_def)
  have cHit: "card {I. I \<subseteq> A \<and> card I = t} = card A choose t" by (rule n_subsets[OF finA])
  have nat_ineq: "(card A choose t) * card Cols ^ t \<le> (card Cols choose t) * card A ^ t"
    by (rule choose_ratio_le_pow[OF cA_C])
  have real_ineq: "real (card A choose t) * (real (card Cols)) ^ t \<le> real (card Cols choose t) * (real (card A)) ^ t"
    using nat_ineq by (metis of_nat_le_iff of_nat_mult of_nat_power)
  have "measure (measure_spmf (spmf_of_set ?Subs)) {I. \<forall>x\<in>I. poly q' x = poly q_true x}
      = real (card ({I. \<forall>x\<in>I. poly q' x = poly q_true x} \<inter> ?Subs)) / real (card ?Subs)"
    by (simp add: measure_spmf_of_set hit_eq1 hit_eq2)
  also have "\<dots> = real (card A choose t) / real (card Cols choose t)"
    by (simp only: hit_eq1 cHit cSubs)
  also have "\<dots> \<le> (real (card A) / real (card Cols)) ^ t"
    using real_ineq cSubs0 C0 unfolding cSubs by (simp add: field_simps)
  also have "\<dots> \<le> (real d / real (card Cols)) ^ t"
    by (rule power_mono) (use cA_d C0 in \<open>simp_all add: divide_right_mono\<close>)
  finally show ?thesis .
qed

lemma ligero_numbers_3329:
  "(293 :: nat) ^ 39 * 2 ^ 132 < 3072 ^ 39"
  "((293 :: real) / 3072) ^ 39 < (1 / 2) ^ 132"
  by (simp_all add: field_simps)

section \<open>Two words to many rows (independent challenges in the Johnson regime)\<close>

text \<open>
  \<open>keygen-proofs.md\<close> Section 5: if for every pair of words \<open>(v, u)\<close> at most \<open>B\<close> scalars \<open>z\<close>
  allow \<open>v + z * u\<close> to lie in the code on some admissible subset \<open>A \<in> \<A>\<close> while \<open>v\<close> or \<open>u\<close>
  does not, then for \<open>M\<close> rows \<open>u!0, \<dots>, u!(M-1)\<close>, blind \<open>u0\<close>, and independent uniform challenges
  \<open>zs\<close> of length \<open>M\<close>, the probability that \<open>u0 + \<Sum>j<M. zs!j * u!j\<close> lies in the code on some
  \<open>A \<in> \<A>\<close> while some \<open>u!j\<close> does not is at most \<open>(M * B) / |K|\<close>.
\<close>

theorem two_words_to_many_rows:
  fixes code_on :: "'a set \<Rightarrow> ('i \<Rightarrow> 'K::{field,finite}) \<Rightarrow> bool"
    and \<A> :: "'a set set" and u0 :: "'i \<Rightarrow> 'K" and u :: "('i \<Rightarrow> 'K) list"
  assumes two_word: "\<And>v w.
    card {z :: 'K. \<exists>A\<in>\<A>. code_on A (\<lambda>i. v i + z * w i) \<and> (\<not> code_on A v \<or> \<not> code_on A w)} \<le> B"
  shows "measure (measure_spmf (iid (length u) (spmf_of_set (UNIV :: 'K set))))
           {zs. \<exists>A\<in>\<A>. code_on A (\<lambda>i. u0 i + (\<Sum>j<length u. zs ! j * (u ! j) i))
               \<and> (\<exists>j<length u. \<not> code_on A (u ! j))}
       \<le> real (length u * B) / real CARD('K)"
  using assms
proof (induction u rule: rev_induct)
  case Nil
  show ?case by (simp add: measure_spmf_return_spmf measure_return)
next
  case (snoc w us)
  let ?U = "spmf_of_set (UNIV :: 'K set)"
  let ?comb = "\<lambda>zs i. u0 i + (\<Sum>j<length us. zs ! j * (us ! j) i)"
  let ?Bad_prev = "{zs. \<exists>A\<in>\<A>. code_on A (?comb zs) \<and> (\<exists>j<length us. \<not> code_on A (us ! j))}"
  let ?Bad_cur = "{zs. \<exists>A\<in>\<A>. code_on A (\<lambda>i. u0 i + (\<Sum>j<length (us @ [w]). zs ! j * ((us @ [w]) ! j) i))
                      \<and> (\<exists>j<length (us @ [w]). \<not> code_on A ((us @ [w]) ! j))}"
  let ?pq = "pair_spmf (iid (length us) ?U) ?U"
  have iid_snoc: "iid (length (us @ [w])) ?U = map_spmf (\<lambda>p. fst p @ [snd p]) ?pq"
  proof -
    have step_iid: "iid (Suc n) ?U = map_spmf (\<lambda>p. fst p @ [snd p]) (pair_spmf (iid n ?U) ?U)" for n
    proof (induction n)
      case 0
      show ?case by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf)
    next
      case (Suc n)
      have "iid (Suc (Suc n)) ?U = ?U \<bind> (\<lambda>x. map_spmf ((#) x) (iid (Suc n) ?U))"
        by (simp add: map_spmf_conv_bind_spmf)
      also have "\<dots> = ?U \<bind> (\<lambda>x. map_spmf ((#) x) (map_spmf (\<lambda>p. fst p @ [snd p]) (pair_spmf (iid n ?U) ?U)))"
        by (simp only: Suc.IH)
      also have "\<dots> = map_spmf (\<lambda>p. fst p @ [snd p]) (pair_spmf (iid (Suc n) ?U) ?U)"
        by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
      finally show ?case .
    qed
    show ?thesis using step_iid[of "length us"] by simp
  qed
  define step_bad where "step_bad zs z \<longleftrightarrow>
    (\<exists>A\<in>\<A>. code_on A (\<lambda>i. ?comb zs i + z * w i) \<and> (\<not> code_on A (?comb zs) \<or> \<not> code_on A w))"
    for zs z
  have pre: "(\<lambda>p :: 'K list \<times> 'K. fst p @ [snd p]) -` ?Bad_cur \<inter> set_spmf ?pq
           \<subseteq> {p. fst p \<in> ?Bad_prev} \<union> {p. step_bad (fst p) (snd p)}"
  proof
    fix p assume "p \<in> (\<lambda>p. fst p @ [snd p]) -` ?Bad_cur \<inter> set_spmf ?pq"
    then obtain zs z A j where p: "p = (zs, z)" and lzs: "length zs = length us"
      and A: "A \<in> \<A>"
      and cA: "code_on A (\<lambda>i. u0 i + (\<Sum>k<length (us @ [w]). (zs @ [z]) ! k * ((us @ [w]) ! k) i))"
      and j: "j < length (us @ [w])" "\<not> code_on A ((us @ [w]) ! j)"
      by (auto simp add: set_pair_spmf dest: set_iid_length)
    have sum_eq: "(\<lambda>i. u0 i + (\<Sum>k<length (us @ [w]). (zs @ [z]) ! k * ((us @ [w]) ! k) i))
                = (\<lambda>i. ?comb zs i + z * w i)"
    proof (rule ext)
      fix i
      have "(\<Sum>k<Suc (length us). (zs @ [z]) ! k * ((us @ [w]) ! k) i)
          = (\<Sum>k<length us. zs ! k * (us ! k) i) + z * w i"
        using lzs by (simp add: nth_append)
      then show "u0 i + (\<Sum>k<length (us @ [w]). (zs @ [z]) ! k * ((us @ [w]) ! k) i)
               = ?comb zs i + z * w i" by (simp add: algebra_simps)
    qed
    have cA': "code_on A (\<lambda>i. ?comb zs i + z * w i)" using cA sum_eq by simp
    show "p \<in> {p. fst p \<in> ?Bad_prev} \<union> {p. step_bad (fst p) (snd p)}"
    proof (cases "code_on A (?comb zs) \<and> code_on A w")
      case False
      with A cA' p show ?thesis by (auto simp add: step_bad_def)
    next
      case True
      have jl: "j < length us" using True j by (cases "j = length us") simp_all
      with j(2) have "\<not> code_on A (us ! j)" by (simp add: nth_append)
      with jl A True p show ?thesis by auto
    qed
  qed
  have step_prob: "measure (measure_spmf ?U) {z. step_bad zs z} \<le> real B / real CARD('K)" for zs
  proof -
    have "card {z. step_bad zs z} \<le> B" unfolding step_bad_def by (rule snoc.prems)
    then have "real (card {z. step_bad zs z}) \<le> real B" by simp
    then show ?thesis by (simp add: measure_spmf_of_set divide_right_mono)
  qed
  have "measure (measure_spmf (iid (length (us @ [w])) ?U)) ?Bad_cur
      = measure (measure_spmf ?pq) ((\<lambda>p. fst p @ [snd p]) -` ?Bad_cur \<inter> set_spmf ?pq)"
    unfolding iid_snoc measure_map_spmf by (rule measure_spmf_inter_set)
  also have "\<dots> \<le> measure (measure_spmf ?pq) ({p. fst p \<in> ?Bad_prev} \<union> {p. step_bad (fst p) (snd p)})"
    by (rule measure_spmf.finite_measure_mono[OF pre]) simp
  also have "\<dots> \<le> measure (measure_spmf ?pq) {p. fst p \<in> ?Bad_prev}
                 + measure (measure_spmf ?pq) {p. step_bad (fst p) (snd p)}"
    by (rule measure_Un_le) simp_all
  also have "\<dots> \<le> measure (measure_spmf (iid (length us) ?U)) ?Bad_prev + real B / real CARD('K)"
  proof (rule add_mono)
    show "measure (measure_spmf ?pq) {p. fst p \<in> ?Bad_prev}
        \<le> measure (measure_spmf (iid (length us) ?U)) ?Bad_prev"
      using pair_fst_bound[where p = "iid (length us) ?U" and q = ?U and bad = "\<lambda>zs. zs \<in> ?Bad_prev"]
      by simp
    show "measure (measure_spmf ?pq) {p. step_bad (fst p) (snd p)} \<le> real B / real CARD('K)"
      by (rule pair_dep_bound[OF step_prob]) simp
  qed
  also have "\<dots> \<le> real (length us * B) / real CARD('K) + real B / real CARD('K)"
    using snoc.IH[OF snoc.prems] by linarith
  also have "\<dots> = real (length (us @ [w]) * B) / real CARD('K)"
    by (simp add: add_divide_distrib algebra_simps)
  finally show ?case .
qed

section \<open>Concrete instances over GF(3329)\<close>

text \<open>
  Instance of \<open>assembled_blind_late_sound_3329\<close> at \<open>n = 7, f = 2, e = 2\<close> (seven honest
  validators when the coin is revealed, up to two corrupted after the coin), with 13 challenge
  coordinates (\<open>gf_points 13\<close> / subtype of \<open>{..<13}\<close>), showing all hypotheses hold
  simultaneously without vacuity.
\<close>

typedef coord13 = "{..<13 :: nat}" by (rule exI[of _ 0]) simp

lemma card_coord13: "CARD(coord13) = 13"
  using type_definition.card[OF type_definition_coord13] by simp

instance coord13 :: finite
proof
  have eq: "(UNIV :: coord13 set) = Abs_coord13 ` {..<13}"
    using type_definition.Abs_image[OF type_definition_coord13, symmetric] .
  show "finite (UNIV :: coord13 set)" unfolding eq by simp
qed

lemma assembled_blind_instance_7:
  fixes X :: "coord13 \<Rightarrow> gf3329 poly" and B :: "coord13 \<Rightarrow> gf3329 poly"
    and err :: "coord13 \<Rightarrow> nat \<Rightarrow> gf3329" and eb :: "nat \<Rightarrow> coord13 \<Rightarrow> gf3329"
    and ix_x :: "unit \<Rightarrow> coord13" and ix_b :: "nat \<Rightarrow> coord13 \<Rightarrow> coord13"
    and y :: "unit \<Rightarrow> gf3329"
  defines "pt \<equiv> \<lambda>j. gf_points 7 ! j"
    and "\<mu> \<equiv> pair_spmf (spmf_of_set (UNIV :: (coord13 \<Rightarrow> coord13 \<Rightarrow> gf3329) set))
                       (spmf_of_set (UNIV :: (coord13 \<Rightarrow> unit \<Rightarrow> gf3329) set))"
    and "w \<equiv> \<lambda>b i. poly (X b) (gf_points 7 ! i) + err b i"
    and "w0 \<equiv> \<lambda>c i. poly (B c) (gf_points 7 ! i) + eb i c"
  shows "measure (measure_spmf \<mu>)
           {(\<gamma>1, \<gamma>s). \<exists>S. S \<subseteq> {..<7} \<and> card S \<le> 2
               \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on 2 ({..<7} - S) pt)
               \<and> (\<forall>c. c3_asm_post 2 pt w ix_x ix_b y \<gamma>s c \<in> deg0_on 4 ({..<7} - S) pt)
               \<and> unpacked_bad_on 2 ({..<7} - S) pt w ix_x y}
       \<le> 198 / 3329 ^ 13"
proof -
  have d7: "distinct (gf_points 7)" and l7: "length (gf_points 7) = 7"
    using gf_points[of 7] by simp_all
  have inj: "inj_on pt {..<7}"
    unfolding pt_def using d7 l7 by (auto simp add: inj_on_def nth_eq_iff_index_eq)
  have u1: "map_spmf fst \<mu> = spmf_of_set UNIV"
    and u2: "map_spmf snd \<mu> = spmf_of_set UNIV"
    unfolding \<mu>_def by (simp_all add: map_fst_pair_lossless map_snd_pair_lossless lossless_spmf_of_set)
  have "measure (measure_spmf \<mu>)
          {(\<gamma>1, \<gamma>s). \<exists>S. S \<subseteq> {..<7} \<and> card S \<le> 2
              \<and> (\<forall>c. c1_post w0 w \<gamma>1 c \<in> deg_on 2 ({..<7} - S) pt)
              \<and> (\<forall>c. c3_asm_post 2 pt w ix_x ix_b y \<gamma>s c \<in> deg0_on (2 * 2) ({..<7} - S) pt)
              \<and> unpacked_bad_on 2 ({..<7} - S) pt w ix_x y}
      \<le> real (CARD(coord13) * ((2 * 2 + 2 + 1) * 2 + 1) + 2 + 1) / 3329 ^ 13"
    unfolding w_def w0_def pt_def[symmetric]
    by (rule assembled_blind_late_sound_3329[OF card_coord13 u1 u2 _ inj]) simp_all
  then show ?thesis by (simp add: card_coord13)
qed

text \<open>
  Instance of \<open>precoin_bound_check_late_sound_3329\<close> at \<open>n = 10, f = 3, D_c = 5\<close>
  (matching \<open>late_corruption_cannot_forge_bound_packed_checks_and_overhead_measured\<close> in
  \<open>tests_packed.rs\<close>, where \<open>D_c = 5\<close> is above unique decoding for \<open>e = 2\<close> late corruptions on
  \<open>H_c = {1..<10}\<close>): dealer 0 put an off-degree error at member 1, while \<open>H_c\<close> committed
  honestly before the coin.
\<close>

lemma precoin_bound_instance_dc5:
  fixes \<A> :: "(coord13 \<Rightarrow> unit \<Rightarrow> gf3329) \<Rightarrow> (nat set \<times> (nat \<Rightarrow> (coord13 \<Rightarrow> gf3329) option)) spmf"
  defines "pt \<equiv> \<lambda>j. gf_points 10 ! j"
    and "err \<equiv> \<lambda>(_ :: unit) (j :: nat). if j = 1 then (17 :: gf3329) else 0"
  assumes bind_sound:
    "measure (measure_spmf (spmf_of_set UNIV \<bind> (\<lambda>\<gamma>. map_spmf (Pair \<gamma>) (\<A> \<gamma>))))
       {(\<gamma>, (S, post)). S \<subseteq> {1..<10} \<and> card S \<le> 2
           \<and> (\<exists>j\<in>{1..<10}. \<exists>v. post j = Some v \<and> v \<noteq> (\<lambda>c. \<gamma> c () * err () j))}
     \<le> \<epsilon>_bind"
  shows "measure (measure_spmf (spmf_of_set UNIV \<bind> (\<lambda>\<gamma>. map_spmf (Pair \<gamma>) (\<A> \<gamma>))))
           {(\<gamma>, (S, post)). S \<subseteq> {1..<10} \<and> card S \<le> 2 \<and> (\<forall>i\<in>{..<10}. post i \<noteq> None)
               \<and> (\<forall>c. (\<lambda>i. the (post i) c) \<in> deg_on 5 {..<10} pt)}
       \<le> \<epsilon>_bind + 1 / 3329 ^ 13"
proof -
  have d10: "distinct (gf_points 10)" and l10: "length (gf_points 10) = 10"
    using gf_points[of 10] by simp_all
  have inj: "inj_on pt {1..<10}"
    unfolding pt_def using d10 l10 by (auto simp add: inj_on_def nth_eq_iff_index_eq)
  have nz17: "(17 :: gf3329) \<noteq> 0"
    by (simp add: gf_eq_iff rep_gf_numeral zero_gf3329.rep_eq)
  have bad_row: "(\<lambda>j. poly (0 :: gf3329 poly) (pt j) + err () j) \<notin> deg_on 5 {1..<10} pt"
  proof
    assume "(\<lambda>j. poly (0 :: gf3329 poly) (pt j) + err () j) \<in> deg_on 5 {1..<10} pt"
    then obtain p where dp: "degree p \<le> 5" and ag: "\<And>j. j \<in> {1..<10} \<Longrightarrow> err () j = poly p (pt j)"
      by (auto simp add: deg_on_def)
    have "p = 0"
    proof (rule poly_eq_on[where H = "{2..<10}" and pt = pt and k = 5])
      show "finite {2..<10 :: nat}" by simp
      show "inj_on pt {2..<10}" using inj by (rule inj_on_subset) auto
      show "5 < card {2..<10 :: nat}" by simp
      show "degree p \<le> 5" and "degree (0 :: gf3329 poly) \<le> 5" using dp by simp_all
      fix j assume "j \<in> {2..<10 :: nat}"
      then show "poly p (pt j) = poly 0 (pt j)" using ag[of j] by (simp add: err_def)
    qed
    with ag[of 1] nz17 show False by (simp add: err_def)
  qed
  have bnd:
    "measure (measure_spmf (spmf_of_set UNIV \<bind> (\<lambda>\<gamma>. map_spmf (Pair \<gamma>) (\<A> \<gamma>))))
       {(\<gamma>, (S, post)). S \<subseteq> {1..<10} \<and> card S \<le> 2
           \<and> (\<exists>j\<in>{1..<10}. \<exists>v. post j = Some v
               \<and> v \<noteq> (\<lambda>c. poly 0 (pt j) + 0 + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly 0 (pt j) + err b j))))}
     \<le> \<epsilon>_bind"
    using bind_sound by (simp add: UNIV_unit)
  show ?thesis
    by (rule precoin_bound_check_late_sound_3329[where X = "\<lambda>_. 0" and B = "\<lambda>_. 0" and eb = "\<lambda>_ _. 0",
          OF card_coord13 _ _ _ bad_row bnd]) auto
qed

end
