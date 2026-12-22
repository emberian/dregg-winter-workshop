theory GF3329
  imports Shamir Sqrt_Bits_3329
begin

text \<open>The field GF(3329) as a type: residues 0..3328 with arithmetic modulo 3329.\<close>

typedef gf3329 = "{0..<3329::int}" morphisms rep_gf abs_gf by auto

setup_lifting type_definition_gf3329

instantiation gf3329 :: comm_ring_1
begin
lift_definition zero_gf3329 :: gf3329 is 0 by simp
lift_definition one_gf3329 :: gf3329 is 1 by simp
lift_definition plus_gf3329 :: "gf3329 \<Rightarrow> gf3329 \<Rightarrow> gf3329" is "\<lambda>x y. (x + y) mod 3329" by simp
lift_definition uminus_gf3329 :: "gf3329 \<Rightarrow> gf3329" is "\<lambda>x. (- x) mod 3329" by simp
lift_definition minus_gf3329 :: "gf3329 \<Rightarrow> gf3329 \<Rightarrow> gf3329" is "\<lambda>x y. (x - y) mod 3329" by simp
lift_definition times_gf3329 :: "gf3329 \<Rightarrow> gf3329 \<Rightarrow> gf3329" is "\<lambda>x y. (x * y) mod 3329" by simp
instance
proof
  fix a b c :: gf3329
  show "a + b + c = a + (b + c)" by transfer (simp add: mod_simps add.assoc)
  show "a + b = b + a" by transfer (simp add: add.commute)
  show "0 + a = a" by transfer simp
  show "- a + a = 0" by transfer (simp add: mod_simps)
  show "a - b = a + - b" by transfer (simp add: mod_simps)
  show "a * b * c = a * (b * c)" by transfer (simp add: mod_simps mult.assoc)
  show "a * b = b * a" by transfer (simp add: mult.commute)
  show "1 * a = a" by transfer simp
  show "(a + b) * c = a * c + b * c" by transfer (simp add: mod_simps distrib_right)
  show "(0 :: gf3329) \<noteq> 1" by transfer simp
qed
end

lemma UNIV_gf3329: "(UNIV :: gf3329 set) = abs_gf ` {0..<3329}"
  using type_definition.Abs_image[OF type_definition_gf3329] by simp

instance gf3329 :: finite
  by standard (simp add: UNIV_gf3329)

lemma card_gf3329: "CARD(gf3329) = 3329"
proof -
  have "inj_on abs_gf {0..<3329}" by (rule inj_onI) (simp add: abs_gf_inject)
  then show ?thesis by (simp add: UNIV_gf3329 card_image)
qed

lemma prime_3329_int: "prime (3329 :: int)"
proof -
  have "prime (nat 3329)" using prime_3329 by (simp only: nat_numeral)
  then show ?thesis by (simp only: prime_nat_iff_prime)
qed

lemma gf_mult_cancel:
  fixes x y z :: gf3329
  assumes "x \<noteq> 0" "x * y = x * z"
  shows "y = z"
  using assms
proof transfer
  fix x y z :: int
  assume r: "x \<in> {0..<3329}" "y \<in> {0..<3329}" "z \<in> {0..<3329}" and nz: "x \<noteq> 0"
    and eq: "x * y mod 3329 = x * z mod 3329"
  have "(3329 :: int) dvd x * (y - z)" using eq by (simp add: mod_eq_dvd_iff algebra_simps)
  moreover have "\<not> (3329 :: int) dvd x" using r nz by (auto dest: zdvd_imp_le)
  moreover have "(3329 :: int) dvd x * (y - z) \<Longrightarrow> (3329 :: int) dvd x \<or> (3329 :: int) dvd y - z"
    using prime_dvd_mult_iff[OF prime_3329_int] by blast
  ultimately have dv: "(3329 :: int) dvd y - z" by blast
  have lt: "\<bar>y - z\<bar> < 3329" using r by auto
  have "y - z = 0"
  proof (rule ccontr)
    assume ne: "y - z \<noteq> 0"
    have "\<bar>3329 :: int\<bar> \<le> \<bar>y - z\<bar>" by (rule dvd_imp_le_int[OF ne dv])
    with lt show False by simp
  qed
  then show "y = z" by simp
qed

lemma gf_inverse_ex: "(x :: gf3329) \<noteq> 0 \<Longrightarrow> \<exists>y. x * y = 1"
proof -
  assume nz: "x \<noteq> 0"
  have "inj (\<lambda>y :: gf3329. x * y)" by (rule injI) (rule gf_mult_cancel[OF nz])
  then have "surj (\<lambda>y :: gf3329. x * y)" by (simp add: finite_UNIV_inj_surj)
  then show ?thesis by (metis surjD)
qed

lemma gf_inverse_mult:
  assumes nz: "(x :: gf3329) \<noteq> 0"
  shows "x * (THE y. x * y = 1) = 1"
proof -
  obtain y where y: "x * y = 1" using gf_inverse_ex[OF nz] by blast
  have "(THE y. x * y = 1) = y" by (rule the_equality) (use y gf_mult_cancel[OF nz] in auto)
  then show ?thesis using y by simp
qed

instantiation gf3329 :: field
begin
definition inverse_gf3329 :: "gf3329 \<Rightarrow> gf3329" where
  "inverse_gf3329 x = (if x = 0 then 0 else (THE y. x * y = 1))"
definition divide_gf3329 :: "gf3329 \<Rightarrow> gf3329 \<Rightarrow> gf3329" where
  "divide_gf3329 x y = x * inverse y"
instance
  by standard (simp_all add: inverse_gf3329_def divide_gf3329_def gf_inverse_mult mult.commute)
end

text \<open>Evaluation points 1, 2, ..., n for n \<le> 3328 parties.\<close>

definition gf_points :: "nat \<Rightarrow> gf3329 list" where
  "gf_points n = map (\<lambda>i. abs_gf (int i + 1)) [0..<n]"

lemma gf_points:
  assumes "n \<le> 3328"
  shows "distinct (gf_points n)" "0 \<notin> set (gf_points n)" "length (gf_points n) = n"
proof -
  show "distinct (gf_points n)"
    using assms by (auto simp add: gf_points_def distinct_map inj_on_def abs_gf_inject)
  show "0 \<notin> set (gf_points n)"
    using assms by (auto simp add: gf_points_def zero_gf3329.abs_eq abs_gf_inject)
  show "length (gf_points n) = n" by (simp add: gf_points_def)
qed

section \<open>The release theorem for ML-KEM-style keys shared by Shamir over GF(3329)\<close>

text \<open>The secret part of the decapsulation key is a vector over GF(3329) indexed by a finite type
  'm (for ML-KEM-768, the 768 coefficients of \<open>\<hat>s\<close>). Decapsulation takes the public ek and that
  vector. Each coordinate is shared with its own random polynomial of degree at most d, party i
  holding the value at i + 1. The assumption names carry the prefix \<open>gf_\<close> so that an instance
  can be interpreted globally.\<close>

locale gf3329_release =
  fixes keygen :: "('ek \<times> ('m::finite \<Rightarrow> gf3329)) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list"
  assumes gf_distinct_slots: "distinct slot_list"
    and gf_slots_nonempty: "slot_list \<noteq> []"
    and gf_d_less_n: "d < n"
    and n_le: "n \<le> 3328"
    and gf_lossless_keygen: "lossless_spmf keygen"

sublocale gf3329_release \<subseteq> shamir_release keygen encaps decaps kem_key_gen n d "gf_points n" slot_list
  by unfold_locales
     (simp_all add: gf_distinct_slots gf_slots_nonempty gf_d_less_n gf_lossless_keygen gf_points[OF n_le])

context gf3329_release
begin

theorem gf3329_release_secure:
  "release_adv \<A> \<le> length slot_list * cca_adv (release_reduction \<A>)"
  by (rule release_secure)

end

section \<open>A global instance with a nontrivial key space\<close>

text \<open>
  Four parties, degree 2, three slots; the secret is one field element s, the public key is
  s + 1 (so the KEM is insecure, which is the point: nothing in the locale excludes it and the
  advantages are not forced to 0), encapsulation sends a fresh field element in the clear with a
  mask, and keys are field elements. The global interpretation shows that the locales can be
  instantiated without a clash of fact names.
\<close>

definition toy_keygen :: "(gf3329 \<times> (unit \<Rightarrow> gf3329)) spmf" where
  "toy_keygen = map_spmf (\<lambda>s. (s + 1, \<lambda>_. s)) (spmf_of_set UNIV)"

definition toy_encaps :: "gf3329 \<Rightarrow> (gf3329 \<times> gf3329) spmf" where
  "toy_encaps ek = map_spmf (\<lambda>k. (k + ek, k)) (spmf_of_set UNIV)"

definition toy_decaps :: "gf3329 \<Rightarrow> (unit \<Rightarrow> gf3329) \<Rightarrow> gf3329 \<Rightarrow> gf3329 option" where
  "toy_decaps ek s c = (if ek = s () + 1 then Some (c - ek) else None)"

global_interpretation toy: gf3329_release toy_keygen toy_encaps toy_decaps "spmf_of_set UNIV" 4 2 "[0, 1, 2 :: nat]"
  by unfold_locales (simp_all add: toy_keygen_def)

lemma toy_release_secure:
  "toy.release_adv \<A> \<le> 3 * toy.cca_adv (toy.release_reduction \<A>)"
  using toy.gf3329_release_secure[of \<A>] by simp

end
