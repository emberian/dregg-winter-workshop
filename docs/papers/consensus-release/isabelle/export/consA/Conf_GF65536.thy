theory Conf_GF65536
  imports
    "HOL-Computational_Algebra.Polynomial"
    "HOL-Library.Z2"
    "HOL-Library.Code_Target_Numeral"
begin

text \<open>
  The field of pqtr-sched's sharing (src/sharing.rs): GF(2)[X] modulo
  X^16 + X^12 + X^3 + X + 1, an element being a polynomial of degree below 16. The code
  holds an element as a 16-bit word whose bit k is the coefficient of X^k.

  The quotient is a commutative ring for any modulus. That it is a field is checked on its
  65536 elements: each nonzero one times its 65534th power is 1.
\<close>

definition gmod :: "bit poly" where
  "gmod = monom 1 16 + monom 1 12 + monom 1 3 + monom 1 1 + 1"

lemma degree_gmod: "degree gmod = 16"
  by eval

lemma gmod_nz: "gmod \<noteq> 0"
  using degree_gmod by auto

lemma degree_mod_gmod: "degree (p mod gmod) < 16"
  using degree_mod_less[of gmod p] gmod_nz degree_gmod by auto

typedef gf16 = "{p :: bit poly. degree p < 16}"
  by (rule exI[of _ 0]) simp

setup_lifting type_definition_gf16

instantiation gf16 :: equal
begin
lift_definition equal_gf16 :: "gf16 \<Rightarrow> gf16 \<Rightarrow> bool" is "(=)" .
instance by standard (transfer, simp)
end

instantiation gf16 :: comm_ring_1
begin
lift_definition zero_gf16 :: gf16 is 0 by simp
lift_definition one_gf16 :: gf16 is 1 by simp
lift_definition plus_gf16 :: "gf16 \<Rightarrow> gf16 \<Rightarrow> gf16" is "(+)" by (rule degree_add_less)
lift_definition uminus_gf16 :: "gf16 \<Rightarrow> gf16" is uminus by simp
lift_definition minus_gf16 :: "gf16 \<Rightarrow> gf16 \<Rightarrow> gf16" is "(-)" by (rule degree_diff_less)
lift_definition times_gf16 :: "gf16 \<Rightarrow> gf16 \<Rightarrow> gf16" is "\<lambda>p q. (p * q) mod gmod"
  by (rule degree_mod_gmod)
instance
proof
  fix a b c :: gf16
  show "a + b + c = a + (b + c)" by transfer (simp add: add.assoc)
  show "a + b = b + a" by transfer (simp add: add.commute)
  show "0 + a = a" by transfer simp
  show "- a + a = 0" by transfer simp
  show "a - b = a + - b" by transfer simp
  show "a * b * c = a * (b * c)" by transfer (simp add: mod_simps mult.assoc)
  show "a * b = b * a" by transfer (simp add: mult.commute)
  show "1 * a = a" by transfer (simp add: mod_poly_less degree_gmod)
  show "(a + b) * c = a * c + b * c" by transfer (simp add: distrib_right poly_mod_add_left)
  show "(0 :: gf16) \<noteq> 1" by transfer simp
qed
end

section \<open>Elements as 16-bit numbers\<close>

lift_definition gf16_of_nat :: "nat \<Rightarrow> gf16" is "\<lambda>n. poly_of_list (map (\<lambda>k. of_bool (bit n k)) [0..<16])"
proof -
  fix n :: nat
  let ?l = "map (\<lambda>k. of_bool (bit n k) :: bit) [0..<16]"
  have "degree (Poly ?l) \<le> length ?l - 1"
    by (rule degree_le) (auto simp add: nth_default_def)
  then show "degree (poly_of_list ?l) < 16" by (simp add: poly_of_list_def)
qed

lift_definition nat_of_gf16 :: "gf16 \<Rightarrow> nat" is
  "\<lambda>p. horner_sum of_bool 2 (map (\<lambda>k. coeff p k = 1) [0..<16])" .

lemma Poly_coeffs_16:
  assumes "degree (p :: bit poly) < 16"
  shows "Poly (map (coeff p) [0..<16]) = p"
proof (rule poly_eqI)
  fix i
  show "coeff (Poly (map (coeff p) [0..<16])) i = coeff p i"
    using assms by (cases "i < 16") (simp_all add: nth_default_def coeff_eq_0)
qed

lemma gf16_of_nat_of_gf16 [simp]: "gf16_of_nat (nat_of_gf16 x) = x"
proof (transfer)
  fix p :: "bit poly"
  assume d: "degree p < 16"
  let ?n = "horner_sum of_bool (2 :: nat) (map (\<lambda>k. coeff p k = 1) [0..<16])"
  have eq: "map (\<lambda>k. of_bool (bit ?n k) :: bit) [0..<16] = map (coeff p) [0..<16]"
  proof (rule map_cong[OF refl])
    fix k assume "k \<in> set [0..<16]"
    then have "bit ?n k \<longleftrightarrow> coeff p k = 1" by (simp add: bit_horner_sum_bit_iff)
    then show "(of_bool (bit ?n k) :: bit) = coeff p k" by (cases "coeff p k") simp_all
  qed
  show "poly_of_list (map (\<lambda>k. of_bool (bit ?n k) :: bit) [0..<16]) = p"
    unfolding poly_of_list_def eq by (rule Poly_coeffs_16[OF d])
qed

lemma nat_of_gf16_less: "nat_of_gf16 x < 65536"
proof (transfer)
  fix p :: "bit poly"
  let ?l = "map (\<lambda>k. coeff p k = 1) [0..<16]"
  have "horner_sum of_bool (2 :: nat) ?l < 2 ^ length ?l"
    by (rule horner_sum_of_bool_2_less)
  then show "horner_sum of_bool (2 :: nat) ?l < 65536" by simp
qed

lemma nat_of_gf16_of_nat: "n < 65536 \<Longrightarrow> nat_of_gf16 (gf16_of_nat n) = n"
proof (transfer)
  fix n :: nat
  assume n: "n < 65536"
  let ?p = "poly_of_list (map (\<lambda>k. of_bool (bit n k) :: bit) [0..<16])"
  have eq: "map (\<lambda>k. coeff ?p k = 1) [0..<16] = map (bit n) [0..<16]"
    by (rule map_cong[OF refl]) (simp add: poly_of_list_def nth_default_def)
  have "horner_sum of_bool (2 :: nat) (map (\<lambda>k. coeff ?p k = 1) [0..<16]) = take_bit 16 n"
    unfolding eq by (rule horner_sum_bit_eq_take_bit)
  also have "\<dots> = n" using n by (simp add: take_bit_nat_eq_self_iff)
  finally show "horner_sum of_bool (2 :: nat) (map (\<lambda>k. coeff ?p k = 1) [0..<16]) = n" .
qed

definition all_gf16 :: "gf16 list" where
  "all_gf16 = map gf16_of_nat [0..<65536]"

lemma all_gf16: "x \<in> set all_gf16"
proof -
  have "gf16_of_nat (nat_of_gf16 x) \<in> gf16_of_nat ` {0..<65536}"
    by (rule imageI) (use nat_of_gf16_less[of x] in simp)
  then show ?thesis by (simp add: all_gf16_def)
qed

instance gf16 :: finite
proof
  have "(UNIV :: gf16 set) \<subseteq> set all_gf16" using all_gf16 by blast
  then show "finite (UNIV :: gf16 set)" by (rule finite_subset) simp
qed

section \<open>Inverses\<close>

text \<open>The 65534th power by the code's chain (\<open>inverse\<close> in sharing.rs): fourteen steps
  \<open>r \<mapsto> r\<^sup>2 a\<close> from a give a^(2^15 - 1), and one more squaring gives a^(2^16 - 2).\<close>

definition gf16_inv :: "gf16 \<Rightarrow> gf16" where
  "gf16_inv a = (let r = ((\<lambda>r. r * r * a) ^^ 14) a in r * r)"

lemma gf16_inv_all: "list_all (\<lambda>a. a = 0 \<or> a * gf16_inv a = 1) all_gf16"
  by eval

lemma gf16_inv: "a \<noteq> 0 \<Longrightarrow> a * gf16_inv a = 1"
  using gf16_inv_all all_gf16[of a] by (auto simp add: list_all_iff)

lemma gf16_inv_0: "gf16_inv 0 = 0"
  by eval

instantiation gf16 :: field
begin
definition inverse_gf16 :: "gf16 \<Rightarrow> gf16" where "inverse_gf16 = gf16_inv"
definition divide_gf16 :: "gf16 \<Rightarrow> gf16 \<Rightarrow> gf16" where "divide_gf16 a b = a * gf16_inv b"
instance
  by standard (simp_all add: inverse_gf16_def divide_gf16_def gf16_inv gf16_inv_0 mult.commute)
end

end
