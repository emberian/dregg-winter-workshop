theory Conf_Zp
  imports
    "HOL-Number_Theory.Residues"
    "Pratt_Certificate.Pratt_Certificate"
    "HOL-Library.Code_Target_Numeral"
begin

text \<open>
  The field of route M in pqtr-sched (src/linear.rs, \<open>F32\<close>): the integers modulo the prime
  p = 4294967291 = 2^32 - 5, as a type, built as the field of the C1 export is. Primality is
  proved by a Pratt certificate, and the inverse is the power p - 2 (Fermat's theorem).
\<close>

typedef zp = "{0..<4294967291::int}" morphisms rep_zp abs_zp by auto

setup_lifting type_definition_zp

instantiation zp :: comm_ring_1
begin
lift_definition zero_zp :: zp is 0 by simp
lift_definition one_zp :: zp is 1 by simp
lift_definition plus_zp :: "zp \<Rightarrow> zp \<Rightarrow> zp" is "\<lambda>x y. (x + y) mod 4294967291" by simp
lift_definition uminus_zp :: "zp \<Rightarrow> zp" is "\<lambda>x. (- x) mod 4294967291" by simp
lift_definition minus_zp :: "zp \<Rightarrow> zp \<Rightarrow> zp" is "\<lambda>x y. (x - y) mod 4294967291" by simp
lift_definition times_zp :: "zp \<Rightarrow> zp \<Rightarrow> zp" is "\<lambda>x y. (x * y) mod 4294967291" by simp
instance
proof
  fix a b c :: zp
  show "a + b + c = a + (b + c)" by transfer (simp add: mod_simps add.assoc)
  show "a + b = b + a" by transfer (simp add: add.commute)
  show "0 + a = a" by transfer simp
  show "- a + a = 0" by transfer (simp add: mod_simps)
  show "a - b = a + - b" by transfer (simp add: mod_simps)
  show "a * b * c = a * (b * c)" by transfer (simp add: mod_simps mult.assoc)
  show "a * b = b * a" by transfer (simp add: mult.commute)
  show "1 * a = a" by transfer simp
  show "(a + b) * c = a * c + b * c" by transfer (simp add: mod_simps distrib_right)
  show "(0 :: zp) \<noteq> 1" by transfer simp
qed
end

instantiation zp :: equal
begin
lift_definition equal_zp :: "zp \<Rightarrow> zp \<Rightarrow> bool" is "(=)" .
instance by standard (transfer, simp)
end

lemma UNIV_zp: "(UNIV :: zp set) = abs_zp ` {0..<4294967291}"
  using type_definition.Abs_image[OF type_definition_zp] by simp

instance zp :: finite
  by standard (simp add: UNIV_zp)

lemma card_zp: "card (UNIV :: zp set) = 4294967291"
proof -
  have "inj_on abs_zp {0..<4294967291}" by (rule inj_onI) (simp add: abs_zp_inject)
  then have "card (abs_zp ` {0..<4294967291}) = card {0..<4294967291 :: int}" by (rule card_image)
  then have c: "card (abs_zp ` {0..<4294967291}) = (4294967291 :: nat)" by simp
  show ?thesis by (rule trans[OF arg_cong[where f=card, OF UNIV_zp] c])
qed

lemma prime_q: "prime (4294967291 :: nat)"
  by pratt

lemma rep_zp_power: "rep_zp (x ^ n) = rep_zp x ^ n mod 4294967291"
  by (induction n) (simp_all add: one_zp.rep_eq times_zp.rep_eq mod_simps)

lemma zp_fermat:
  assumes "(x :: zp) \<noteq> 0"
  shows "x ^ 4294967290 = 1"
proof -
  have r: "rep_zp x \<in> {0..<4294967291}" by (rule rep_zp)
  have nz: "rep_zp x \<noteq> 0" using assms by (metis rep_zp_inject zero_zp.rep_eq)
  define a where "a = nat (rep_zp x)"
  have a: "0 < a" "a < 4294967291" and ia: "int a = rep_zp x" using r nz by (auto simp add: a_def)
  have "\<not> (4294967291 :: nat) dvd a" using a by (auto dest: dvd_imp_le)
  then have "[a ^ (4294967291 - 1) = 1] (mod 4294967291)" by (rule fermat_theorem[OF prime_q])
  then have "a ^ 4294967290 mod 4294967291 = 1" by (simp add: cong_def)
  then have "int (a ^ 4294967290 mod 4294967291) = 1" by simp
  then have "rep_zp x ^ 4294967290 mod 4294967291 = 1" by (simp add: zmod_int ia)
  then have "rep_zp (x ^ 4294967290) = rep_zp 1" by (simp add: rep_zp_power one_zp.rep_eq)
  then show ?thesis by (simp only: rep_zp_inject)
qed

instantiation zp :: field
begin
definition inverse_zp :: "zp \<Rightarrow> zp" where "inverse_zp x = x ^ 4294967289"
definition divide_zp :: "zp \<Rightarrow> zp \<Rightarrow> zp" where "divide_zp x y = x * inverse y"
instance
proof
  fix a b :: zp
  show "a \<noteq> 0 \<Longrightarrow> inverse a * a = 1"
  proof -
    assume nz: "a \<noteq> 0"
    have e: "(4294967290 :: nat) = Suc 4294967289" by simp
    have "inverse a * a = a * a ^ 4294967289" by (simp add: inverse_zp_def mult.commute)
    also have "\<dots> = a ^ Suc 4294967289" by (simp only: power_Suc)
    also have "\<dots> = 1" using zp_fermat[OF nz] by (simp only: e)
    finally show ?thesis .
  qed
  show "a div b = a * inverse b" by (simp add: divide_zp_def)
  show "inverse (0 :: zp) = 0" by (simp add: inverse_zp_def)
qed
end

text \<open>Powers by repeated squaring, for the generated code.\<close>

definition zp_pow :: "zp \<Rightarrow> nat \<Rightarrow> zp" where "zp_pow x n = x ^ n"

lemma zp_pow_code [code]:
  "zp_pow x n = (if n = 0 then 1 else if even n then zp_pow (x * x) (n div 2) else x * zp_pow (x * x) (n div 2))"
proof -
  have sq: "(x * x) ^ k = x ^ (2 * k)" for k by (simp add: power_mult power2_eq_square)
  show ?thesis
  proof (cases "even n")
    case True
    then obtain k where "n = 2 * k" by (auto elim: evenE)
    then show ?thesis by (simp add: zp_pow_def sq)
  next
    case False
    then obtain k where "n = Suc (2 * k)" by (auto elim: oddE)
    then show ?thesis by (simp add: zp_pow_def sq)
  qed
qed

lemma inverse_zp_code [code]: "inverse (x :: zp) = zp_pow x 4294967289"
  by (simp add: inverse_zp_def zp_pow_def)

text \<open>The boundary with the test driver: residues as target-language integers.\<close>

lift_definition zpi :: "integer \<Rightarrow> zp" is "\<lambda>i. int_of_integer i mod 4294967291" by simp

definition zpo :: "zp \<Rightarrow> integer" where "zpo x = integer_of_int (rep_zp x)"

lemma zpi_zpo [simp]: "zpi (zpo x) = x"
proof -
  have "rep_zp x \<in> {0..<4294967291}" by (rule rep_zp)
  then have "rep_zp (zpi (zpo x)) = rep_zp x" by (simp add: zpo_def zpi.rep_eq)
  then show ?thesis by (simp only: rep_zp_inject)
qed

definition conf_zp_add :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_zp_add a b = zpo (zpi a + zpi b)"
definition conf_zp_sub :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_zp_sub a b = zpo (zpi a - zpi b)"
definition conf_zp_mul :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_zp_mul a b = zpo (zpi a * zpi b)"
definition conf_zp_inv :: "integer \<Rightarrow> integer" where "conf_zp_inv a = zpo (inverse (zpi a))"

end
