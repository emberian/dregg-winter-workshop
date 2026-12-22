theory Conf_Zq
  imports
    "HOL-Number_Theory.Residues"
    "HOL-Library.Code_Target_Numeral"
begin

text \<open>
  The field of pqtr-tske: the integers modulo the prime q = 737281, as a type, built the way
  \<open>gf3329\<close> is built in the models. The models of session TSKE_Release are stated for any finite
  field; this is the instance at which their definitions are run against the code.

  Primality of q is checked by evaluation (trial division by every smaller number), and the
  inverse is the power q - 2, which is the inverse by Fermat's theorem.
\<close>

typedef zq = "{0..<737281::int}" morphisms rep_zq abs_zq by auto

setup_lifting type_definition_zq

instantiation zq :: comm_ring_1
begin
lift_definition zero_zq :: zq is 0 by simp
lift_definition one_zq :: zq is 1 by simp
lift_definition plus_zq :: "zq \<Rightarrow> zq \<Rightarrow> zq" is "\<lambda>x y. (x + y) mod 737281" by simp
lift_definition uminus_zq :: "zq \<Rightarrow> zq" is "\<lambda>x. (- x) mod 737281" by simp
lift_definition minus_zq :: "zq \<Rightarrow> zq \<Rightarrow> zq" is "\<lambda>x y. (x - y) mod 737281" by simp
lift_definition times_zq :: "zq \<Rightarrow> zq \<Rightarrow> zq" is "\<lambda>x y. (x * y) mod 737281" by simp
instance
proof
  fix a b c :: zq
  show "a + b + c = a + (b + c)" by transfer (simp add: mod_simps add.assoc)
  show "a + b = b + a" by transfer (simp add: add.commute)
  show "0 + a = a" by transfer simp
  show "- a + a = 0" by transfer (simp add: mod_simps)
  show "a - b = a + - b" by transfer (simp add: mod_simps)
  show "a * b * c = a * (b * c)" by transfer (simp add: mod_simps mult.assoc)
  show "a * b = b * a" by transfer (simp add: mult.commute)
  show "1 * a = a" by transfer simp
  show "(a + b) * c = a * c + b * c" by transfer (simp add: mod_simps distrib_right)
  show "(0 :: zq) \<noteq> 1" by transfer simp
qed
end

instantiation zq :: equal
begin
lift_definition equal_zq :: "zq \<Rightarrow> zq \<Rightarrow> bool" is "(=)" .
instance by standard (transfer, simp)
end

lemma UNIV_zq: "(UNIV :: zq set) = abs_zq ` {0..<737281}"
  using type_definition.Abs_image[OF type_definition_zq] by simp

instance zq :: finite
  by standard (simp add: UNIV_zq)

lemma card_zq: "card (UNIV :: zq set) = 737281"
proof -
  have "inj_on abs_zq {0..<737281}" by (rule inj_onI) (simp add: abs_zq_inject)
  then have "card (abs_zq ` {0..<737281}) = card {0..<737281 :: int}" by (rule card_image)
  then have c: "card (abs_zq ` {0..<737281}) = (737281 :: nat)" by simp
  show ?thesis by (rule trans[OF arg_cong[where f=card, OF UNIV_zq] c])
qed

lemma prime_q: "prime (737281 :: nat)"
  by eval

lemma rep_zq_power: "rep_zq (x ^ n) = rep_zq x ^ n mod 737281"
  by (induction n) (simp_all add: one_zq.rep_eq times_zq.rep_eq mod_simps)

lemma zq_fermat:
  assumes "(x :: zq) \<noteq> 0"
  shows "x ^ 737280 = 1"
proof -
  have r: "rep_zq x \<in> {0..<737281}" by (rule rep_zq)
  have nz: "rep_zq x \<noteq> 0" using assms by (metis rep_zq_inject zero_zq.rep_eq)
  define a where "a = nat (rep_zq x)"
  have a: "0 < a" "a < 737281" and ia: "int a = rep_zq x" using r nz by (auto simp add: a_def)
  have "\<not> (737281 :: nat) dvd a" using a by (auto dest: dvd_imp_le)
  then have "[a ^ (737281 - 1) = 1] (mod 737281)" by (rule fermat_theorem[OF prime_q])
  then have "a ^ 737280 mod 737281 = 1" by (simp add: cong_def)
  then have "int (a ^ 737280 mod 737281) = 1" by simp
  then have "rep_zq x ^ 737280 mod 737281 = 1" by (simp add: zmod_int ia)
  then have "rep_zq (x ^ 737280) = rep_zq 1" by (simp add: rep_zq_power one_zq.rep_eq)
  then show ?thesis by (simp only: rep_zq_inject)
qed

instantiation zq :: field
begin
definition inverse_zq :: "zq \<Rightarrow> zq" where "inverse_zq x = x ^ 737279"
definition divide_zq :: "zq \<Rightarrow> zq \<Rightarrow> zq" where "divide_zq x y = x * inverse y"
instance
proof
  fix a b :: zq
  show "a \<noteq> 0 \<Longrightarrow> inverse a * a = 1"
  proof -
    assume nz: "a \<noteq> 0"
    have e: "(737280 :: nat) = Suc 737279" by simp
    have "inverse a * a = a * a ^ 737279" by (simp add: inverse_zq_def mult.commute)
    also have "\<dots> = a ^ Suc 737279" by (simp only: power_Suc)
    also have "\<dots> = 1" using zq_fermat[OF nz] by (simp only: e)
    finally show ?thesis .
  qed
  show "a div b = a * inverse b" by (simp add: divide_zq_def)
  show "inverse (0 :: zq) = 0" by (simp add: inverse_zq_def)
qed
end

text \<open>Powers by repeated squaring, for the generated code.\<close>

definition zq_pow :: "zq \<Rightarrow> nat \<Rightarrow> zq" where "zq_pow x n = x ^ n"

lemma zq_pow_code [code]:
  "zq_pow x n = (if n = 0 then 1 else if even n then zq_pow (x * x) (n div 2) else x * zq_pow (x * x) (n div 2))"
proof -
  have sq: "(x * x) ^ k = x ^ (2 * k)" for k by (simp add: power_mult power2_eq_square)
  show ?thesis
  proof (cases "even n")
    case True
    then obtain k where "n = 2 * k" by (auto elim: evenE)
    then show ?thesis by (simp add: zq_pow_def sq)
  next
    case False
    then obtain k where "n = Suc (2 * k)" by (auto elim: oddE)
    then show ?thesis by (simp add: zq_pow_def sq)
  qed
qed

lemma inverse_zq_code [code]: "inverse (x :: zq) = zq_pow x 737279"
  by (simp add: inverse_zq_def zq_pow_def)

text \<open>The boundary with the test driver: residues as target-language integers.\<close>

lift_definition zqi :: "integer \<Rightarrow> zq" is "\<lambda>i. int_of_integer i mod 737281" by simp

definition zqo :: "zq \<Rightarrow> integer" where "zqo x = integer_of_int (rep_zq x)"

lemma zqi_zqo [simp]: "zqi (zqo x) = x"
proof -
  have "rep_zq x \<in> {0..<737281}" by (rule rep_zq)
  then have "rep_zq (zqi (zqo x)) = rep_zq x" by (simp add: zqo_def zqi.rep_eq)
  then show ?thesis by (simp only: rep_zq_inject)
qed

definition conf_zq_add :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_zq_add a b = zqo (zqi a + zqi b)"
definition conf_zq_sub :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_zq_sub a b = zqo (zqi a - zqi b)"
definition conf_zq_mul :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_zq_mul a b = zqo (zqi a * zqi b)"
definition conf_zq_neg :: "integer \<Rightarrow> integer" where "conf_zq_neg a = zqo (- zqi a)"
definition conf_zq_inv :: "integer \<Rightarrow> integer" where "conf_zq_inv a = zqo (inverse (zqi a))"
definition conf_zq_pow :: "integer \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_zq_pow a e = zqo (zq_pow (zqi a) (nat_of_integer e))"

end
