theory Conf_C1
  imports
    "C1_Release.C1_Algebra"
    "C1_Release.C1_Quorum"
    "C1_Release.C1_Decoder"
    "HOL-Number_Theory.Residues"
    "Pratt_Certificate.Pratt_Certificate"
    "HOL-Library.Code_Target_Numeral"
begin

text \<open>
  Definitions of session C1_Release, run against pqtr-c1: Decomp on centred integers, and the
  agreement rule at the field of the code, the integers modulo
  q = 2305843009213554689 = 0x1fff_ffff_fffd_e001 (the modulus of the profiles P-R4096 and TOY-D256).

  The field type is built as \<open>gf3329\<close> is in the models. Primality of q is proved by a Pratt
  certificate, and the inverse is the power q - 2 (Fermat's theorem).
\<close>

section \<open>Decomp\<close>

definition conf_decomp :: "integer \<Rightarrow> integer \<Rightarrow> integer \<times> integer" where
  "conf_decomp b c = (integer_of_int (decomp0 (int_of_integer b) (int_of_integer c)),
                      integer_of_int (decomp1 (int_of_integer b) (int_of_integer c)))"

definition conf_M_decomp :: "integer \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_M_decomp q b = integer_of_int (M_decomp (int_of_integer q) (int_of_integer b))"

section \<open>The field\<close>

typedef zc = "{0..<2305843009213554689::int}" morphisms rep_zc abs_zc by auto

setup_lifting type_definition_zc

instantiation zc :: comm_ring_1
begin
lift_definition zero_zc :: zc is 0 by simp
lift_definition one_zc :: zc is 1 by simp
lift_definition plus_zc :: "zc \<Rightarrow> zc \<Rightarrow> zc" is "\<lambda>x y. (x + y) mod 2305843009213554689" by simp
lift_definition uminus_zc :: "zc \<Rightarrow> zc" is "\<lambda>x. (- x) mod 2305843009213554689" by simp
lift_definition minus_zc :: "zc \<Rightarrow> zc \<Rightarrow> zc" is "\<lambda>x y. (x - y) mod 2305843009213554689" by simp
lift_definition times_zc :: "zc \<Rightarrow> zc \<Rightarrow> zc" is "\<lambda>x y. (x * y) mod 2305843009213554689" by simp
instance
proof
  fix a b c :: zc
  show "a + b + c = a + (b + c)" by transfer (simp add: mod_simps add.assoc)
  show "a + b = b + a" by transfer (simp add: add.commute)
  show "0 + a = a" by transfer simp
  show "- a + a = 0" by transfer (simp add: mod_simps)
  show "a - b = a + - b" by transfer (simp add: mod_simps)
  show "a * b * c = a * (b * c)" by transfer (simp add: mod_simps mult.assoc)
  show "a * b = b * a" by transfer (simp add: mult.commute)
  show "1 * a = a" by transfer simp
  show "(a + b) * c = a * c + b * c" by transfer (simp add: mod_simps distrib_right)
  show "(0 :: zc) \<noteq> 1" by transfer simp
qed
end

instantiation zc :: equal
begin
lift_definition equal_zc :: "zc \<Rightarrow> zc \<Rightarrow> bool" is "(=)" .
instance by standard (transfer, simp)
end

lemma UNIV_zc: "(UNIV :: zc set) = abs_zc ` {0..<2305843009213554689}"
  using type_definition.Abs_image[OF type_definition_zc] by simp

instance zc :: finite
  by standard (simp add: UNIV_zc)

lemma card_zc: "card (UNIV :: zc set) = 2305843009213554689"
proof -
  have "inj_on abs_zc {0..<2305843009213554689}" by (rule inj_onI) (simp add: abs_zc_inject)
  then have "card (abs_zc ` {0..<2305843009213554689}) = card {0..<2305843009213554689 :: int}" by (rule card_image)
  then have c: "card (abs_zc ` {0..<2305843009213554689}) = (2305843009213554689 :: nat)" by simp
  show ?thesis by (rule trans[OF arg_cong[where f=card, OF UNIV_zc] c])
qed

lemma prime_q: "prime (2305843009213554689 :: nat)"
  by pratt

lemma rep_zc_power: "rep_zc (x ^ n) = rep_zc x ^ n mod 2305843009213554689"
  by (induction n) (simp_all add: one_zc.rep_eq times_zc.rep_eq mod_simps)

lemma zc_fermat:
  assumes "(x :: zc) \<noteq> 0"
  shows "x ^ 2305843009213554688 = 1"
proof -
  have r: "rep_zc x \<in> {0..<2305843009213554689}" by (rule rep_zc)
  have nz: "rep_zc x \<noteq> 0" using assms by (metis rep_zc_inject zero_zc.rep_eq)
  define a where "a = nat (rep_zc x)"
  have a: "0 < a" "a < 2305843009213554689" and ia: "int a = rep_zc x" using r nz by (auto simp add: a_def)
  have "\<not> (2305843009213554689 :: nat) dvd a" using a by (auto dest: dvd_imp_le)
  then have "[a ^ (2305843009213554689 - 1) = 1] (mod 2305843009213554689)" by (rule fermat_theorem[OF prime_q])
  then have "a ^ 2305843009213554688 mod 2305843009213554689 = 1" by (simp add: cong_def)
  then have "int (a ^ 2305843009213554688 mod 2305843009213554689) = 1" by simp
  then have "rep_zc x ^ 2305843009213554688 mod 2305843009213554689 = 1" by (simp add: zmod_int ia)
  then have "rep_zc (x ^ 2305843009213554688) = rep_zc 1" by (simp add: rep_zc_power one_zc.rep_eq)
  then show ?thesis by (simp only: rep_zc_inject)
qed

instantiation zc :: field
begin
definition inverse_zc :: "zc \<Rightarrow> zc" where "inverse_zc x = x ^ 2305843009213554687"
definition divide_zc :: "zc \<Rightarrow> zc \<Rightarrow> zc" where "divide_zc x y = x * inverse y"
instance
proof
  fix a b :: zc
  show "a \<noteq> 0 \<Longrightarrow> inverse a * a = 1"
  proof -
    assume nz: "a \<noteq> 0"
    have e: "(2305843009213554688 :: nat) = Suc 2305843009213554687" by simp
    have "inverse a * a = a * a ^ 2305843009213554687" by (simp add: inverse_zc_def mult.commute)
    also have "\<dots> = a ^ Suc 2305843009213554687" by (simp only: power_Suc)
    also have "\<dots> = 1" using zc_fermat[OF nz] by (simp only: e)
    finally show ?thesis .
  qed
  show "a div b = a * inverse b" by (simp add: divide_zc_def)
  show "inverse (0 :: zc) = 0" by (simp add: inverse_zc_def)
qed
end

text \<open>Powers by repeated squaring, for the generated code.\<close>

definition zc_pow :: "zc \<Rightarrow> nat \<Rightarrow> zc" where "zc_pow x n = x ^ n"

lemma zc_pow_code [code]:
  "zc_pow x n = (if n = 0 then 1 else if even n then zc_pow (x * x) (n div 2) else x * zc_pow (x * x) (n div 2))"
proof -
  have sq: "(x * x) ^ k = x ^ (2 * k)" for k by (simp add: power_mult power2_eq_square)
  show ?thesis
  proof (cases "even n")
    case True
    then obtain k where "n = 2 * k" by (auto elim: evenE)
    then show ?thesis by (simp add: zc_pow_def sq)
  next
    case False
    then obtain k where "n = Suc (2 * k)" by (auto elim: oddE)
    then show ?thesis by (simp add: zc_pow_def sq)
  qed
qed

lemma inverse_zc_code [code]: "inverse (x :: zc) = zc_pow x 2305843009213554687"
  by (simp add: inverse_zc_def zc_pow_def)

text \<open>The boundary with the test driver: residues as target-language integers.\<close>

lift_definition zci :: "integer \<Rightarrow> zc" is "\<lambda>i. int_of_integer i mod 2305843009213554689" by simp

definition zco :: "zc \<Rightarrow> integer" where "zco x = integer_of_int (rep_zc x)"

lemma zci_zco [simp]: "zci (zco x) = x"
proof -
  have "rep_zc x \<in> {0..<2305843009213554689}" by (rule rep_zc)
  then have "rep_zc (zci (zco x)) = rep_zc x" by (simp add: zco_def zci.rep_eq)
  then show ?thesis by (simp only: rep_zc_inject)
qed


definition conf_zc_add :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_zc_add a b = zco (zci a + zci b)"
definition conf_zc_sub :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_zc_sub a b = zco (zci a - zci b)"
definition conf_zc_mul :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_zc_mul a b = zco (zci a * zci b)"
definition conf_zc_inv :: "integer \<Rightarrow> integer" where "conf_zc_inv a = zco (inverse (zci a))"

section \<open>The ring identities, at scalars\<close>

definition conf_syn :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_syn a h p0 p1 p3 = zco (syn (zci a) (zci h) (zci p0) (zci p1) (zci p3))"

definition conf_pk_b :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_pk_b b a s s' = zco (pk_b (zci b) (zci a) (zci s) (zci s'))"

definition conf_Fid :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_Fid a b h z0 z1 c0 z3 = zco (Fid (zci a) (zci b) (zci h) (zci z0, zci z1, zci c0, zci z3))"

section \<open>The agreement rule\<close>

lemma agreeing_code [code]: "agreeing \<alpha> P y S = Set.filter (\<lambda>i. poly P (\<alpha> i) = y i) S"
  by (auto simp add: agreeing_def)

text \<open>\<open>alphas ! i\<close> is the evaluation point of validator i; \<open>ys ! k\<close> is the value received from
  validator \<open>who ! k\<close>. The result lists the positions k whose value lies on the polynomial with
  the given coefficients, and says whether that polynomial has degree at most f and at least
  \<open>need\<close> agreements: the premises of @{thm [source] certified_is_honest} on the polynomial.\<close>

definition conf_agreeing :: "integer list \<Rightarrow> integer list \<Rightarrow> integer list \<Rightarrow> integer list \<Rightarrow> integer list" where
  "conf_agreeing alphas cfs who ys = (let
       P = poly_of_list (map zci cfs);
       A = agreeing (\<lambda>k. zci (alphas ! nat_of_integer (who ! k))) P (\<lambda>k. zci (ys ! k)) (set [0..<length who])
     in map integer_of_nat (filter (\<lambda>k. k \<in> A) [0..<length who]))"

definition conf_certified :: "integer \<Rightarrow> integer \<Rightarrow> integer list \<Rightarrow> integer list \<Rightarrow> integer list \<Rightarrow> integer list \<Rightarrow> bool" where
  "conf_certified f need alphas cfs who ys = (let
       P = poly_of_list (map zci cfs);
       A = agreeing (\<lambda>k. zci (alphas ! nat_of_integer (who ! k))) P (\<lambda>k. zci (ys ! k)) (set [0..<length who])
     in degree P \<le> nat_of_integer f \<and> nat_of_integer need \<le> card A)"

definition conf_zc_poly :: "integer list \<Rightarrow> integer \<Rightarrow> integer" where
  "conf_zc_poly cfs x = zco (poly (poly_of_list (map zci cfs)) (zci x))"

section \<open>The decoder as coded\<close>

text \<open>
  \<open>C1_Decoder.decode_comb\<close> at the field of the code, for \<open>ShamirCtx::decode_interleaved\<close>.
  The validators of the model are the positions k of the received rows: \<open>who ! k\<close> is the
  validator of row k, \<open>alphas\<close> the evaluation points by validator, \<open>rws ! k\<close> its row, and
  \<open>cs\<close> the coefficient lists of the combinations, one list per combination, as
  \<open>ShamirCtx::combination_coeffs\<close> returns them for the seed (in chunks of the row length).
  The result is the code's \<open>Decoded\<close>: the value at 0, the agreeing positions and the others.
  \<open>conf_comb\<close> is one combination of one row.
\<close>

lemma ksub_code [code]:
  "ksub k xs = (if k = 0 then [[]] else case xs of [] \<Rightarrow> [] | x # ys \<Rightarrow> map ((#) x) (ksub (k - 1) ys) @ ksub k ys)"
  by (cases k; cases xs; simp)

definition conf_decode_comb :: "integer \<Rightarrow> integer \<Rightarrow> integer list \<Rightarrow> integer list \<Rightarrow> integer list list
    \<Rightarrow> integer list list \<Rightarrow> (integer list \<times> integer list \<times> integer list) option" where
  "conf_decode_comb f need alphas who cs rws =
     map_option (\<lambda>(v, ag, off). (map zco v, map integer_of_nat ag, map integer_of_nat off))
       (decode_comb (\<lambda>k. zci (alphas ! nat_of_integer (who ! k))) (nat_of_integer f) (nat_of_integer need)
          (map (map zci) cs) [0..<length who] (\<lambda>k. map zci (rws ! k)))"

definition conf_comb :: "integer list \<Rightarrow> integer list \<Rightarrow> integer" where
  "conf_comb c r = zco (comb (map zci c) (map zci r))"

export_code conf_decomp conf_M_decomp conf_zc_add conf_zc_sub conf_zc_mul conf_zc_inv
    conf_syn conf_pk_b conf_Fid conf_agreeing conf_certified conf_zc_poly
    conf_decode_comb conf_comb
  in SML module_name Conf_C1 file_prefix conf_c1

end
