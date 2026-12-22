theory GF3329_Ext
  imports Threshold_MLKEM_Release.GF3329 Proximity_Ext "HOL-Computational_Algebra.Field_as_Ring"
    "HOL-Computational_Algebra.Polynomial_Factorial"
begin

text \<open>
  The field GF(3329^13) = GF(3329)[X]/(X^13 - 2) as a type, with the basis 1, X, ..., X^12
  over GF(3329): an instance of \<open>ext_basis\<close> with K = 13 (\<open>gf13_basis\<close>). This is the
  extension the code computes in (\<open>ext.rs\<close>: one coefficient of the check is an element of
  GF(3329)[X]/(X^13 - 2)).

  \<open>fm_irreducible\<close>: X^13 - 2 is irreducible over GF(3329). The proof is elementary. Let
  \<open>\<zeta> = 2^256 = 1492\<close>, an element of order 13 (3328 = 13 * 256). If g is a monic factor of
  degree m with 0 < m < 13, the product P of the 13 twists \<open>g(\<zeta>^i X)\<close> is invariant under
  \<open>X \<mapsto> \<zeta> X\<close>, so it is a polynomial h in \<open>X^13\<close>; it divides \<open>(X^13 - 2)^13\<close>, so h divides
  \<open>(Y - 2)^13\<close>, and h is monic of degree m, so \<open>h = (Y - 2)^m\<close>. At 0: \<open>g(0)^13 = (-2)^m\<close>.
  Raised to the power 256: \<open>1 = g(0)^3328 = ((-2)^256)^m = \<zeta>^m\<close>, which contradicts the order
  of \<open>\<zeta>\<close>.
\<close>

section \<open>Arithmetic in GF(3329)\<close>

lemma gf_eq_iff: "(x :: gf3329) = y \<longleftrightarrow> rep_gf x = rep_gf y"
  by (simp add: rep_gf_inject)

lemma rep_gf_of_nat: "rep_gf (of_nat k) = int k mod 3329"
proof (induction k)
  case 0
  show ?case by (simp add: zero_gf3329.rep_eq)
next
  case (Suc k)
  have "rep_gf (of_nat (Suc k)) = (1 + rep_gf (of_nat k)) mod 3329"
    by (simp add: plus_gf3329.rep_eq one_gf3329.rep_eq)
  also have "\<dots> = (1 + int k) mod 3329" by (simp add: Suc mod_simps)
  finally show ?case by (simp add: add.commute)
qed

lemma rep_gf_numeral: "rep_gf (numeral n) = numeral n mod 3329"
  using rep_gf_of_nat[of "numeral n"] by simp

lemma rep_gf_power: "rep_gf (x ^ k) = rep_gf x ^ k mod 3329"
proof (induction k)
  case 0
  show ?case by (simp add: one_gf3329.rep_eq)
next
  case (Suc k)
  have "rep_gf (x ^ Suc k) = rep_gf x * rep_gf (x ^ k) mod 3329" by (simp add: times_gf3329.rep_eq)
  also have "\<dots> = rep_gf x ^ Suc k mod 3329" by (simp add: Suc mod_simps)
  finally show ?case .
qed

definition zeta :: gf3329 where "zeta = 1492"

lemma zeta_2: "(2 :: gf3329) ^ 256 = zeta"
  by (simp add: gf_eq_iff rep_gf_power rep_gf_numeral zeta_def)

lemma zeta_13: "zeta ^ 13 = 1"
  by (simp add: gf_eq_iff rep_gf_power rep_gf_numeral zeta_def one_gf3329.rep_eq)

lemma zeta_pow_ne:
  assumes "0 < r" "r < 13"
  shows "zeta ^ r \<noteq> 1"
proof -
  have "r = 1 \<or> r = 2 \<or> r = 3 \<or> r = 4 \<or> r = 5 \<or> r = 6 \<or> r = 7 \<or> r = 8 \<or> r = 9 \<or> r = 10 \<or> r = 11 \<or> r = 12"
    using assms by presburger
  then show ?thesis
    by (elim disjE) (simp_all add: gf_eq_iff rep_gf_power rep_gf_numeral zeta_def one_gf3329.rep_eq)
qed

lemma zeta_nz: "zeta \<noteq> 0"
  using zeta_13 by auto

lemma zeta_pow_mod: "zeta ^ j = zeta ^ (j mod 13)"
proof -
  have "zeta ^ j = zeta ^ (13 * (j div 13) + j mod 13)" by simp
  also have "\<dots> = (zeta ^ 13) ^ (j div 13) * zeta ^ (j mod 13)" by (simp only: power_add power_mult)
  finally show ?thesis by (simp add: zeta_13)
qed

lemma zeta_pow_ne_dvd: "\<not> 13 dvd j \<Longrightarrow> zeta ^ j \<noteq> 1"
  unfolding zeta_pow_mod[of j] by (rule zeta_pow_ne) (simp_all add: dvd_eq_mod_eq_0)

lemma minus_two_256: "(- 2 :: gf3329) ^ 256 = zeta"
proof -
  have "(- 2 :: gf3329) ^ 256 = (- 1) ^ 256 * 2 ^ 256" by (rule power_minus)
  also have "(- 1 :: gf3329) ^ 256 = 1" by (rule neg_one_even_power) simp
  finally show ?thesis by (simp only: mult_1 zeta_2)
qed

text \<open>Every non-zero element of a finite field raised to the size of the field minus one is 1.\<close>

lemma finite_field_pow_card:
  fixes x :: "'a::{field,finite}"
  assumes x: "x \<noteq> 0"
  shows "x ^ (CARD('a) - 1) = 1"
proof -
  let ?U = "UNIV - {0 :: 'a}"
  have bij: "bij_betw (\<lambda>y. x * y) ?U ?U"
    by (rule bij_betwI[where g = "\<lambda>y. inverse x * y"]) (use x in \<open>auto simp add: Pi_def mult.assoc[symmetric]\<close>)
  have "(\<Prod>y\<in>?U. x * y) = (\<Prod>y\<in>?U. y)" by (rule prod.reindex_bij_betw[OF bij])
  moreover have "(\<Prod>y\<in>?U. x * y) = x ^ card ?U * (\<Prod>y\<in>?U. y)" by (simp add: prod.distrib)
  moreover have "(\<Prod>y\<in>?U. y) \<noteq> 0" by simp
  moreover have "card ?U = CARD('a) - 1" by (simp add: card_Diff_singleton)
  ultimately show ?thesis by (metis mult_cancel_right1)
qed

lemma gf_fermat: "(x :: gf3329) \<noteq> 0 \<Longrightarrow> x ^ 3328 = 1"
  using finite_field_pow_card[of x] by (simp add: card_gf3329)

text \<open>GF(3329) as a Euclidean ring with gcd, in the way \<open>Field_as_Ring\<close> does it for the reals,
  so that the polynomials over it have the gcd and the B\'ezout coefficients of a Euclidean ring.\<close>

instantiation gf3329 ::
  "{unique_euclidean_ring, normalization_euclidean_semiring, normalization_semidom_multiplicative}"
begin
definition [simp]: "normalize_gf3329 = (normalize_field :: gf3329 \<Rightarrow> _)"
definition [simp]: "unit_factor_gf3329 = (unit_factor_field :: gf3329 \<Rightarrow> _)"
definition [simp]: "modulo_gf3329 = (mod_field :: gf3329 \<Rightarrow> _)"
definition [simp]: "euclidean_size_gf3329 = (euclidean_size_field :: gf3329 \<Rightarrow> _)"
definition [simp]: "division_segment (x :: gf3329) = 1"
instance
  by standard (simp_all add: dvd_field_iff field_split_simps split: if_splits)
end

instantiation gf3329 :: euclidean_ring_gcd
begin
definition gcd_gf3329 :: "gf3329 \<Rightarrow> gf3329 \<Rightarrow> gf3329" where "gcd_gf3329 = Euclidean_Algorithm.gcd"
definition lcm_gf3329 :: "gf3329 \<Rightarrow> gf3329 \<Rightarrow> gf3329" where "lcm_gf3329 = Euclidean_Algorithm.lcm"
definition Gcd_gf3329 :: "gf3329 set \<Rightarrow> gf3329" where "Gcd_gf3329 = Euclidean_Algorithm.Gcd"
definition Lcm_gf3329 :: "gf3329 set \<Rightarrow> gf3329" where "Lcm_gf3329 = Euclidean_Algorithm.Lcm"
instance by standard (simp_all add: gcd_gf3329_def lcm_gf3329_def Gcd_gf3329_def Lcm_gf3329_def)
end

instance gf3329 :: field_gcd ..

section \<open>Composition with \<open>c X\<close> and with \<open>X^n\<close>\<close>

lemma pcompose_power: "pcompose (p ^ n) q = (pcompose p q) ^ n"
  by (induction n) (simp_all add: pcompose_mult one_pCons pcompose_const)

lemma pcompose_dvd: "g dvd f \<Longrightarrow> pcompose g q dvd pcompose f q"
  by (auto simp add: dvd_def pcompose_mult)

lemma pcompose_linear_linear: "pcompose [:0, a:] [:0, b :: 'a::comm_ring_1:] = [:0, a * b:]"
  by (simp add: pcompose_pCons mult.commute)

lemma coeff_pcompose_xpow:
  fixes p :: "'a::comm_ring_1 poly"
  assumes n: "0 < n"
  shows "coeff (pcompose p (monom 1 n)) j = (if n dvd j then coeff p (j div n) else 0)"
proof (induction p arbitrary: j)
  case 0
  show ?case by simp
next
  case (pCons a p)
  have e: "coeff (pcompose (pCons a p) (monom 1 n)) j
      = (if j = 0 then a else 0) + (if j < n then 0 else coeff (pcompose p (monom 1 n)) (j - n))"
    by (simp add: pcompose_pCons coeff_monom_mult coeff_pCons split: nat.split)
  show ?case
  proof (cases "j < n")
    case True
    then show ?thesis
    proof (cases "j = 0")
      case True
      then show ?thesis using n by (simp add: e)
    next
      case False
      with \<open>j < n\<close> have "\<not> n dvd j" by (auto dest: dvd_imp_le)
      then show ?thesis using \<open>j < n\<close> False by (simp add: e)
    qed
  next
    case False
    then obtain j' where j: "j = n + j'" by (metis le_add_diff_inverse not_less)
    have jd: "(n + j') div n = Suc (j' div n)" using n by simp
    have "coeff (pcompose (pCons a p) (monom 1 n)) j = coeff (pcompose p (monom 1 n)) j'"
      unfolding e using n j by simp
    also have "\<dots> = (if n dvd j' then coeff p (j' div n) else 0)" by (rule pCons.IH)
    also have "\<dots> = (if n dvd j then coeff (pCons a p) (j div n) else 0)"
      by (simp add: j jd coeff_pCons_Suc)
    finally show ?thesis .
  qed
qed

lemma pcompose_dvd_reflect:
  fixes a b :: "'a::field poly"
  assumes Q: "0 < degree Q" and a0: "a \<noteq> 0" and d: "pcompose a Q dvd pcompose b Q"
  shows "a dvd b"
proof (rule ccontr)
  assume nd: "\<not> a dvd b"
  then have r0: "b mod a \<noteq> 0" by (simp add: dvd_eq_mod_eq_0)
  have "b = a * (b div a) + b mod a" by simp
  then have "pcompose b Q = pcompose a Q * pcompose (b div a) Q + pcompose (b mod a) Q"
    by (metis pcompose_add pcompose_mult)
  then have dm: "pcompose a Q dvd pcompose (b mod a) Q" using d by (metis dvd_add_right_iff dvd_triv_left)
  have "degree (b mod a) < degree a" by (rule degree_mod_less'[OF a0 r0])
  then have lt: "degree (pcompose (b mod a) Q) < degree (pcompose a Q)" using Q by (simp add: degree_pcompose)
  have "pcompose (b mod a) Q \<noteq> 0" using pcompose_eq_0[OF _ Q] r0 by blast
  then have "degree (pcompose a Q) \<le> degree (pcompose (b mod a) Q)" by (rule dvd_imp_degree_le[OF dm])
  with lt show False by simp
qed

section \<open>X^13 - 2 is irreducible over GF(3329)\<close>

definition fm :: "gf3329 poly" where "fm = monom 1 13 - [:2:]"

lemma coeff_fm: "coeff fm i = (if i = 13 then 1 else 0) - (if i = 0 then 2 else 0)"
  by (simp add: fm_def coeff_monom coeff_pCons split: nat.split)

lemma degree_fm: "degree fm = 13"
proof (rule antisym)
  show "degree fm \<le> 13" by (rule degree_le) (simp add: coeff_fm)
  show "13 \<le> degree fm" by (rule le_degree) (simp add: coeff_fm)
qed

lemma fm_ne0: "fm \<noteq> 0"
  using degree_fm by auto

lemma fm_pcompose: "fm = pcompose [:- 2, 1:] (monom 1 13)"
  by (simp add: fm_def pcompose_pCons)

lemma fm_twist:
  assumes "c ^ 13 = 1"
  shows "pcompose fm [:0, c:] = fm"
proof (rule poly_eqI)
  fix i
  show "coeff (pcompose fm [:0, c:]) i = coeff fm i"
    using assms by (simp add: coeff_pcompose_linear coeff_fm)
qed

lemma degree_twist:
  assumes "c \<noteq> 0"
  shows "degree (pcompose g [:0, c :: gf3329:]) = degree g"
  using assms by (simp add: degree_pcompose)

lemma fm_no_monic_factor:
  assumes gd: "g dvd fm" and gm: "lead_coeff g = 1" and m0: "0 < degree g" and m13: "degree g < 13"
  shows False
proof -
  define m where "m = degree g"
  define F where "F = (\<lambda>i. pcompose g [:0, zeta ^ i:])"
  define P where "P = (\<Prod>i<13. F i)"
  have zi: "zeta ^ i \<noteq> 0" for i using zeta_nz by simp
  have g0: "g \<noteq> 0" using gm by auto
  have dF: "degree (F i) = m" for i unfolding F_def m_def by (rule degree_twist[OF zi])
  have F0: "F i \<noteq> 0" for i
  proof
    assume "F i = 0"
    then have "g = 0" using pcompose_eq_0[of g "[:0, zeta ^ i:]"] zi by (simp add: F_def)
    with g0 show False ..
  qed
  have dP: "degree P = 13 * m"
    unfolding P_def by (subst degree_prod_eq_sum_degree) (simp_all add: F0 dF)
  have P0: "P \<noteq> 0" unfolding P_def by (simp add: F0)
  have lcF: "lead_coeff (F i) = zeta ^ (i * m)" for i
    unfolding F_def using zi by (simp add: lead_coeff_comp gm m_def power_mult zeta_nz)
  have s78: "(\<Sum>i<13. i * m) = 78 * m"
    by (simp add: sum_distrib_right[symmetric] lessThan_nat_numeral)
  have lcP: "lead_coeff P = 1"
  proof -
    have "lead_coeff P = (\<Prod>i<13. zeta ^ (i * m))" unfolding P_def by (simp add: lead_coeff_prod lcF)
    also have "\<dots> = zeta ^ (\<Sum>i<13. i * m)" by (simp add: power_sum)
    also have "\<dots> = (zeta ^ 13) ^ (6 * m)" by (simp add: s78 power_mult[symmetric])
    finally show ?thesis by (simp add: zeta_13)
  qed
  have Pinv: "pcompose P [:0, zeta:] = P"
  proof -
    have FS: "pcompose (F i) [:0, zeta:] = F (Suc i)" for i
      by (simp add: F_def pcompose_assoc[symmetric] pcompose_linear_linear mult.commute)
    have "pcompose P [:0, zeta:] = (\<Prod>i<13. F (Suc i))" by (simp add: P_def pcompose_prod FS)
    also have "\<dots> = (\<Prod>i<12. F (Suc i)) * F 13"
      by (simp add: numeral_eq_Suc prod.lessThan_Suc)
    also have "F 13 = F 0" by (simp add: F_def zeta_13)
    also have "(\<Prod>i<12. F (Suc i)) * F 0 = (\<Prod>i<13. F i)"
      by (simp add: numeral_eq_Suc prod.lessThan_Suc_shift mult.commute)
    finally show ?thesis by (simp add: P_def)
  qed
  have cP: "coeff P j = 0" if "\<not> 13 dvd j" for j
  proof -
    have e: "zeta ^ j * coeff P j = coeff P j" using arg_cong[OF Pinv, of "\<lambda>q. coeff q j"]
      by (simp add: coeff_pcompose_linear)
    have "(zeta ^ j - 1) * coeff P j = zeta ^ j * coeff P j - coeff P j" by (simp add: algebra_simps)
    also have "\<dots> = 0" by (simp only: e diff_self)
    finally have "(zeta ^ j - 1) * coeff P j = 0" .
    then show ?thesis using zeta_pow_ne_dvd[OF that] by simp
  qed
  define h where "h = (\<Sum>i\<le>m. monom (coeff P (13 * i)) i)"
  have ch: "coeff h i = (if i \<le> m then coeff P (13 * i) else 0)" for i
    by (simp add: h_def coeff_sum)
  have Ph: "P = pcompose h (monom 1 13)"
  proof (rule poly_eqI)
    fix j
    show "coeff P j = coeff (pcompose h (monom 1 13)) j"
    proof (cases "13 dvd j")
      case True
      then obtain i where j: "j = 13 * i" by blast
      show ?thesis
      proof (cases "i \<le> m")
        case True
        then show ?thesis by (simp add: coeff_pcompose_xpow ch j)
      next
        case False
        then have "degree P < j" using dP j by simp
        then show ?thesis using False by (simp add: coeff_pcompose_xpow ch j coeff_eq_0)
      qed
    next
      case False
      then show ?thesis by (simp add: coeff_pcompose_xpow cP)
    qed
  qed
  have Q13: "0 < degree (monom (1 :: gf3329) 13)" by (simp add: degree_monom_eq)
  have h0: "h \<noteq> 0" using P0 Ph by auto
  have dh: "degree h = m" using dP Ph by (simp add: degree_pcompose degree_monom_eq)
  have lch: "lead_coeff h = 1"
  proof -
    have "lead_coeff P = lead_coeff h * lead_coeff (monom (1 :: gf3329) 13) ^ degree h"
      unfolding Ph by (rule lead_coeff_comp[OF Q13])
    then show ?thesis using lcP by (simp add: lead_coeff_monom degree_monom_eq)
  qed
  have hd: "h dvd [:- 2, 1:] ^ 13"
  proof (rule pcompose_dvd_reflect[OF Q13 h0])
    have "F i dvd fm" for i
    proof -
      have "F i dvd pcompose fm [:0, zeta ^ i:]" unfolding F_def by (rule pcompose_dvd[OF gd])
      also have "pcompose fm [:0, zeta ^ i:] = fm"
      proof (rule fm_twist)
        have "(zeta ^ i) ^ 13 = (zeta ^ 13) ^ i" by (simp only: power_mult[symmetric] mult.commute)
        then show "(zeta ^ i) ^ 13 = 1" by (simp add: zeta_13)
      qed
      finally show ?thesis .
    qed
    then have "P dvd (\<Prod>i<(13::nat). fm)" unfolding P_def by (rule prod_dvd_prod)
    also have "(\<Prod>i<(13::nat). fm) = pcompose ([:- 2, 1:] ^ 13) (monom 1 13)"
      by (simp only: prod_constant card_lessThan pcompose_power fm_pcompose[symmetric])
    finally show "pcompose h (monom 1 13) dvd pcompose ([:- 2, 1:] ^ 13) (monom 1 13)" by (simp only: Ph)
  qed
  have pr: "prime [:- 2, 1 :: gf3329:]"
  proof -
    have "prime_elem [:- 2, 1 :: gf3329:]" by (rule prime_elem_linear_field_poly) simp
    moreover have "normalize [:- 2, 1 :: gf3329:] = [:- 2, 1:]" by (simp add: normalize_poly_eq_map_poly)
    ultimately show ?thesis by (simp add: prime_def)
  qed
  obtain i where i: "i \<le> 13" "normalize h = [:- 2, 1:] ^ i" by (rule divides_primepow[OF pr hd])
  have nh: "normalize h = h" by (simp add: normalize_poly_eq_map_poly lch)
  have hi: "h = [:- 2, 1:] ^ i" using i(2) nh by simp
  have "i = m" using dh hi by (simp add: degree_power_eq)
  then have hm: "h = [:- 2, 1:] ^ m" using hi by simp
  have "poly P 0 = poly g 0 ^ 13" by (simp add: P_def F_def poly_prod poly_pcompose)
  moreover have "poly P 0 = (- 2) ^ m" by (simp add: Ph poly_pcompose hm poly_monom)
  ultimately have g13: "poly g 0 ^ 13 = (- 2) ^ m" by simp
  have gz: "poly g 0 \<noteq> 0"
  proof
    assume "poly g 0 = 0"
    then have "(- 2 :: gf3329) ^ m = 0" using g13 m0 m_def by simp
    moreover have "(2 :: gf3329) \<noteq> 0" by (simp add: gf_eq_iff rep_gf_numeral zero_gf3329.rep_eq)
    ultimately show False by simp
  qed
  have "1 = poly g 0 ^ 3328" by (rule gf_fermat[OF gz, symmetric])
  also have "\<dots> = (poly g 0 ^ 13) ^ 256" by (simp add: power_mult[symmetric])
  also have "\<dots> = ((- 2) ^ 256) ^ m" by (simp only: g13 power_mult[symmetric] mult.commute)
  also have "\<dots> = zeta ^ m" by (simp add: minus_two_256)
  finally have "zeta ^ m = 1" by simp
  with zeta_pow_ne[of m] m0 m13 m_def show False by simp
qed

theorem fm_irreducible: "irreducible fm"
proof (rule irreducibleI)
  show "fm \<noteq> 0" by (rule fm_ne0)
  show "\<not> is_unit fm" using fm_ne0 degree_fm by (simp add: is_unit_iff_degree)
  fix a b assume ab: "fm = a * b"
  show "is_unit a \<or> is_unit b"
  proof (rule ccontr)
    assume nu: "\<not> (is_unit a \<or> is_unit b)"
    have a0: "a \<noteq> 0" and b0: "b \<noteq> 0" using ab fm_ne0 by auto
    have da: "0 < degree a" using nu a0 by (auto simp add: is_unit_iff_degree)
    have db: "0 < degree b" using nu b0 by (auto simp add: is_unit_iff_degree)
    have "degree a + degree b = 13" using degree_mult_eq[OF a0 b0] ab degree_fm by simp
    then have da13: "degree a < 13" using db by simp
    define g where "g = smult (inverse (lead_coeff a)) a"
    have la: "lead_coeff a \<noteq> 0" using a0 by simp
    have "g dvd a" unfolding g_def using la by (simp add: smult_dvd_iff)
    also have "a dvd fm" unfolding ab by simp
    finally have gd: "g dvd fm" .
    have gm: "lead_coeff g = 1" using la by (simp add: g_def)
    have dg: "degree g = degree a" using la by (simp add: g_def)
    show False by (rule fm_no_monic_factor[OF gd gm]) (simp_all add: dg da da13)
  qed
qed

lemma fm_coprime:
  assumes "p \<noteq> 0" "degree p < 13"
  shows "coprime p fm"
proof -
  have pe: "prime_elem fm" by (rule field_poly_irreducible_imp_prime[OF fm_irreducible])
  have "\<not> fm dvd p"
  proof
    assume "fm dvd p"
    then have "degree fm \<le> degree p" using assms(1) by (rule dvd_imp_degree_le)
    with assms(2) degree_fm show False by simp
  qed
  then have "coprime fm p" by (rule prime_elem_imp_coprime[OF pe])
  then show ?thesis by (simp add: coprime_commute)
qed

section \<open>The field\<close>

typedef gf13 = "{p :: gf3329 poly. degree p < 13}" morphisms rep13 abs13
  by (rule exI[of _ 0]) simp

setup_lifting type_definition_gf13

lemma degree_mod_fm: "degree (p mod fm) < 13"
  using degree_mod_less[OF fm_ne0, of p] degree_fm by auto

lemma mod_fm_small: "degree p < 13 \<Longrightarrow> p mod fm = p"
  by (rule mod_poly_less) (simp add: degree_fm)

lemma add_mod_fm: "x mod fm + y mod fm = (x + y) mod fm"
proof -
  have "degree (x mod fm + y mod fm) < 13"
    by (rule degree_add_less) (simp_all add: degree_mod_fm)
  then have "x mod fm + y mod fm = (x mod fm + y mod fm) mod fm" by (simp add: mod_fm_small)
  also have "\<dots> = (x + y) mod fm" by (simp add: mod_add_eq)
  finally show ?thesis .
qed

lemma inverse_mod_fm:
  assumes "p \<noteq> 0" "degree p < 13"
  shows "fst (bezout_coefficients p fm) mod fm * p mod fm = 1"
proof -
  define s where "s = fst (bezout_coefficients p fm)"
  define t where "t = snd (bezout_coefficients p fm)"
  have "s * p + t * fm = gcd p fm" by (simp add: s_def t_def bezout_coefficients_fst_snd)
  also have "gcd p fm = 1" using fm_coprime[OF assms] by simp
  finally have e: "s * p + t * fm = 1" .
  have "s * p = (s * p + t * fm) - t * fm" by simp
  also have "\<dots> = 1 - t * fm" by (simp only: e)
  also have "\<dots> = 1 + (- t) * fm" by simp
  finally have sp: "s * p = 1 + (- t) * fm" .
  have "s mod fm * p mod fm = s * p mod fm" by (simp add: mod_mult_left_eq)
  also have "\<dots> = 1 mod fm" unfolding sp by (rule mod_mult_self1)
  also have "\<dots> = 1" by (simp add: mod_fm_small)
  finally show ?thesis by (simp add: s_def)
qed

instantiation gf13 :: field
begin
lift_definition zero_gf13 :: gf13 is 0 by simp
lift_definition one_gf13 :: gf13 is 1 by simp
lift_definition plus_gf13 :: "gf13 \<Rightarrow> gf13 \<Rightarrow> gf13" is "(+)" by (simp add: degree_add_less)
lift_definition uminus_gf13 :: "gf13 \<Rightarrow> gf13" is uminus by simp
lift_definition minus_gf13 :: "gf13 \<Rightarrow> gf13 \<Rightarrow> gf13" is "(-)" by (simp add: degree_diff_less)
lift_definition times_gf13 :: "gf13 \<Rightarrow> gf13 \<Rightarrow> gf13" is "\<lambda>p q. p * q mod fm" by (rule degree_mod_fm)
lift_definition inverse_gf13 :: "gf13 \<Rightarrow> gf13" is "\<lambda>p. if p = 0 then 0 else fst (bezout_coefficients p fm) mod fm"
  by (simp add: degree_mod_fm)
lift_definition divide_gf13 :: "gf13 \<Rightarrow> gf13 \<Rightarrow> gf13"
  is "\<lambda>p q. p * (if q = 0 then 0 else fst (bezout_coefficients q fm) mod fm) mod fm" by (rule degree_mod_fm)
instance
proof
  fix a b c :: gf13
  show "a + b + c = a + (b + c)" by transfer (simp add: add.assoc)
  show "a + b = b + a" by transfer (simp add: add.commute)
  show "0 + a = a" by transfer simp
  show "- a + a = 0" by transfer simp
  show "a - b = a + - b" by transfer simp
  show "a * b * c = a * (b * c)" by transfer (simp add: mod_mult_left_eq mod_mult_right_eq mult.assoc)
  show "a * b = b * a" by transfer (simp add: mult.commute)
  show "1 * a = a" by transfer (simp add: mod_fm_small)
  show "(a + b) * c = a * c + b * c" by transfer (simp add: distrib_right add_mod_fm)
  show "(0 :: gf13) \<noteq> 1" by transfer simp
  show "a \<noteq> 0 \<Longrightarrow> inverse a * a = 1" by transfer (simp add: inverse_mod_fm)
  show "inverse (0 :: gf13) = 0" by transfer simp
qed (transfer, simp)
end

lemma poly_small_Poly: "degree p < n \<Longrightarrow> p = Poly (map (coeff p) [0..<n])"
  by (rule poly_eqI) (auto simp add: nth_default_def coeff_eq_0)

instance gf13 :: finite
proof
  have "range rep13 = {p. degree p < 13}" by (rule type_definition.Rep_range[OF type_definition_gf13])
  also have "\<dots> \<subseteq> Poly ` {cs :: gf3329 list. set cs \<subseteq> UNIV \<and> length cs = 13}"
  proof
    fix p :: "gf3329 poly" assume "p \<in> {p. degree p < 13}"
    then have "p = Poly (map (coeff p) [0..<13])" by (simp add: poly_small_Poly)
    then show "p \<in> Poly ` {cs. set cs \<subseteq> UNIV \<and> length cs = 13}" by (rule image_eqI) simp
  qed
  finally have "finite (range rep13)"
    by (rule finite_subset) (rule finite_imageI[OF finite_lists_length_eq]; simp)
  then show "finite (UNIV :: gf13 set)"
    by (rule finite_imageD) (simp add: inj_on_def rep13_inject)
qed

section \<open>The basis\<close>

lemma rep_abs13: "degree p < 13 \<Longrightarrow> rep13 (abs13 p) = p"
  by (simp add: abs13_inverse)

lemma rep13_sum: "rep13 (\<Sum>x\<in>A. f x) = (\<Sum>x\<in>A. rep13 (f x))"
  by (induction A rule: infinite_finite_induct) (simp_all add: zero_gf13.rep_eq plus_gf13.rep_eq)

lemma rep13_term:
  assumes "j < 13"
  shows "rep13 (abs13 [:x:] * abs13 (monom 1 j)) = monom x j"
proof -
  have d: "degree (monom (1 :: gf3329) j) < 13" using assms by (simp add: degree_monom_eq)
  have "rep13 (abs13 [:x:] * abs13 (monom 1 j)) = [:x:] * monom 1 j mod fm"
    by (simp add: times_gf13.rep_eq rep_abs13 d)
  also have "[:x:] * monom 1 j = monom x j" by (simp add: smult_monom)
  also have "monom x j mod fm = monom x j"
    by (rule mod_fm_small) (rule le_less_trans[OF degree_monom_le]; use assms in simp)
  finally show ?thesis .
qed

theorem gf13_basis:
  fixes ix :: "'k::finite \<Rightarrow> nat"
  assumes ix: "bij_betw ix UNIV {..<13}"
  shows "ext_basis (\<lambda>x. abs13 [:x:]) (\<lambda>c. abs13 (monom 1 (ix c)))"
proof
  have ixl: "ix c < 13" for c using bij_betw_apply[OF ix] by simp
  have ixi: "inj ix" using bij_betw_imp_inj_on[OF ix] .
  fix x y :: gf3329
  show "abs13 [:x + y:] = abs13 [:x:] + abs13 [:y:]"
    by (simp add: rep13_inject[symmetric] plus_gf13.rep_eq rep_abs13)
  show "abs13 [:x * y:] = abs13 [:x:] * abs13 [:y:]"
    by (simp add: rep13_inject[symmetric] times_gf13.rep_eq rep_abs13 mod_fm_small)
  show "abs13 [:1:] = 1"
    by (simp add: rep13_inject[symmetric] one_gf13.rep_eq rep_abs13 one_pCons)
  define E where "E = (\<lambda>a :: 'k \<Rightarrow> gf3329. \<Sum>c\<in>UNIV. abs13 [:a c:] * abs13 (monom 1 (ix c)))"
  have rE: "rep13 (E a) = (\<Sum>c\<in>UNIV. monom (a c) (ix c))" for a
    by (simp add: E_def rep13_sum rep13_term ixl)
  have cE: "coeff (rep13 (E a)) (ix c) = a c" for a c
  proof -
    have "coeff (rep13 (E a)) (ix c) = (\<Sum>c'\<in>UNIV. if ix c' = ix c then a c' else 0)"
      by (simp add: rE coeff_sum coeff_monom)
    also have "\<dots> = (\<Sum>c'\<in>UNIV. if c' = c then a c' else 0)"
      by (rule sum.cong) (use ixi in \<open>auto simp add: inj_eq\<close>)
    also have "\<dots> = a c" by simp
    finally show ?thesis .
  qed
  show "bij (\<lambda>a :: 'k \<Rightarrow> gf3329. \<Sum>c\<in>UNIV. abs13 [:a c:] * abs13 (monom 1 (ix c)))"
    unfolding E_def[symmetric]
  proof (rule bijI)
    show "inj E"
    proof (rule injI)
      fix a a' assume "E a = E a'"
      then have "coeff (rep13 (E a)) (ix c) = coeff (rep13 (E a')) (ix c)" for c by simp
      then show "a = a'" by (simp add: cE fun_eq_iff)
    qed
    show "surj E"
    proof (rule surjI)
      fix y :: gf13
      have dp: "degree (rep13 y) < 13" using rep13[of y] by simp
      have l13: "{..<13 :: nat} = {..12}" by auto
      have "rep13 (E (\<lambda>c. coeff (rep13 y) (ix c))) = (\<Sum>c\<in>UNIV. monom (coeff (rep13 y) (ix c)) (ix c))" by (rule rE)
      also have "\<dots> = (\<Sum>j\<in>{..<13}. monom (coeff (rep13 y) j) j)"
        by (rule sum.reindex_bij_betw[OF ix, of "\<lambda>j. monom (coeff (rep13 y) j) j"])
      also have "\<dots> = (\<Sum>j\<le>12. monom (coeff (rep13 y) j) j)" by (simp only: l13)
      also have "\<dots> = rep13 y" by (rule poly_as_sum_of_monoms') (use dp in simp)
      finally show "E (\<lambda>c. coeff (rep13 y) (ix c)) = y" by (simp add: rep13_inject)
    qed
  qed
qed

end
