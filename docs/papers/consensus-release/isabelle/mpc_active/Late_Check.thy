theory Late_Check
  imports Wire_Active GF3329_Ext
begin

text \<open>
  The first check when members are corrupted after its challenge.

  The model's first check (\<open>Degree_Check\<close>, \<open>c1_error_caught\<close>): rows \<open>X b + err b\<close> (honest
  sharing plus the error a deviation put on it), blinds \<open>B c + eb c\<close> for each of the K
  coordinates c, challenge \<open>\<gamma> :: 'k \<Rightarrow> 'b \<Rightarrow> 'f\<close> uniform; for every coordinate the combination
  must be a polynomial of degree at most k on the members that bind the check. H is the set of
  members honest when the challenge is revealed. The adversary may corrupt up to e more of them
  after it has seen the challenge, and chooses which: the members that bind the check are
  \<open>H - S\<close> for a set S of its choice. Bad event: for some such S the check passes on \<open>H - S\<close>
  while some row is off degree on \<open>H - S\<close>.

  \<open>c1_error_caught_late\<close> bounds it by \<open>(R * ((2e + k + 1) * e + 1) + e) / |f|^K\<close> (R rows), in
  the presence of a field with a basis of K elements over \<open>'f\<close> (\<open>ext_basis\<close>). Before this
  theory the proved bound was \<open>c1_error_caught_later_sets\<close>: the number of candidate sets
  times \<open>1 / |f|^K\<close>.
\<close>

lemma deg_on_rs_on: "v \<in> deg_on k D pt \<longleftrightarrow> rs_on k D pt v"
  by (simp add: deg_on_def rs_on_def)

theorem (in ext_basis) c1_error_caught_late:
  fixes X :: "'b::finite \<Rightarrow> 'f poly" and B :: "'k \<Rightarrow> 'f poly" and err :: "'b \<Rightarrow> 'i \<Rightarrow> 'f"
    and eb :: "'i \<Rightarrow> 'k \<Rightarrow> 'f" and pt :: "'i \<Rightarrow> 'f"
  assumes finH: "finite H" and inj: "inj_on pt H" and room: "2 * e + k + 1 \<le> card H"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set)))
           {\<gamma>. \<exists>S. S \<subseteq> H \<and> card S \<le> e
               \<and> (\<exists>b0. (\<lambda>i. poly (X b0) (pt i) + err b0 i) \<notin> deg_on k (H - S) pt)
               \<and> (\<forall>c. (\<lambda>i. poly (B c) (pt i) + eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) + err b i)))
                      \<in> deg_on k (H - S) pt)}
         \<le> real (CARD('b) * ((2 * e + k + 1) * e + 1) + e) / real (CARD('f) ^ CARD('k))"
proof -
  let ?A = "{\<gamma> :: 'k \<Rightarrow> 'b \<Rightarrow> 'f. \<exists>S. S \<subseteq> H \<and> card S \<le> e
               \<and> (\<exists>b0. (\<lambda>i. poly (X b0) (pt i) + err b0 i) \<notin> deg_on k (H - S) pt)
               \<and> (\<forall>c. (\<lambda>i. poly (B c) (pt i) + eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) + err b i)))
                      \<in> deg_on k (H - S) pt)}"
  let ?t = "CARD('b) * ((2 * e + k + 1) * e + 1) + e"
  let ?Q = "CARD('f) ^ CARD('k)"
  let ?N = "CARD('k \<Rightarrow> 'b \<Rightarrow> 'f)"
  have le0: "card ?A * ?Q \<le> ?t * ?Q ^ CARD('b)"
    using late_check_count[OF finH inj room, where w = "\<lambda>b i. poly (X b) (pt i) + err b i"
        and ?w0.0 = "\<lambda>c i. poly (B c) (pt i) + eb i c"]
    by (simp only: deg_on_rs_on)
  have N: "?N = ?Q ^ CARD('b)"
    by (simp add: card_fun_UNIV power_mult[symmetric] mult.commute)
  have Q0: "0 < ?Q" and N0: "0 < ?N" by (simp_all add: card_gt_0_iff)
  have le: "real (card ?A) * real ?Q \<le> real ?t * real ?N"
    using le0 unfolding N[symmetric] by (simp only: of_nat_mult[symmetric] of_nat_le_iff)
  have "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> 'f) set))) ?A = real (card ?A) / real ?N"
    by (simp add: measure_spmf_of_set)
  also have "\<dots> \<le> real ?t / real ?Q"
    using le Q0 N0 by (simp add: divide_le_eq le_divide_eq field_simps)
  finally show ?thesis .
qed

text \<open>The instance \<open>self_basis\<close> (K = 1, the field over itself) is the bound for one coordinate.\<close>

corollary c1_error_caught_late_one:
  fixes X :: "'b::finite \<Rightarrow> 'f::{field,finite} poly" and B :: "unit \<Rightarrow> 'f poly" and err :: "'b \<Rightarrow> 'i \<Rightarrow> 'f"
    and eb :: "'i \<Rightarrow> unit \<Rightarrow> 'f" and pt :: "'i \<Rightarrow> 'f"
  assumes "finite H" "inj_on pt H" "2 * e + k + 1 \<le> card H"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: (unit \<Rightarrow> 'b \<Rightarrow> 'f) set)))
           {\<gamma>. \<exists>S. S \<subseteq> H \<and> card S \<le> e
               \<and> (\<exists>b0. (\<lambda>i. poly (X b0) (pt i) + err b0 i) \<notin> deg_on k (H - S) pt)
               \<and> (\<forall>c. (\<lambda>i. poly (B c) (pt i) + eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) + err b i)))
                      \<in> deg_on k (H - S) pt)}
         \<le> real (CARD('b) * ((2 * e + k + 1) * e + 1) + e) / real (CARD('f) ^ CARD(unit))"
  by (rule self_basis.c1_error_caught_late[OF assms])

text \<open>
  The hypothesis \<open>2 * e + k + 1 \<le> card H\<close> at the protocol's numbers: n = 3f + 1 members,
  degree k = f, a members corrupted before the challenge (so \<open>card H = n - a\<close>) and
  \<open>e = f - a\<close> corruptions left.
\<close>

lemma late_room: "a \<le> f \<Longrightarrow> 2 * (f - a) + f + 1 \<le> (3 * f + 1) - (a :: nat)"
  by simp

text \<open>The numerator at n = 2000 (f = 666, no corruption before the challenge, e = 666) with
  R = 6192 rows, against \<open>3329^13\<close>.\<close>

lemma late_numbers_2000:
  "6192 * ((2 * 666 + 666 + 1) * 666 + 1) + (666 :: nat) < 2 ^ 33"
  "(2 :: nat) ^ 152 < 3329 ^ 13"
  by simp_all


text \<open>The code's numbers: GF(3329) and thirteen coordinates. The field of \<open>ext_basis\<close> is
  \<open>gf13\<close> = GF(3329)[X]/(X^13 - 2) (\<open>GF3329_Ext\<close>), so nothing is assumed about it. Any type
  of thirteen elements indexes the coordinates.\<close>

theorem c1_error_caught_late_3329:
  fixes X :: "'b::finite \<Rightarrow> gf3329 poly" and B :: "'k::finite \<Rightarrow> gf3329 poly" and err :: "'b \<Rightarrow> 'i \<Rightarrow> gf3329"
    and eb :: "'i \<Rightarrow> 'k \<Rightarrow> gf3329" and pt :: "'i \<Rightarrow> gf3329"
  assumes K: "CARD('k) = 13" and finH: "finite H" and inj: "inj_on pt H" and room: "2 * e + k + 1 \<le> card H"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> gf3329) set)))
           {\<gamma>. \<exists>S. S \<subseteq> H \<and> card S \<le> e
               \<and> (\<exists>b0. (\<lambda>i. poly (X b0) (pt i) + err b0 i) \<notin> deg_on k (H - S) pt)
               \<and> (\<forall>c. (\<lambda>i. poly (B c) (pt i) + eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) + err b i)))
                      \<in> deg_on k (H - S) pt)}
         \<le> real (CARD('b) * ((2 * e + k + 1) * e + 1) + e) / 3329 ^ 13"
proof -
  obtain ix :: "'k \<Rightarrow> nat" where ix0: "bij_betw ix (UNIV :: 'k set) {0..<CARD('k)}"
    using ex_bij_betw_finite_nat[of "UNIV :: 'k set"] by auto
  have ix: "bij_betw ix UNIV {..<13}" using ix0 K by (simp add: atLeast0LessThan)
  interpret E: ext_basis "\<lambda>x. abs13 [:x:]" "\<lambda>c. abs13 (monom 1 (ix c))" by (rule gf13_basis[OF ix])
  have "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'b \<Rightarrow> gf3329) set)))
           {\<gamma>. \<exists>S. S \<subseteq> H \<and> card S \<le> e
               \<and> (\<exists>b0. (\<lambda>i. poly (X b0) (pt i) + err b0 i) \<notin> deg_on k (H - S) pt)
               \<and> (\<forall>c. (\<lambda>i. poly (B c) (pt i) + eb i c + (\<Sum>b\<in>UNIV. \<gamma> c b * (poly (X b) (pt i) + err b i)))
                      \<in> deg_on k (H - S) pt)}
         \<le> real (CARD('b) * ((2 * e + k + 1) * e + 1) + e) / real (CARD(gf3329) ^ CARD('k))"
    by (rule E.c1_error_caught_late[OF finH inj room])
  then show ?thesis by (simp add: card_gf3329 K)
qed

end
