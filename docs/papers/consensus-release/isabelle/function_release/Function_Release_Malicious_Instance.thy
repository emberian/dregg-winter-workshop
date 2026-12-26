theory Function_Release_Malicious_Instance
  imports Function_Release_Malicious Function_Release_Instance
begin

text \<open>
  The locale of \<open>Function_Release_Malicious\<close> at a concrete shape, in both modes: GF(3329),
  four validators of which one is corrupted, two tickets of which the second is a corrupted
  owner's, four levels in two digits, and any adversary. The answer rows are packed plainly, one
  field to a row.
\<close>

context rounds
begin

definition plain :: "nat \<Rightarrow> nat \<times> nat" where "plain g = (g, 0)"
definition rplain :: "'f list \<Rightarrow> cord" where
  "rplain vs = (map (\<lambda>j. num (vs ! j)) [0..<length wz], map (\<lambda>b. vs ! Suc (length wz + b) = 1) [0..<bts], vs ! length wz = 1)"

lemma pick: "(\<Sum>x\<leftarrow>[0..<m]. if x = e then g x else 0) = (if e < m then g e else (0 :: 'f))" by (induction m) auto
lemma pick2: "(\<Sum>b\<leftarrow>[0..<m]. if Suc (l + b) = e then g b else 0) = (if l < e \<and> e < Suc (l + m) then g (e - Suc l) else (0 :: 'f))"
  by (induction m) auto

lemma plain_packing:
  assumes P: "\<And>w. w \<in> set wz \<Longrightarrow> 2 ^ w \<le> P" "1 < P" and m: "wfc m"
  shows "rplain (map (pks plain m) [0..<Suc (length wz + bts)]) = m"
proof -
  have e: "pks plain m e = (if e < length wz then of_nat (fst m ! e) else if e = length wz then indi (snd (snd m)) else indi (fst (snd m) ! (e - Suc (length wz))))"
    if "e < Suc (length wz + bts)" for e
    unfolding pks_def plain_def fst_conv snd_conv power_0 mult_1_right pick pick2 using that by auto
  show ?thesis
  proof (rule cord_eqI[OF _ m])
    let ?r = "rplain (map (pks plain m) [0..<Suc (length wz + bts)])"
    have d: "fst ?r ! j = fst m ! j" if j: "j < length wz" for j
    proof -
      have "fst m ! j < 2 ^ (wz ! j)" by (rule wfcD(2)[OF m j])
      also have "\<dots> \<le> P" by (rule P(1)) (use j in simp)
      finally show ?thesis using j by (simp add: rplain_def e num_nat del: upt_Suc)
    qed
    then show "fst ?r ! j = fst m ! j" if "j < length wz" for j using that .
    show "wfc ?r" by (rule wfcI) (use d wfcD(2)[OF m] in \<open>simp_all add: rplain_def del: upt_Suc\<close>)
    show "fst (snd ?r) ! b = fst (snd m) ! b" if "b < bts" for b using that by (simp add: rplain_def e indi_1 del: upt_Suc)
    show "snd (snd ?r) = snd (snd m)" by (simp add: rplain_def e indi_1 del: upt_Suc)
  qed
qed

end

lemma ex_rounds:
  assumes "md \<Longrightarrow> bts = 0"
  shows "rounds (\<lambda>i. abs_gf (int i + 1)) 4 1 {3} (\<lambda>x. nat (rep_gf x)) 3329 64 53 [1, 1] bts (\<lambda>w. [w]) md"
proof -
  show ?thesis
  proof unfold_locales
    show "inj_on (\<lambda>i. abs_gf (int i + 1)) {..<4}" by (rule inj_onI) (simp add: abs_gf_inject)
    show "abs_gf (int j + 1) \<noteq> 0" if "j < 4" for j using that by (simp add: zero_gf3329.abs_eq abs_gf_inject)
  qed (use ex_units.num_lt ex_units.num_id ex_units.num_inj ex_units.P0 assms in auto)
qed

lemma ex_market:
  assumes b: "md \<Longrightarrow> bts = 0" "bts \<le> 3" and X: "order_shape.wfb [1, 1] bts (Xh 0)"
  shows "market (\<lambda>i. abs_gf (int i + 1)) 4 1 {3} (\<lambda>x. nat (rep_gf x)) 3329 64 53 [1, 1] bts (\<lambda>w. [w]) md 2 {1}
    (Suc (2 + bts)) rounds.plain (rounds.rplain (\<lambda>x. nat (rep_gf x)) [1, 1] bts) Xh"
proof -
  interpret r: rounds "\<lambda>i. abs_gf (int i + 1)" 4 1 "{3}" "\<lambda>x. nat (rep_gf x)" 3329 64 53 "[1, 1]" bts "\<lambda>w. [w]" md
    by (rule ex_rounds) (rule b(1))
  show ?thesis
  proof unfold_locales
    have "(2 :: nat) ^ bts \<le> 2 ^ 3" using b(2) by (intro power_increasing) simp_all
    from diff_le_mono[OF this, of 1] have "2 ^ bts - 1 \<le> (7 :: nat)" by simp
    then have "(if bts = 0 then 1 else 2 ^ bts - 1 :: nat) \<le> 7" by simp
    then have "max 2 1 * (if bts = 0 then 1 else 2 ^ bts - 1 :: nat) \<le> 14" by simp
    then show "2 * r.bd 2 + 1 \<le> int 3329" unfolding r.bd_def by linarith
    show "r.rplain (map (r.pks r.plain m) [0..<Suc (2 + bts)]) = m" if "r.wfc m" for m
      using r.plain_packing[OF _ _ that] by simp
    show "r.wfb (Xh x)" if "x < 2" "x \<notin> {1}" for x using that X by (cases x) auto
  qed
qed

text \<open>A bid of one unit at level 1 on the honest ticket: with the certificate for units, without
  it for blocks of up to 7; the fills are clamped inside in both. The theorems hold there for every adversary, and there is an
  adversary for which the batch is sure to end.\<close>

lemmas ex_certificate = market.malicious_private[OF ex_market[where md = True and bts = 0 and Xh = "\<lambda>_. (1, 1, False)"]]
lemmas ex_clamp = market.malicious_private[OF ex_market[where md = False and bts = 3 and Xh = "\<lambda>_. (1, 1, False)"]]

lemma ex_wf: "order_shape.wfb [1, 1] 0 (1, 1, False)" "order_shape.wfb [1, 1] 3 (1, 1, False)"
  by (simp_all add: order_shape.wfb_def)

lemma ex_timely: "robust.timely 4 1 {3} (\<lambda>_ _. ({0, 1, 2}, \<lambda>_ _. None :: gf3329 option))"
proof -
  interpret r: rounds "\<lambda>i. abs_gf (int i + 1)" 4 1 "{3}" "\<lambda>x. nat (rep_gf x)" 3329 64 53 "[1, 1]" 0 "\<lambda>w. [w]" True
    by (rule ex_rounds) simp
  have "{0, 1, 2} \<inter> ({..<4} - {3}) = {0, 1, 2 :: nat}" by auto
  then show ?thesis unfolding r.timely_def by simp
qed

end
