theory Wire_Errors
  imports Dealt_Session
begin

text \<open>
  From the deal messages of deviating dealers to the errors on honest rows.

  The theorems about deviating parties (\<open>Degree_Check\<close>, \<open>Core_Active\<close>) speak of errors: a
  value added to each honest member's share of a row. This theory says where those values
  come from in a run of the code, for the deal round.

  A set \<open>A0\<close> of dealers deviates. A dealer outside it deals as the protocol says. A dealer i
  in \<open>A0\<close> sends member j whatever it likes, \<open>msg i j\<close>: one value per chunk, or nothing that
  \<open>Party::receive_deals\<close> accepts (\<open>None\<close>: no message, or a body of the wrong length). For a
  body it does not accept the code takes 0 for every chunk and raises the member's complaint
  flag. Member j then computes its rows as always, row \<open>(\<rho>, c) = \<Sum>i. \<alpha>_i ^ \<rho> * (what it holds
  from dealer i for chunk c)\<close>.

  \<open>wire_row\<close>: that row is the member's share of a sharing of degree d, the one extracted from
  the honest dealers alone, plus \<open>werr msg j (\<rho>, c) = \<Sum>i\<in>A0. \<alpha>_i ^ \<rho> * (value from i)\<close>. So the
  error vector of a row is a fixed linear image of the messages; it is the same map for the
  blind rows, the bit candidates and the rows of r, which are positions of one extraction.
  \<open>wire_on_degree\<close>: if every dealer in \<open>A0\<close> sends each member its share of some sharing of
  degree d, the rows are those of the dealing in which it dealt that sharing, so such a
  deviation is a choice of input. \<open>wire_comb\<close>: a combination of rows, as in the first check
  value, is the combination of the shares plus the combination of the errors.
\<close>

context core_dealt
begin

definition got :: "nat set \<Rightarrow> 'ch dshr list \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'ch \<Rightarrow> gf3329" where
  "got A0 qs msg j i c = (if i \<in> A0 then (case msg i j of Some v \<Rightarrow> v c | None \<Rightarrow> 0) else ksh pts (qs ! i) j c)"

definition wcomplaint :: "nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) \<Rightarrow> nat \<Rightarrow> bool" where
  "wcomplaint A0 msg j \<longleftrightarrow> (\<exists>i\<in>A0. msg i j = None)"

text \<open>The row of member j at a position, as \<open>receive_deals\<close> computes it.\<close>

definition wrow :: "nat set \<Rightarrow> 'ch dshr list \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) \<Rightarrow> nat \<Rightarrow> nat \<times> 'ch \<Rightarrow> gf3329" where
  "wrow A0 qs msg j p = (\<Sum>i<n. pts ! i ^ fst p * got A0 qs msg j i (snd p))"

text \<open>Layer l of the row extracted from the dealers outside \<open>A0\<close>, and the error.\<close>

definition hxl :: "nat set \<Rightarrow> 'ch dshr list \<Rightarrow> nat \<Rightarrow> nat \<times> 'ch \<Rightarrow> gf3329" where
  "hxl A0 qs l p = (\<Sum>i\<in>{..<n} - A0. pts ! i ^ fst p * lay (qs ! i) l (snd p))"

definition werr :: "nat set \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) \<Rightarrow> nat \<Rightarrow> nat \<times> 'ch \<Rightarrow> gf3329" where
  "werr A0 msg j p = (\<Sum>i\<in>{..<n} \<inter> A0. pts ! i ^ fst p * (case msg i j of Some v \<Rightarrow> v (snd p) | None \<Rightarrow> 0))"

theorem wire_row:
  assumes qs: "qs \<in> SD"
  shows "wrow A0 qs msg j p = (\<Sum>l<Suc d. hxl A0 qs l p * (pts ! j) ^ l) + werr A0 msg j p"
proof -
  have split: "{..<n} = ({..<n} - A0) \<union> ({..<n} \<inter> A0)" by auto
  have "wrow A0 qs msg j p
      = (\<Sum>i\<in>{..<n} - A0. pts ! i ^ fst p * got A0 qs msg j i (snd p))
        + (\<Sum>i\<in>{..<n} \<inter> A0. pts ! i ^ fst p * got A0 qs msg j i (snd p))"
    unfolding wrow_def by (subst split, rule sum.union_disjoint) auto
  also have "(\<Sum>i\<in>{..<n} \<inter> A0. pts ! i ^ fst p * got A0 qs msg j i (snd p)) = werr A0 msg j p"
    unfolding werr_def by (rule sum.cong[OF refl]) (simp add: got_def)
  also have "(\<Sum>i\<in>{..<n} - A0. pts ! i ^ fst p * got A0 qs msg j i (snd p))
      = (\<Sum>i\<in>{..<n} - A0. \<Sum>l<Suc d. pts ! i ^ fst p * lay (qs ! i) l (snd p) * (pts ! j) ^ l)"
    by (rule sum.cong[OF refl])
       (simp add: got_def ksh_lay[OF SD_nth[OF qs]] sum_distrib_left mult.assoc del: sum.lessThan_Suc)
  also have "\<dots> = (\<Sum>l<Suc d. \<Sum>i\<in>{..<n} - A0. pts ! i ^ fst p * lay (qs ! i) l (snd p) * (pts ! j) ^ l)"
    by (rule sum.swap)
  also have "\<dots> = (\<Sum>l<Suc d. hxl A0 qs l p * (pts ! j) ^ l)"
    by (simp add: hxl_def sum_distrib_right del: sum.lessThan_Suc)
  finally show ?thesis .
qed

text \<open>Every message of a deviating dealer well formed and on degree: the rows of an honest
  dealing, and no complaint.\<close>

theorem wire_on_degree:
  assumes qs: "qs \<in> SD" and qs': "qs' \<in> SD" and A0: "A0 \<subseteq> {..<n}"
    and hon: "\<And>i. i < n \<Longrightarrow> i \<notin> A0 \<Longrightarrow> qs' ! i = qs ! i"
    and dev: "\<And>i. i < n \<Longrightarrow> i \<in> A0 \<Longrightarrow> msg i j = Some (ksh pts (qs' ! i) j)"
  shows "wrow A0 qs msg j p = (\<Sum>l<Suc d. xl qs' l p * (pts ! j) ^ l)" and "\<not> wcomplaint A0 msg j"
proof -
  have "wrow A0 qs msg j p = (\<Sum>i<n. pts ! i ^ fst p * ksh pts (qs' ! i) j (snd p))"
    unfolding wrow_def by (rule sum.cong[OF refl]) (auto simp add: got_def hon dev)
  also have "\<dots> = (\<Sum>i<n. \<Sum>l<Suc d. pts ! i ^ fst p * lay (qs' ! i) l (snd p) * (pts ! j) ^ l)"
    by (rule sum.cong[OF refl])
       (simp add: ksh_lay[OF SD_nth[OF qs']] sum_distrib_left mult.assoc del: sum.lessThan_Suc)
  also have "\<dots> = (\<Sum>l<Suc d. \<Sum>i<n. pts ! i ^ fst p * lay (qs' ! i) l (snd p) * (pts ! j) ^ l)"
    by (rule sum.swap)
  also have "\<dots> = (\<Sum>l<Suc d. xl qs' l p * (pts ! j) ^ l)"
    by (simp add: xl_def sum_distrib_right del: sum.lessThan_Suc)
  finally show "wrow A0 qs msg j p = (\<Sum>l<Suc d. xl qs' l p * (pts ! j) ^ l)" .
  show "\<not> wcomplaint A0 msg j" using dev A0 by (auto simp add: wcomplaint_def)
qed

text \<open>A combination of rows with public weights (a check value before its blind).\<close>

corollary wire_comb:
  assumes qs: "qs \<in> SD"
  shows "(\<Sum>p\<in>P. g p * wrow A0 qs msg j p)
       = (\<Sum>p\<in>P. g p * (\<Sum>l<Suc d. hxl A0 qs l p * (pts ! j) ^ l)) + (\<Sum>p\<in>P. g p * werr A0 msg j p)"
  by (simp add: wire_row[OF qs] distrib_left sum.distrib del: sum.lessThan_Suc)

text \<open>With no deviating dealer among the members there is no error. (By its definition the
  error does not depend on what the other dealers dealt.)\<close>

lemma werr_honest_dealers: "A0 \<inter> {..<n} = {} \<Longrightarrow> werr A0 msg j p = 0"
  by (simp add: werr_def Int_commute)

end

text \<open>In the toy session: dealer 0 sends member 1 nothing and the others a constant. Member
  1 complains; the error of member 2 on the row at \<open>(1, c)\<close> is the constant times the point of
  dealer 0.\<close>

lemma toy_wire:
  "toy_dealt.wcomplaint {0} (\<lambda>i j. if j = 1 then None else Some (\<lambda>_. 5)) 1"
  "toy_dealt.werr {0} (\<lambda>i j. if j = 1 then None else Some (\<lambda>_. 5)) 2 (1, c) = gf_points 4 ! 0 * 5"
proof -
  show "toy_dealt.wcomplaint {0} (\<lambda>i j. if j = 1 then None else Some (\<lambda>_. 5)) 1"
    by (simp add: toy_dealt.wcomplaint_def)
  have "{..<4 :: nat} \<inter> {0} = {0}" by auto
  then show "toy_dealt.werr {0} (\<lambda>i j. if j = 1 then None else Some (\<lambda>_. 5)) 2 (1, c) = gf_points 4 ! 0 * 5"
    by (simp add: toy_dealt.werr_def)
qed

end
