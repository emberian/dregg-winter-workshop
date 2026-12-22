theory Runs_Lift
  imports Runs_General
begin

section \<open>Growing the four seats by triples and expanding a quorum\<close>

text \<open>Use seats 0, 1, 2, 3 for G0, G1, Z, G2 respectively. The prefix
  0,1,2,3 is followed by f - 1 triples 0,1,2. In the first rotation
  of length four, the last two leaders wrap around. With seven or more
  validators the extra triple supplies exactly the same roles.\<close>

definition seat :: "nat \<Rightarrow> nat" where
  "seat p = (if p < 4 then p else (p - 4) mod 3)"

lemma seat_lt: "seat p < 4"
  unfolding seat_def by (auto split: if_splits; presburger)

definition seats :: "nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "seats f i = {p. p < 3*f+1 \<and> seat p = i}"

lemma seats_Suc:
  "seats (Suc (Suc k)) i = seats (Suc k) i \<union>
    (if i < 3 then {3*k+4+i} else {})"
proof -
  have new: "\<And>j. j < 3 \<Longrightarrow> seat (3*k+4+j) = j"
    by (simp add: seat_def add.assoc add.commute add.left_commute)
  have cut: "\<And>p. p < 3 * Suc (Suc k) + 1 \<longleftrightarrow>
     p < 3 * Suc k + 1 \<or> (\<exists>j<3. p = 3*k+4+j)" by presburger
  show ?thesis unfolding seats_def cut using new by (auto split: if_splits; force)
qed

lemma seats_card: "i < 4 \<Longrightarrow> card (seats (Suc k) i) = (if i = 3 then 1 else Suc k)"
proof (induction k)
  case 0
  have "seats 1 i = {i}" using 0 by (auto simp: seats_def seat_def)
  then show ?case by (simp add: One_nat_def)
next
  case (Suc k)
  have fin: "finite (seats (Suc k) i)" unfolding seats_def by simp
  have out: "3*k+4+i \<notin> seats (Suc k) i" by (simp add: seats_def)
  show ?case using Suc by (subst seats_Suc; auto simp: fin out; presburger)
qed

definition paint :: "nat set \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a" where
  "paint D h g p = (if p \<in> D then h p else g p)"

lemma paint_simps [simp]:
  "paint {} h g = g"
  "paint (insert p D) h g = (paint D h g)(p := h p)"
  "p \<notin> D \<Longrightarrow> paint D h g p = g p"
  by (auto simp: fun_eq_iff paint_def)

definition spread :: "nat set \<Rightarrow> 'a \<Rightarrow> (nat \<times> 'a) set \<Rightarrow> (nat \<times> 'a) set" where
  "spread D m M = (D \<times> {m}) \<union> M"

lemma spread_simps [simp]:
  "spread {} m M = M"
  "spread (insert p D) m M = insert (p,m) (spread D m M)"
  by (auto simp: spread_def)

locale copies =
  fixes f :: nat
  assumes positive: "0 < f"
begin

abbreviation N where "N \<equiv> 3*f+1"
abbreviation G where "G \<equiv> seats f"
abbreviation leader where "leader r \<equiv> r mod N"
abbreviation ids where "ids i \<equiv> sorted_list_of_set (G i)"

lemma members [simp]: "p \<in> G i \<longleftrightarrow> p < N \<and> seat p = i" by (simp add: seats_def)
lemma fin [simp]: "finite (G i)" by (simp add: seats_def)
lemma sizeG: "i < 4 \<Longrightarrow> card (G i) = (if i = 3 then 1 else f)"
  using positive by (cases f; simp add: seats_card)
lemma distinctG: "i \<noteq> j \<Longrightarrow> G i \<inter> G j = {}" by auto
lemma leaders: "r < 6 \<Longrightarrow> seat (leader r) = rr4 r"
proof -
  assume r: "r < 6"
  show ?thesis
  proof (cases "f = 1")
    case True then show ?thesis using r by (simp add: seat_def; presburger)
  next
    case False
    have "r < N" using False positive r by linarith
    then show ?thesis using r by (simp add: seat_def; presburger)
  qed
qed

definition copyset :: "nat set \<Rightarrow> nat set" where
  "copyset S = {p. p < N \<and> seat p \<in> S}"

definition copies_of :: "(nat \<times> 'a) set \<Rightarrow> (nat \<times> 'a) set" where
  "copies_of M = {(p,x). p < N \<and> (seat p,x) \<in> M}"

lemma copies_simps [simp]:
  "p \<in> copyset S \<longleftrightarrow> p < N \<and> seat p \<in> S"
  "copyset {} = {}" "copyset {i} = G i"
  "copyset (insert i S) = G i \<union> copyset S"
  "(p,x) \<in> copies_of M \<longleftrightarrow> p < N \<and> (seat p,x) \<in> M"
  "copies_of {} = {}"
  "copies_of (insert (i,x) M) = spread (G i) x (copies_of M)"
  by (auto simp: copyset_def copies_of_def spread_def)

lemma quorum_copies:
  assumes "quorum 4 ones 1 S"
  shows "quorum N ones f (copyset S)"
proof -
  have small: "card ({..<4} - S) \<le> 1"
  proof -
    have eq: "{..<4} - S = {..<4} - {p \<in> S. p < 4}" by auto
    have "3 \<le> card {p \<in> S. p < 4}" using assms unfolding quorum_def total_unit weight_unit by simp
    then show ?thesis by (subst eq; subst card_Diff_subset; auto)
  qed
  obtain i where i: "i < 4" "{..<4} - S \<subseteq> {i}"
  proof (cases "{..<4} - S = {}")
    case True then show thesis by (intro that[of 0]) auto
  next
    case False then obtain i where a: "i \<in> {..<4} - S" by blast
    have "{..<4} - S = {i}" by (rule sym; rule card_seteq; use a small in auto)
    then show thesis using a by (intro that[of i]) auto
  qed
  have sub: "{..<N} - G i \<subseteq> {p \<in> copyset S. p < N}"
    using i(2) seat_lt by (auto; blast)
  have "card ({..<N} - G i) = N - card (G i)"
    by (subst card_Diff_subset) auto
  moreover have "card ({..<N} - G i) \<le> card {p \<in> copyset S. p < N}" by (rule card_mono[OF _ sub]; simp)
  moreover have "card (G i) \<le> f" using sizeG[OF i(1)] positive by auto
  ultimately show ?thesis unfolding quorum_unit by linarith
qed

lemma qv: "qvotes 4 ones 1 M r x \<Longrightarrow> qvotes N ones f (copies_of M) r x"
  unfolding qvotes_def using quorum_copies[of "voters M r x"]
  by (simp add: voters_def copyset_def copies_of_def conj_commute)
lemma qa: "qany 4 ones 1 M r \<Longrightarrow> qany N ones f (copies_of M) r"
  unfolding qany_def using quorum_copies[of "senders M r"]
  by (simp add: senders_def copyset_def copies_of_def)

end

text \<open>At a group boundary F B is the state after exactly the members of B
  have acted. The induction uses a distinct enumeration and extends B one
  member at a time. The inner lists allow a single role delivery to expand
  to one delivery per sender, separately for every receiver.\<close>

lemma batch:
  fixes run :: "'s \<Rightarrow> 'e list \<Rightarrow> 's option"
  assumes nil: "\<And>s. run s [] = Some s"
    and app: "\<And>s xs t ys u. run s xs = Some t \<Longrightarrow> run t ys = Some u \<Longrightarrow> run s (xs @ ys) = Some u"
    and d: "distinct xs" and eq: "set xs = D"
    and src: "F {} = s" and dst: "F D = t"
    and one: "\<And>p B. p \<in> D \<Longrightarrow> B \<subseteq> D \<Longrightarrow> p \<notin> B \<Longrightarrow> run (F B) (es p) = Some (F (insert p B))"
  shows "run s (concat (map es xs)) = Some t"
proof -
  have aux: "\<And>B. B \<inter> set xs = {} \<Longrightarrow> B \<union> set xs \<subseteq> D \<Longrightarrow>
      run (F B) (concat (map es xs)) = Some (F (B \<union> set xs))"
    using d
  proof (induction xs)
    case Nil then show ?case by (simp add: nil)
  next
    case (Cons p xs)
    have a: "p \<in> D" "B \<subseteq> D" "p \<notin> B" using Cons.prems by auto
    have b: "insert p B \<inter> set xs = {}" "insert p B \<union> set xs \<subseteq> D" using Cons.prems by auto
    have dx: "distinct xs" using Cons.prems by simp
    show ?case using app[OF one[OF a] Cons.IH[OF b dx]] by simp
  qed
  show ?thesis using aux[of "{}"] eq src dst by simp
qed

lemma arun_app:
  "arun n wt h pr va s xs = Some t \<Longrightarrow> arun n wt h pr va t ys = Some u \<Longrightarrow>
   arun n wt h pr va s (xs @ ys) = Some u"
  by (induction xs arbitrary: s; auto split: option.splits)
lemma crun_app:
  "crun n wt h b s xs = Some t \<Longrightarrow> crun n wt h b t ys = Some u \<Longrightarrow>
   crun n wt h b s (xs @ ys) = Some u"
  by (induction xs arbitrary: s; auto split: option.splits)

context copies
begin

abbreviation bigA where "bigA \<equiv> arun N ones f leader all_valid"
abbreviation bigC where "bigC \<equiv> crun N ones f True"

lemma abatch:
  assumes "F {} = s" "F (G i) = t"
    "\<And>p B. p \<in> G i \<Longrightarrow> B \<subseteq> G i \<Longrightarrow> p \<notin> B \<Longrightarrow> bigA (F B) (es p) = Some (F (insert p B))"
  shows "bigA s (concat (map es (ids i))) = Some t"
  by (rule batch[where F=F and D="G i", OF _ arun_app _ _ assms]; simp)
lemma cbatch:
  assumes "F {} = s" "F (G i) = t"
    "\<And>p B. p \<in> G i \<Longrightarrow> B \<subseteq> G i \<Longrightarrow> p \<notin> B \<Longrightarrow> bigC (F B) (es p) = Some (F (insert p B))"
  shows "bigC s (concat (map es (ids i))) = Some t"
  by (rule batch[where F=F and D="G i", OF _ crun_app _ _ assms]; simp)

end
end
