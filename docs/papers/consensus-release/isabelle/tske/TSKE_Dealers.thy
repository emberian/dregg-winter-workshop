theory TSKE_Dealers
  imports Main
begin

text \<open>
  Who deals, and how many colluders a dealer set protects against (pqtr-tske, params.rs:
  \<open>privacy_threshold\<close>, \<open>Setup::new\<close>, \<open>Setup::with_privacy\<close>).

  Seats are the numbers below n. \<open>dealers\<close> is the set of seats that deal, \<open>C\<close> a coalition.
  The secrecy theorems of this session are stated for a number h of honest dealers whose dealing
  the coalition does not hold, and say something only for h at least 1. This theory supplies
  that number from the sizes: a dealer outside the coalition exists exactly when the coalition
  does not contain every dealer.
\<close>

text \<open>params.rs: \<open>(2 * ((n - 1) / 3)).min(dealers - 1)\<close>, with f = (n - 1) / 3.\<close>

definition privacy_threshold :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "privacy_threshold f D = min (2 * f) (D - 1)"

lemma dealers_outside_ge:
  assumes "finite C"
  shows "card dealers - card C \<le> card (dealers - C)"
  using assms by (rule diff_card_le_card_Diff)

text \<open>A coalition within the threshold of a dealer set leaves a dealer outside it, and the
  number of dealers outside is at least the size of the dealer set less the coalition.\<close>

theorem dealer_outside_coalition:
  assumes fin: "finite C" and D: "0 < card dealers"
    and le: "card C \<le> privacy_threshold f (card dealers)"
  shows "card dealers - card C \<le> card (dealers - C)" and "1 \<le> card (dealers - C)"
    and "\<exists>j\<in>dealers. j \<notin> C"
proof -
  show a: "card dealers - card C \<le> card (dealers - C)" by (rule dealers_outside_ge[OF fin])
  have "card C \<le> card dealers - 1" using le by (simp add: privacy_threshold_def)
  then have "1 \<le> card dealers - card C" using D by linarith
  then show b: "1 \<le> card (dealers - C)" using a by linarith
  have "dealers - C \<noteq> {}"
  proof
    assume "dealers - C = {}"
    then have "card (dealers - C) = 0" by (simp only: card.empty)
    then show False using b by simp
  qed
  then show "\<exists>j\<in>dealers. j \<notin> C" by blast
qed

text \<open>The threshold cannot be raised on the dealer side: the coalition of all dealers has one
  more seat and leaves no dealer outside. (That 2f + 1 seats reconstruct from their shares is
  \<open>reconstruct_slot_key\<close> in \<open>TSKE_Avail\<close>.)\<close>

lemma coalition_of_all_dealers:
  "card dealers = Suc (privacy_threshold f (card dealers)) \<or> 2 * f < card dealers - 1 \<or> card dealers = 0"
  "dealers - dealers = {}"
  by (auto simp add: privacy_threshold_def min_def)

text \<open>\<open>Setup::new\<close>: at least 2f + 1 dealers give the full threshold 2f.\<close>

lemma full_threshold: "2 * f + 1 \<le> D \<Longrightarrow> privacy_threshold f D = 2 * f"
  by (simp add: privacy_threshold_def)

text \<open>\<open>Setup::with_privacy\<close> refuses f or fewer dealers. With more than f the threshold is at
  least f, so the Byzantine seats alone never contain every dealer.\<close>

lemma threshold_at_least_f: "f < D \<Longrightarrow> f \<le> privacy_threshold f D"
  by (simp add: privacy_threshold_def)

text \<open>Every validator deals, n = 3f + 1, and the coalition has at most 2f seats: at least
  f + 1 honest dealers are outside it.\<close>

theorem all_deal_honest_outside:
  assumes "C \<subseteq> {..<3 * f + 1}" and "card C \<le> 2 * f"
  shows "f + 1 \<le> card ({..<3 * f + 1} - C)"
proof -
  have fin: "finite C" using assms(1) by (rule finite_subset) simp
  have "card ({..<3 * f + 1} :: nat set) - card C \<le> card ({..<3 * f + 1} - C)"
    by (rule dealers_outside_ge[OF fin])
  then show ?thesis using assms(2) by simp
qed

text \<open>A dealer set of any size D among n = 3f + 1 seats, against a coalition within
  \<open>privacy_threshold f D\<close>: the number of dealers outside the coalition is at least D - 2f when
  D is at least 2f + 1, and at least 1 otherwise.\<close>

corollary dealers_outside_count:
  assumes fin: "finite C" and D: "0 < card dealers"
    and le: "card C \<le> privacy_threshold f (card dealers)"
  shows "max 1 (card dealers - 2 * f) \<le> card (dealers - C)"
proof -
  have a: "card dealers - card C \<le> card (dealers - C)" and b: "1 \<le> card (dealers - C)"
    using dealer_outside_coalition[OF fin D le] by blast+
  have "card C \<le> 2 * f" using le by (simp add: privacy_threshold_def)
  then have "card dealers - 2 * f \<le> card dealers - card C" by linarith
  then show ?thesis using a b by simp
qed

end
