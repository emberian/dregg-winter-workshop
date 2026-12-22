theory Conf_Tickets
  imports
    "HOL-Library.Code_Target_Numeral"
    "Consensus_Release_A.Tickets"
begin

text \<open>
  The tree walk of @{theory Consensus_Release_A.GGM} and the ticket cover of
  @{theory Consensus_Release_A.Tickets}, for the tests against src/master.rs and
  src/tickets.rs of pqtr-sched.
\<close>

section \<open>Puncturing, at the free tree\<close>

text \<open>
  The model's tree is over any length-doubling function G. In the free tree a node is its
  path from the root, and G appends a bit. What puncturing keeps in any tree is the nodes at
  the paths it keeps in the free tree (\<open>punct_free\<close>), so the test compares the code's stored
  positions with the free tree's and the code's stored values with its own walk to them.
\<close>

global_interpretation free: ggm "return_spmf []" "\<lambda>s. (s @ [False], s @ [True])" "return_spmf ()" "\<lambda>(_ :: unit) _. ()"
  defines free_child = free.child and free_node = free.node and free_punct = free.punct .

context ggm
begin

lemma punct_free: "punct (node s0 q) p = map (node s0) (free_punct q p)"
proof (induction p arbitrary: q)
  case Nil
  show ?case by simp
next
  case (Cons b bs)
  have "node s0 (q @ [b]) = child (node s0 q) b" for b by (simp add: node_append)
  then show ?case using Cons[of "q @ [b]"] by (simp add: free.child_def)
qed

theorem punct_is_free_paths: "punct s p = map (node s) (free_punct [] p)"
  using punct_free[of s "[]" p] by simp

end

section \<open>Entry points\<close>

definition bits_in :: "integer list \<Rightarrow> bool list" where "bits_in = map (\<lambda>b. b \<noteq> 0)"
definition bits_out :: "bool list \<Rightarrow> integer list" where "bits_out = map (\<lambda>b. if b then 1 else 0)"

definition conf_punct :: "integer list \<Rightarrow> integer list list" where
  "conf_punct p = map bits_out (free_punct [] (bits_in p))"

definition conf_diverge :: "integer list \<Rightarrow> integer list \<Rightarrow> bool" where
  "conf_diverge q p = diverge (bits_in q) (bits_in p)"

definition conf_bitsof :: "integer \<Rightarrow> integer \<Rightarrow> integer list" where
  "conf_bitsof d j = bits_out (bitsof (nat_of_integer d) (nat_of_integer j))"

text \<open>The cover of the included tickets S in a space of depth d.\<close>
definition conf_cover :: "integer \<Rightarrow> integer list \<Rightarrow> integer list list" where
  "conf_cover d S = map bits_out (cover (nat_of_integer d) (\<lambda>j. integer_of_nat j \<in> set S))"

end
