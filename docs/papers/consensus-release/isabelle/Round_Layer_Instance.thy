theory Round_Layer_Instance
  imports Round_Layer
begin

text \<open>
  An instance of locale \<open>round_layer\<close>: GF(3329), four seats (f = 1), threshold 3. Seat 0 is
  the dealer, known from the start with pad zero; seats 1, 2 and 3 can be opened. The payload
  is one bit, sealed by adding the key bit.
\<close>

interpretation ex_round_layer: round_layer "\<lambda>j. gf_points 4 ! j" 4 3 "{0}" "{1, 2, 3}"
  "\<lambda>(_ :: unit list) _ (_ :: unit). 0" "\<lambda>(k :: bool) (m :: bool). k \<noteq> m" False True
  by unfold_locales auto

text \<open>The query bound of \<open>layer_secrecy\<close> holds for the adversary that asks nothing.\<close>

lemma "ex_round_layer.qbound (\<lambda>v. Done True) 0 0 0"
  unfolding ex_round_layer.qbound_def ex_round_layer.s0_def by simp

end
