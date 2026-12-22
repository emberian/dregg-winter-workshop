theory Cascade_Instances
  imports Cascade_Whole Recipient_Multi Leaf_Instances
begin

text \<open>
  Locale \<open>cascade\<close> of theory Cascade_Whole has an instance: the trivial primitives of
  \<open>ex_mixer\<close> (theory Leaf_Instances), one mixer before the honest one and one after it.
  Theory Recipient_Multi adds no locale; its statements are in \<open>recipient_cca\<close>, interpreted
  here with one-bit messages (the body is the message) so that they are instantiated too.
\<close>

interpretation ex_cascade_whole: cascade
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>(_ :: unit) (_ :: unit). ()" "\<lambda>(_ :: unit) (_ :: unit) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "\<lambda>(_ :: unit) (_ :: unit) (b :: unit). b" "\<lambda>_ :: unit. ()" "()" "\<lambda>m :: unit. m"
  "return_spmf ()" "\<lambda>(_ :: unit) (_ :: unit) (_ :: nat). ()" "\<lambda>_ :: unit \<times> unit. ()" "\<lambda>_ :: unit. ()" 1 1
  by (unfold_locales; simp add: UNIV_unit spmf_of_set_singleton)

interpretation ex_recipient_multi: recipient_cca
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>(_ :: unit) (_ :: unit). ()" "\<lambda>(_ :: unit) (_ :: unit) (m :: bool). m" "return_spmf ()" "\<lambda>_ _. True"
  "\<lambda>(_ :: unit) (_ :: unit) (b :: bool). b"
  by unfold_locales (simp_all add: UNIV_unit spmf_of_set_singleton)

text \<open>The bounds for them, as closed statements.\<close>

lemmas ex_cascade_bound = ex_cascade_whole.cascade_unlinkable_layer
lemmas ex_recipient_multi_bound = ex_recipient_multi.recipient_multi_cca

end
