theory Libs_Lexorder
  imports "HOL-Library.Product_Lexorder"
begin

text \<open>The lexicographic order on pairs, which a theory of the tree imports, in a theory of its
  own: its instance of \<open>inf\<close> for pairs conflicts with the componentwise one of
  \<open>HOL-Library.Product_Order\<close>, which HOL-Analysis loads, so the two cannot meet in one theory.\<close>

end
