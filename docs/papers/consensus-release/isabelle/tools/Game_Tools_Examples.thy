theory Game_Tools_Examples
  imports Game_Tools
begin

text \<open>One small goal per method of \<open>Game_Tools\<close>. This theory is the regression test of the
  toolkit and the place to look up how a method is called.\<close>

definition g1 :: "nat spmf \<Rightarrow> nat spmf \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "g1 p q D = do { x \<leftarrow> p; y \<leftarrow> q; D x y }"

definition g2 :: "nat spmf \<Rightarrow> nat spmf \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "g2 p q D = do { y \<leftarrow> q; (x, z) \<leftarrow> pair_spmf p (return_spmf y); D x z }"

lemma "g1 p q D = g2 p q D"
  by (game_reorder defs: g1_def g2_def)

lemma "lossless_spmf r \<Longrightarrow> bind_spmf p (\<lambda>x. bind_spmf r (\<lambda>_. D x)) = bind_spmf (map_spmf id p) D"
  by game_nf

lemma
  fixes f g :: "nat \<Rightarrow> bool spmf"
  assumes "\<And>x. spmf (f x) True \<le> spmf (g x) True"
  shows "spmf (bind_spmf p (\<lambda>x. bind_spmf q (\<lambda>y. f (x + y)))) True \<le> spmf (bind_spmf p (\<lambda>x. bind_spmf q (\<lambda>y. g (x + y)))) True"
  by (bound_bind add: assms)

lemma "\<lbrakk> lossless_spmf p; \<And>x. lossless_spmf (f x) \<rbrakk> \<Longrightarrow> lossless_spmf (pair_spmf (bind_spmf p f) (map_spmf Suc p))"
  for p :: "nat spmf" and f :: "nat \<Rightarrow> nat spmf"
  by lossless

definition step :: "nat \<Rightarrow> unit + nat \<Rightarrow> (nat option \<times> nat) spmf" where
  "step s q = (case q of Inl _ \<Rightarrow> return_spmf (None, s) | Inr n \<Rightarrow> return_spmf (Some s, s + n))"

lemma "(y, s') \<in> set_spmf (step s q) \<Longrightarrow> s \<le> s'"
  by (oracle_cases defs: step_def)

end
