theory Conf_Formula
  imports
    Conf_GF65536
    "Consensus_Release_A.Formula_Sharing"
begin

text \<open>
  Formula sharing of @{theory Consensus_Release_A.Formula_Sharing} at the code's field, with
  the code's coordinates: child i of a gate has the point whose 16-bit code is i + 1.
\<close>

section \<open>The instance\<close>

definition pt16 :: "nat \<Rightarrow> gf16" where "pt16 i = gf16_of_nat (i + 1)"

lemma nat_of_gf16_0: "nat_of_gf16 0 = 0"
  by eval

lemma pt16_inj: "inj_on pt16 {..<65535}"
proof (rule inj_onI)
  fix i j assume i: "i \<in> {..<65535}" and j: "j \<in> {..<65535}" and eq: "pt16 i = pt16 j"
  from eq have "nat_of_gf16 (gf16_of_nat (i + 1)) = nat_of_gf16 (gf16_of_nat (j + 1))"
    by (simp add: pt16_def)
  then show "i = j" using i j by (simp add: nat_of_gf16_of_nat)
qed

lemma pt16_nz: "i < 65535 \<Longrightarrow> pt16 i \<noteq> 0"
proof
  assume i: "i < 65535" and z: "pt16 i = 0"
  from z have "nat_of_gf16 (gf16_of_nat (i + 1)) = 0" by (simp add: pt16_def nat_of_gf16_0)
  then show False using i by (simp add: nat_of_gf16_of_nat)
qed

global_interpretation g16: formula_sharing pt16 65535
  defines g16_wf = g16.wf and g16_dist = g16.dist and g16_recon = g16.recon
  by unfold_locales (rule pt16_inj, rule pt16_nz)

lemma shamir_eval_poly_of_list [code]:
  "shamir_eval s cs x = (\<lambda>m. poly (poly_of_list (s m # map (\<lambda>c. c m) cs)) x)"
  by (simp add: shamir_eval_def poly_of_list_def)

section \<open>Coefficients gate by gate, in preorder\<close>

text \<open>
  The code hands each gate its coefficients by the gate's preorder number
  (\<open>Compiled::distribute\<close>); the model's assignment maps a gate's path to its coefficients.
  \<open>assign f rs\<close> is the assignment that gives the gates of f, in preorder, the lists \<open>rs\<close>.
  The model's sampler \<open>rcoef\<close> is \<open>assign\<close> applied to independent uniform lists, one of
  length k - 1 for each k-gate in preorder.
\<close>

primrec gate_ks :: "'a formula \<Rightarrow> nat list" where
  "gate_ks (Atom a) = []"
| "gate_ks (Gate k fs) = k # concat (map gate_ks fs)"

primrec parts :: "(nat \<times> ('c list \<Rightarrow> 'd)) list \<Rightarrow> 'c list \<Rightarrow> 'd list" where
  "parts [] rs = []"
| "parts (x # xs) rs = snd x (take (fst x) rs) # parts xs (drop (fst x) rs)"

primrec assign :: "'a formula \<Rightarrow> 'c list list \<Rightarrow> nat list \<Rightarrow> 'c list" where
  "assign (Atom a) rs = (\<lambda>g. [])"
| "assign (Gate k fs) rs = cglue (hd rs) (parts (map (\<lambda>f. (length (gate_ks f), assign f)) fs) (tl rs))"

lemma seqs_append: "seqs (ps @ qs) = do { xs \<leftarrow> seqs ps; ys \<leftarrow> seqs qs; return_spmf (xs @ ys) }"
  by (induction ps) (simp_all add: bind_spmf_assoc)

lemma parts_seqs:
  assumes "\<And>f. f \<in> set fs \<Longrightarrow> R f = map_spmf (H f) (seqs (map G (L f)))"
  shows "map_spmf (parts (map (\<lambda>f. (length (L f), H f)) fs)) (seqs (map G (concat (map L fs))))
       = seqs (map R fs)"
  using assms
proof (induction fs)
  case Nil
  then show ?case by simp
next
  case (Cons f fs)
  let ?P = "parts (map (\<lambda>f. (length (L f), H f)) fs)"
  have IH: "map_spmf ?P (seqs (map G (concat (map L fs)))) = seqs (map R fs)"
    by (rule Cons.IH) (simp add: Cons.prems)
  have "map_spmf (parts (map (\<lambda>f. (length (L f), H f)) (f # fs))) (seqs (map G (concat (map L (f # fs)))))
      = do { xs \<leftarrow> seqs (map G (L f)); ys \<leftarrow> seqs (map G (concat (map L fs)));
             return_spmf (H f (take (length (L f)) (xs @ ys)) # ?P (drop (length (L f)) (xs @ ys))) }"
    by (simp add: seqs_append map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = do { xs \<leftarrow> seqs (map G (L f)); ys \<leftarrow> seqs (map G (concat (map L fs)));
             return_spmf (H f xs # ?P ys) }"
    by (intro bind_spmf_cong refl) (auto dest: seqs_length)
  also have "\<dots> = do { x \<leftarrow> map_spmf (H f) (seqs (map G (L f)));
             zs \<leftarrow> map_spmf ?P (seqs (map G (concat (map L fs)))); return_spmf (x # zs) }"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = seqs (map R (f # fs))"
    unfolding IH using Cons.prems[of f] by simp
  finally show ?case .
qed

theorem rcoef_is_assign_of_uniform:
  "(rcoef f :: (nat list \<Rightarrow> ('m \<Rightarrow> 'f) list) spmf)
     = map_spmf (assign f) (seqs (map (\<lambda>k. iid (k - 1) (spmf_of_set UNIV)) (gate_ks f)))"
proof (induction f)
  case (Atom a)
  show ?case by simp
next
  case (Gate k fs)
  let ?G = "\<lambda>k. iid (k - 1) (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set))"
  have sub: "seqs (map rcoef fs)
      = map_spmf (parts (map (\<lambda>f. (length (gate_ks f), assign f)) fs)) (seqs (map ?G (concat (map gate_ks fs))))"
    by (rule parts_seqs[symmetric]) (rule Gate.IH)
  show ?case
    unfolding rcoef.simps sub by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
qed

section \<open>Entry points\<close>

definition g16i :: "integer \<Rightarrow> gf16" where "g16i i = gf16_of_nat (nat_of_integer i)"
definition g16o :: "gf16 \<Rightarrow> integer" where "g16o x = integer_of_nat (nat_of_gf16 x)"

definition vec16 :: "integer list \<Rightarrow> nat \<Rightarrow> gf16" where "vec16 ys = (\<lambda>m. g16i (ys ! m))"
definition unvec16 :: "nat \<Rightarrow> (nat \<Rightarrow> gf16) \<Rightarrow> integer list" where
  "unvec16 w v = map (\<lambda>m. g16o (v m)) [0..<w]"

definition conf_g16_add :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_g16_add a b = g16o (g16i a + g16i b)"
definition conf_g16_mul :: "integer \<Rightarrow> integer \<Rightarrow> integer" where "conf_g16_mul a b = g16o (g16i a * g16i b)"
definition conf_g16_inv :: "integer \<Rightarrow> integer" where "conf_g16_inv a = g16o (inverse (g16i a))"

text \<open>The inverses of the elements with codes lo, ..., lo + n - 1.\<close>
definition conf_g16_inv_range :: "integer \<Rightarrow> integer \<Rightarrow> integer list" where
  "conf_g16_inv_range lo n = map (\<lambda>i. g16o (inverse (gf16_of_nat i))) [nat_of_integer lo..<nat_of_integer lo + nat_of_integer n]"

definition conf_g16_shamir_eval :: "integer list \<Rightarrow> integer list list \<Rightarrow> integer \<Rightarrow> integer list" where
  "conf_g16_shamir_eval s cs x = unvec16 (length s) (shamir_eval (vec16 s) (map vec16 cs) (g16i x))"

definition conf_g16_interp :: "integer \<Rightarrow> (integer \<times> integer list) list \<Rightarrow> integer list" where
  "conf_g16_interp w pts = unvec16 (nat_of_integer w) (interp (map (\<lambda>(x, y). (g16i x, vec16 y)) pts))"

text \<open>An atom is a member of a roster: (roster, position).\<close>
type_synonym atom = "integer \<times> integer"

definition conf_sat :: "atom list \<Rightarrow> atom formula \<Rightarrow> bool" where "conf_sat A f = sat (set A) f"
definition conf_wf :: "atom formula \<Rightarrow> bool" where "conf_wf f = g16_wf f"
definition conf_leaf_paths :: "atom formula \<Rightarrow> integer list list" where
  "conf_leaf_paths f = map (map integer_of_nat) (leaf_paths f)"
definition conf_leaf_atoms :: "atom formula \<Rightarrow> atom list" where
  "conf_leaf_atoms f = map (atom_at f) (leaf_paths f)"
definition conf_gate_ks :: "atom formula \<Rightarrow> integer list" where
  "conf_gate_ks f = map integer_of_nat (gate_ks f)"

text \<open>The shares at the leaves, in the order of \<open>leaf_paths\<close>, when the root secret is s and the
  gates have, in preorder, the coefficient lists rs.\<close>
definition conf_dist :: "atom formula \<Rightarrow> integer list \<Rightarrow> integer list list list \<Rightarrow> integer list list" where
  "conf_dist f s rs = map (\<lambda>p. unvec16 (length s) (g16_dist f (vec16 s) (assign f (map (map vec16) rs)) p))
     (leaf_paths f)"

text \<open>Reconstruction from the atoms A, the leaves holding \<open>shares\<close> in the order of \<open>leaf_paths\<close>.\<close>
definition conf_recon :: "integer \<Rightarrow> atom list \<Rightarrow> atom formula \<Rightarrow> integer list list \<Rightarrow> integer list" where
  "conf_recon w A f shares = unvec16 (nat_of_integer w)
     (g16_recon (set A) f (\<lambda>p. case map_of (zip (leaf_paths f) shares) p of Some v \<Rightarrow> vec16 v | None \<Rightarrow> (\<lambda>_. 0)))"

end
