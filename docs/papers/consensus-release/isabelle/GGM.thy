theory GGM
  imports Primitives
begin

text \<open>
  The puncturable master of pqtr-sched (src/master.rs). A member holds one 32-byte master. A
  node's two children are the two halves of X(``pqtr/v2/ggm'' || node): a length-doubling
  generator G. The seed of a tag is X(``pqtr/v2/seed'' || leaf node || member || tag): a second
  generator E, labelled by the atom (member and tag), applied to the node at the tag's path.

  A shape is a finite cut through the binary tree below one node. At a \<open>Tip a\<close> the node is
  expanded to the seed of atom a; at a \<open>Cut\<close> the node value itself is output. The frontier
  theorem says that for a uniform root all outputs of a shape together are indistinguishable
  from independent values: uniform nodes at the cuts, fresh seeds at the tips. The bound is an
  explicit sum: one advantage against G per inner node of the shape and one against E per tip.

  Forward security is the instance where the shape is the spine to a punctured prefix: the cuts
  beside the spine are exactly what \<open>Master::puncture_prefix\<close> keeps of a fresh master, and
  the seeds below the prefix are independent of them.
\<close>

datatype 'a shape = Cut | Tip 'a | Bin "'a shape" "'a shape"

primrec tips :: "'a shape \<Rightarrow> 'a list" where
  "tips Cut = []"
| "tips (Tip a) = [a]"
| "tips (Bin l r) = tips l @ tips r"

primrec tipsF :: "'a shape list \<Rightarrow> 'a list" where
  "tipsF [] = []"
| "tipsF (t # ts) = tips t @ tipsF ts"

text \<open>The spine to a path (False is the first half, the code's bit 0), cuts beside it.\<close>

primrec spine :: "bool list \<Rightarrow> 'a shape \<Rightarrow> 'a shape" where
  "spine [] t = t"
| "spine (b # bs) t = (if b then Bin Cut (spine bs t) else Bin (spine bs t) Cut)"

lemma tips_spine [simp]: "tips (spine p t) = tips t"
  by (induction p) simp_all

text \<open>Outputs are listed left to right: a node value at a cut, an atom with its seed at a tip.
  \<open>lefts\<close> collects the node values, \<open>sdu\<close> writes the seeds into a seed assignment.\<close>

primrec lefts :: "('x + 'y) list \<Rightarrow> 'x list" where
  "lefts [] = []"
| "lefts (z # zs) = (case z of Inl x \<Rightarrow> x # lefts zs | Inr y \<Rightarrow> lefts zs)"

primrec sdu :: "('x + 'a \<times> 'y) list \<Rightarrow> ('a \<Rightarrow> 'y) \<Rightarrow> ('a \<Rightarrow> 'y)" where
  "sdu [] g = g"
| "sdu (z # zs) g = (case z of Inl x \<Rightarrow> sdu zs g | Inr p \<Rightarrow> (sdu zs g)(fst p := snd p))"

lemma lefts_append [simp]: "lefts (xs @ ys) = lefts xs @ lefts ys"
  by (induction xs) (auto split: sum.split)

lemma sdu_append [simp]: "sdu (xs @ ys) g = sdu xs (sdu ys g)"
  by (induction xs) (auto split: sum.split)

section \<open>Sampling a function point by point, starting from a given function\<close>

primrec sampa :: "('x \<Rightarrow> 'y spmf) \<Rightarrow> 'x list \<Rightarrow> ('x \<Rightarrow> 'y) \<Rightarrow> ('x \<Rightarrow> 'y) spmf" where
  "sampa f [] g = return_spmf g"
| "sampa f (x # xs) g = do { y \<leftarrow> f x; g' \<leftarrow> sampa f xs g; return_spmf (g'(x := y)) }"

lemma sampf_sampa: "sampf f xs = sampa f xs (\<lambda>_. undefined)"
  by (induction xs) simp_all

lemma sampa_append: "sampa f (xs @ ys) g = bind_spmf (sampa f ys g) (\<lambda>g'. sampa f xs g')"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have "sampa f ((x # xs) @ ys) g
      = bind_spmf (f x) (\<lambda>y. bind_spmf (sampa f ys g) (\<lambda>g0. bind_spmf (sampa f xs g0) (\<lambda>g'. return_spmf (g'(x := y)))))"
    by (simp add: Cons.IH bind_spmf_assoc)
  also have "\<dots> = bind_spmf (sampa f ys g) (\<lambda>g0. bind_spmf (f x) (\<lambda>y. bind_spmf (sampa f xs g0) (\<lambda>g'. return_spmf (g'(x := y)))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (sampa f ys g) (\<lambda>g'. sampa f (x # xs) g')"
    by (rule bind_spmf_cong[OF refl]) simp
  finally show ?case .
qed

section \<open>The tree\<close>

locale ggm =
  fixes node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and seed_gen :: "'seed spmf"
    and E :: "'a \<Rightarrow> 's \<Rightarrow> 'seed"
begin

text \<open>The two assumptions. G on a uniform node against two independent uniform nodes; E for
  atom a on a uniform node against a fresh seed.\<close>

definition prg_adv :: "('s \<times> 's \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "prg_adv \<D> = \<bar>spmf (bind_spmf node_gen (\<lambda>s. \<D> (G s))) True
     - spmf (bind_spmf node_gen (\<lambda>x. bind_spmf node_gen (\<lambda>y. \<D> (x, y)))) True\<bar>"

definition exp_adv :: "'a \<Rightarrow> ('seed \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "exp_adv a \<D> = \<bar>spmf (bind_spmf node_gen (\<lambda>s. \<D> (E a s))) True - spmf (bind_spmf seed_gen \<D>) True\<bar>"

text \<open>The code's walk: \<open>child\<close>, \<open>descend\<close> and the seed of an atom at a path.\<close>

definition child :: "'s \<Rightarrow> bool \<Rightarrow> 's" where
  "child s b = (if b then snd (G s) else fst (G s))"

primrec node :: "'s \<Rightarrow> bool list \<Rightarrow> 's" where
  "node s [] = s"
| "node s (b # bs) = node (child s b) bs"

text \<open>What \<open>Master::puncture_prefix\<close> keeps of a fresh master s for the prefix p: at every
  depth the sibling of the node on the path.\<close>

primrec punct :: "'s \<Rightarrow> bool list \<Rightarrow> 's list" where
  "punct s [] = []"
| "punct s (b # bs) = child s (\<not> b) # punct (child s b) bs"

text \<open>The outputs of a shape below the node s, the same with independent values, and the
  bound.\<close>

primrec ev :: "'a shape \<Rightarrow> 's \<Rightarrow> ('s + 'a \<times> 'seed) list" where
  "ev Cut s = [Inl s]"
| "ev (Tip a) s = [Inr (a, E a s)]"
| "ev (Bin l r) s = ev l (fst (G s)) @ ev r (snd (G s))"

primrec idl :: "'a shape \<Rightarrow> ('s + 'a \<times> 'seed) list spmf" where
  "idl Cut = map_spmf (\<lambda>s. [Inl s]) node_gen"
| "idl (Tip a) = map_spmf (\<lambda>\<sigma>. [Inr (a, \<sigma>)]) seed_gen"
| "idl (Bin l r) = bind_spmf (idl l) (\<lambda>xs. bind_spmf (idl r) (\<lambda>ys. return_spmf (xs @ ys)))"

primrec gb :: "'a shape \<Rightarrow> (('s + 'a \<times> 'seed) list \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "gb Cut \<D> = 0"
| "gb (Tip a) \<D> = exp_adv a (\<lambda>\<sigma>. \<D> [Inr (a, \<sigma>)])"
| "gb (Bin l r) \<D> = prg_adv (\<lambda>(x, y). \<D> (ev l x @ ev r y))
     + gb l (\<lambda>xs. bind_spmf node_gen (\<lambda>y. \<D> (xs @ ev r y)))
     + gb r (\<lambda>ys. bind_spmf (idl l) (\<lambda>xs. \<D> (xs @ ys)))"

theorem frontier:
  "\<bar>spmf (bind_spmf node_gen (\<lambda>s. \<D> (ev t s))) True - spmf (bind_spmf (idl t) \<D>) True\<bar> \<le> gb t \<D>"
proof (induction t arbitrary: \<D>)
  case Cut
  show ?case by (simp add: bind_map_spmf o_def)
next
  case (Tip a)
  show ?case by (simp add: exp_adv_def bind_map_spmf o_def)
next
  case (Bin l r)
  let ?D1 = "\<lambda>xs. bind_spmf node_gen (\<lambda>y. \<D> (xs @ ev r y))"
  let ?D2 = "\<lambda>ys. bind_spmf (idl l) (\<lambda>xs. \<D> (xs @ ys))"
  let ?P0 = "bind_spmf node_gen (\<lambda>s. \<D> (ev (Bin l r) s))"
  let ?P1 = "bind_spmf node_gen (\<lambda>x. ?D1 (ev l x))"
  let ?P2 = "bind_spmf (idl l) ?D1"
  let ?P3 = "bind_spmf (idl (Bin l r)) \<D>"
  have a: "\<bar>spmf ?P0 True - spmf ?P1 True\<bar> = prg_adv (\<lambda>(x, y). \<D> (ev l x @ ev r y))"
    by (simp add: prg_adv_def split_def)
  have b: "\<bar>spmf ?P1 True - spmf ?P2 True\<bar> \<le> gb l ?D1"
    by (rule Bin.IH(1)[of ?D1])
  have P2: "?P2 = bind_spmf node_gen (\<lambda>y. ?D2 (ev r y))"
    by (rule bind_commute_spmf)
  have P3: "?P3 = bind_spmf (idl r) ?D2"
  proof -
    have "?P3 = bind_spmf (idl l) (\<lambda>xs. bind_spmf (idl r) (\<lambda>ys. \<D> (xs @ ys)))"
      by (simp add: bind_spmf_assoc)
    also have "\<dots> = bind_spmf (idl r) ?D2" by (rule bind_commute_spmf)
    finally show ?thesis .
  qed
  have c: "\<bar>spmf ?P2 True - spmf ?P3 True\<bar> \<le> gb r ?D2"
    unfolding P2 P3 by (rule Bin.IH(2)[of ?D2])
  show ?case using a b c by simp
qed

section \<open>Several members: one independent master per tree\<close>

primrec evF :: "'a shape list \<Rightarrow> ('s + 'a \<times> 'seed) list spmf" where
  "evF [] = return_spmf []"
| "evF (t # ts) = bind_spmf node_gen (\<lambda>s. bind_spmf (evF ts) (\<lambda>ys. return_spmf (ev t s @ ys)))"

primrec idlF :: "'a shape list \<Rightarrow> ('s + 'a \<times> 'seed) list spmf" where
  "idlF [] = return_spmf []"
| "idlF (t # ts) = bind_spmf (idl t) (\<lambda>xs. bind_spmf (idlF ts) (\<lambda>ys. return_spmf (xs @ ys)))"

primrec gbF :: "'a shape list \<Rightarrow> (('s + 'a \<times> 'seed) list \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "gbF [] \<D> = 0"
| "gbF (t # ts) \<D> = gb t (\<lambda>xs. bind_spmf (evF ts) (\<lambda>ys. \<D> (xs @ ys)))
     + gbF ts (\<lambda>ys. bind_spmf (idl t) (\<lambda>xs. \<D> (xs @ ys)))"

theorem forest:
  "\<bar>spmf (bind_spmf (evF ts) \<D>) True - spmf (bind_spmf (idlF ts) \<D>) True\<bar> \<le> gbF ts \<D>"
proof (induction ts arbitrary: \<D>)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  let ?D1 = "\<lambda>xs. bind_spmf (evF ts) (\<lambda>ys. \<D> (xs @ ys))"
  let ?D2 = "\<lambda>ys. bind_spmf (idl t) (\<lambda>xs. \<D> (xs @ ys))"
  have P0: "bind_spmf (evF (t # ts)) \<D> = bind_spmf node_gen (\<lambda>s. ?D1 (ev t s))"
    by (simp add: bind_spmf_assoc)
  have P1: "bind_spmf (idl t) ?D1 = bind_spmf (evF ts) ?D2"
    by (rule bind_commute_spmf)
  have P2: "bind_spmf (idlF (t # ts)) \<D> = bind_spmf (idlF ts) ?D2"
  proof -
    have "bind_spmf (idlF (t # ts)) \<D> = bind_spmf (idl t) (\<lambda>xs. bind_spmf (idlF ts) (\<lambda>ys. \<D> (xs @ ys)))"
      by (simp add: bind_spmf_assoc)
    also have "\<dots> = bind_spmf (idlF ts) ?D2" by (rule bind_commute_spmf)
    finally show ?thesis .
  qed
  have a: "\<bar>spmf (bind_spmf node_gen (\<lambda>s. ?D1 (ev t s))) True - spmf (bind_spmf (idl t) ?D1) True\<bar> \<le> gb t ?D1"
    by (rule frontier[of ?D1 t])
  have b: "\<bar>spmf (bind_spmf (evF ts) ?D2) True - spmf (bind_spmf (idlF ts) ?D2) True\<bar> \<le> gbF ts ?D2"
    by (rule Cons.IH[of ?D2])
  show ?case unfolding P0 P2 using a b unfolding P1 by simp
qed

section \<open>The independent values, taken apart\<close>

text \<open>In the ideal experiment the node values at the cuts and the seeds at the tips are
  independent, and the seeds are fresh: one sample of \<open>seed_gen\<close> per tip.\<close>

primrec auxI :: "'a shape \<Rightarrow> 's list spmf" where
  "auxI Cut = map_spmf (\<lambda>s. [s]) node_gen"
| "auxI (Tip a) = return_spmf []"
| "auxI (Bin l r) = bind_spmf (auxI l) (\<lambda>xs. bind_spmf (auxI r) (\<lambda>ys. return_spmf (xs @ ys)))"

primrec auxIF :: "'a shape list \<Rightarrow> 's list spmf" where
  "auxIF [] = return_spmf []"
| "auxIF (t # ts) = bind_spmf (auxI t) (\<lambda>xs. bind_spmf (auxIF ts) (\<lambda>ys. return_spmf (xs @ ys)))"

lemma idl_split:
  "bind_spmf (idl t) (\<lambda>zs. C (lefts zs) (sdu zs g))
   = bind_spmf (auxI t) (\<lambda>aux. bind_spmf (sampa (\<lambda>_. seed_gen) (tips t) g) (\<lambda>g'. C aux g'))"
proof (induction t arbitrary: C g)
  case Cut
  show ?case by (simp add: bind_map_spmf o_def)
next
  case (Tip a)
  show ?case by (simp add: bind_map_spmf o_def bind_spmf_assoc)
next
  case (Bin l r)
  let ?Sl = "\<lambda>g. sampa (\<lambda>_. seed_gen) (tips l) g" and ?Sr = "sampa (\<lambda>_. seed_gen) (tips r) g"
  have "bind_spmf (idl (Bin l r)) (\<lambda>zs. C (lefts zs) (sdu zs g))
      = bind_spmf (idl l) (\<lambda>xs. bind_spmf (idl r) (\<lambda>ys. C (lefts xs @ lefts ys) (sdu xs (sdu ys g))))"
    by (simp add: bind_spmf_assoc)
  also have "\<dots> = bind_spmf (idl l) (\<lambda>xs. bind_spmf (auxI r) (\<lambda>b. bind_spmf ?Sr (\<lambda>g'. C (lefts xs @ b) (sdu xs g'))))"
  proof (rule bind_spmf_cong[OF refl])
    fix xs
    show "bind_spmf (idl r) (\<lambda>ys. C (lefts xs @ lefts ys) (sdu xs (sdu ys g)))
        = bind_spmf (auxI r) (\<lambda>b. bind_spmf ?Sr (\<lambda>g'. C (lefts xs @ b) (sdu xs g')))"
      by (rule Bin.IH(2)[where C = "\<lambda>b g'. C (lefts xs @ b) (sdu xs g')" and g = g])
  qed
  also have "\<dots> = bind_spmf (auxI r) (\<lambda>b. bind_spmf (idl l) (\<lambda>xs. bind_spmf ?Sr (\<lambda>g'. C (lefts xs @ b) (sdu xs g'))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (auxI r) (\<lambda>b. bind_spmf ?Sr (\<lambda>g'. bind_spmf (idl l) (\<lambda>xs. C (lefts xs @ b) (sdu xs g'))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (auxI r) (\<lambda>b. bind_spmf ?Sr (\<lambda>g'. bind_spmf (auxI l) (\<lambda>a. bind_spmf (?Sl g') (\<lambda>g''. C (a @ b) g''))))"
  proof (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl])
    fix b g'
    show "bind_spmf (idl l) (\<lambda>xs. C (lefts xs @ b) (sdu xs g'))
        = bind_spmf (auxI l) (\<lambda>a. bind_spmf (?Sl g') (\<lambda>g''. C (a @ b) g''))"
      by (rule Bin.IH(1)[where C = "\<lambda>a g''. C (a @ b) g''" and g = g'])
  qed
  also have "\<dots> = bind_spmf (auxI r) (\<lambda>b. bind_spmf (auxI l) (\<lambda>a. bind_spmf ?Sr (\<lambda>g'. bind_spmf (?Sl g') (\<lambda>g''. C (a @ b) g''))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (auxI l) (\<lambda>a. bind_spmf (auxI r) (\<lambda>b. bind_spmf ?Sr (\<lambda>g'. bind_spmf (?Sl g') (\<lambda>g''. C (a @ b) g''))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (auxI (Bin l r)) (\<lambda>aux. bind_spmf (sampa (\<lambda>_. seed_gen) (tips (Bin l r)) g) (\<lambda>g'. C aux g'))"
    by (simp add: bind_spmf_assoc sampa_append)
  finally show ?case .
qed

lemma idlF_split:
  "bind_spmf (idlF ts) (\<lambda>zs. C (lefts zs) (sdu zs g))
   = bind_spmf (auxIF ts) (\<lambda>aux. bind_spmf (sampa (\<lambda>_. seed_gen) (tipsF ts) g) (\<lambda>g'. C aux g'))"
proof (induction ts arbitrary: C g)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  let ?Sl = "\<lambda>g. sampa (\<lambda>_. seed_gen) (tips t) g" and ?Sr = "sampa (\<lambda>_. seed_gen) (tipsF ts) g"
  have "bind_spmf (idlF (t # ts)) (\<lambda>zs. C (lefts zs) (sdu zs g))
      = bind_spmf (idl t) (\<lambda>xs. bind_spmf (idlF ts) (\<lambda>ys. C (lefts xs @ lefts ys) (sdu xs (sdu ys g))))"
    by (simp add: bind_spmf_assoc)
  also have "\<dots> = bind_spmf (idl t) (\<lambda>xs. bind_spmf (auxIF ts) (\<lambda>b. bind_spmf ?Sr (\<lambda>g'. C (lefts xs @ b) (sdu xs g'))))"
  proof (rule bind_spmf_cong[OF refl])
    fix xs
    show "bind_spmf (idlF ts) (\<lambda>ys. C (lefts xs @ lefts ys) (sdu xs (sdu ys g)))
        = bind_spmf (auxIF ts) (\<lambda>b. bind_spmf ?Sr (\<lambda>g'. C (lefts xs @ b) (sdu xs g')))"
      by (rule Cons.IH[where C = "\<lambda>b g'. C (lefts xs @ b) (sdu xs g')" and g = g])
  qed
  also have "\<dots> = bind_spmf (auxIF ts) (\<lambda>b. bind_spmf (idl t) (\<lambda>xs. bind_spmf ?Sr (\<lambda>g'. C (lefts xs @ b) (sdu xs g'))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (auxIF ts) (\<lambda>b. bind_spmf ?Sr (\<lambda>g'. bind_spmf (idl t) (\<lambda>xs. C (lefts xs @ b) (sdu xs g'))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (auxIF ts) (\<lambda>b. bind_spmf ?Sr (\<lambda>g'. bind_spmf (auxI t) (\<lambda>a. bind_spmf (?Sl g') (\<lambda>g''. C (a @ b) g''))))"
  proof (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl])
    fix b g'
    show "bind_spmf (idl t) (\<lambda>xs. C (lefts xs @ b) (sdu xs g'))
        = bind_spmf (auxI t) (\<lambda>a. bind_spmf (?Sl g') (\<lambda>g''. C (a @ b) g''))"
      by (rule idl_split[where C = "\<lambda>a g''. C (a @ b) g''" and g = g'])
  qed
  also have "\<dots> = bind_spmf (auxIF ts) (\<lambda>b. bind_spmf (auxI t) (\<lambda>a. bind_spmf ?Sr (\<lambda>g'. bind_spmf (?Sl g') (\<lambda>g''. C (a @ b) g''))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (auxI t) (\<lambda>a. bind_spmf (auxIF ts) (\<lambda>b. bind_spmf ?Sr (\<lambda>g'. bind_spmf (?Sl g') (\<lambda>g''. C (a @ b) g''))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (auxIF (t # ts)) (\<lambda>aux. bind_spmf (sampa (\<lambda>_. seed_gen) (tipsF (t # ts)) g) (\<lambda>g'. C aux g'))"
    by (simp add: bind_spmf_assoc sampa_append)
  finally show ?case .
qed

text \<open>With further atoms \<open>rest\<close> whose seeds are fresh anyway (members outside the forest), the
  ideal experiment is: node values at the cuts, and one fresh seed per atom.\<close>

corollary idlF_seeds:
  "bind_spmf (idlF ts) (\<lambda>zs. bind_spmf (sampf (\<lambda>_. seed_gen) rest) (\<lambda>g. C (lefts zs) (sdu zs g)))
   = bind_spmf (auxIF ts) (\<lambda>aux. bind_spmf (sampf (\<lambda>_. seed_gen) (tipsF ts @ rest)) (\<lambda>sd. C aux sd))"
proof -
  let ?R = "sampf (\<lambda>_. seed_gen) rest"
  have "bind_spmf (idlF ts) (\<lambda>zs. bind_spmf ?R (\<lambda>g. C (lefts zs) (sdu zs g)))
      = bind_spmf ?R (\<lambda>g. bind_spmf (idlF ts) (\<lambda>zs. C (lefts zs) (sdu zs g)))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf ?R (\<lambda>g. bind_spmf (auxIF ts) (\<lambda>aux. bind_spmf (sampa (\<lambda>_. seed_gen) (tipsF ts) g) (\<lambda>g'. C aux g')))"
    by (rule bind_spmf_cong[OF refl]) (rule idlF_split)
  also have "\<dots> = bind_spmf (auxIF ts) (\<lambda>aux. bind_spmf ?R (\<lambda>g. bind_spmf (sampa (\<lambda>_. seed_gen) (tipsF ts) g) (\<lambda>g'. C aux g')))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (auxIF ts) (\<lambda>aux. bind_spmf (sampf (\<lambda>_. seed_gen) (tipsF ts @ rest)) (\<lambda>sd. C aux sd))"
    by (simp add: sampf_sampa sampa_append bind_spmf_assoc)
  finally show ?thesis .
qed

section \<open>Puncturing\<close>

text \<open>The cuts of the spine to p are the punctured state for p, and below p the shape sees
  the node at p.\<close>

lemma spine_lefts: "mset (lefts (ev (spine p t) s)) = mset (punct s p) + mset (lefts (ev t (node s p)))"
  by (induction p arbitrary: s) (simp_all add: child_def)

lemma spine_seeds: "sdu (ev (spine p t) s) g = sdu (ev t (node s p)) g"
  by (induction p arbitrary: s) (simp_all add: child_def)

text \<open>
  Forward security of puncturing. A fresh master s is punctured at the prefix p (a lane, or a
  single tag). On one side: the state the member keeps (\<open>punct s p\<close>, with the cuts of t, in
  tree order) and the seeds of all atoms below p. On the other side: node values and seeds that
  are sampled independently, the seeds fresh. No test C tells them apart better than the
  bound, which is one advantage against G per bit of p, plus those of the shape t below p.
  So the state after puncturing determines nothing about the punctured seeds, and any of
  those seeds that were released determine nothing about the others.
\<close>

theorem puncture_forward_secure:
  "\<bar>spmf (bind_spmf node_gen (\<lambda>s. C (lefts (ev (spine p t) s)) (sdu (ev t (node s p)) g))) True
    - spmf (bind_spmf (auxI (spine p t)) (\<lambda>aux. bind_spmf (sampa (\<lambda>_. seed_gen) (tips t) g) (\<lambda>sd. C aux sd))) True\<bar>
   \<le> gb (spine p t) (\<lambda>zs. C (lefts zs) (sdu zs g))"
proof -
  have e1: "bind_spmf (idl (spine p t)) (\<lambda>zs. C (lefts zs) (sdu zs g))
      = bind_spmf (auxI (spine p t)) (\<lambda>aux. bind_spmf (sampa (\<lambda>_. seed_gen) (tips t) g) (\<lambda>sd. C aux sd))"
    using idl_split[where t = "spine p t" and C = C and g = g] by simp
  have e2: "bind_spmf node_gen (\<lambda>s. C (lefts (ev (spine p t) s)) (sdu (ev (spine p t) s) g))
      = bind_spmf node_gen (\<lambda>s. C (lefts (ev (spine p t) s)) (sdu (ev t (node s p)) g))"
    by (simp add: spine_seeds)
  show ?thesis
    using frontier[of "\<lambda>zs. C (lefts zs) (sdu zs g)" "spine p t"] unfolding e1 e2 .
qed

end

end
