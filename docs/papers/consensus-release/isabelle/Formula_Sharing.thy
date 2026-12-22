theory Formula_Sharing
  imports
    Primitives
    "Polynomial_Interpolation.Lagrange_Interpolation"
begin

text \<open>
  The access structures of pqtr-sched (src/policy.rs): monotone formulas of threshold gates
  over atoms (an atom is one member of one roster). A gate with k of c children shares its
  secret with a polynomial of degree k-1 evaluated at c distinct nonzero points; a child gate
  shares what it receives; the root receives the message key. Nodes are named by their path
  from the root (the code numbers gates and leaves in preorder, which names the same nodes).
\<close>

datatype 'a formula = Atom 'a | Gate nat "'a formula list"

primrec sat :: "'a set \<Rightarrow> 'a formula \<Rightarrow> bool" where
  "sat A (Atom a) = (a \<in> A)"
| "sat A (Gate k fs) = (k \<le> length (filter (\<lambda>i. map (sat A) fs ! i) [0..<length fs]))"

lemma sat_Gate: "sat A (Gate k fs) \<longleftrightarrow> k \<le> length (filter (\<lambda>i. sat A (fs ! i)) [0..<length fs])"
proof -
  have "filter ((!) (map (sat A) fs)) [0..<length fs] = filter (\<lambda>i. sat A (fs ! i)) [0..<length fs]"
    by (rule filter_cong) simp_all
  then show ?thesis by simp
qed

declare sat.simps(2) [simp del]

primrec leaf_paths :: "'a formula \<Rightarrow> nat list list" where
  "leaf_paths (Atom a) = [[]]"
| "leaf_paths (Gate k fs) = concat (map (\<lambda>i. map (Cons i) (map leaf_paths fs ! i)) [0..<length fs])"

lemma leaf_paths_Gate:
  "p \<in> set (leaf_paths (Gate k fs)) \<longleftrightarrow> (\<exists>i q. p = i # q \<and> i < length fs \<and> q \<in> set (leaf_paths (fs ! i)))"
proof
  assume "p \<in> set (leaf_paths (Gate k fs))"
  then obtain i where "i < length fs" "p \<in> set (map (Cons i) (map leaf_paths fs ! i))" by auto
  then show "\<exists>i q. p = i # q \<and> i < length fs \<and> q \<in> set (leaf_paths (fs ! i))" by auto
next
  assume "\<exists>i q. p = i # q \<and> i < length fs \<and> q \<in> set (leaf_paths (fs ! i))"
  then obtain i q where iq: "p = i # q" "i < length fs" "q \<in> set (leaf_paths (fs ! i))" by blast
  then have "p \<in> set (map (Cons i) (map leaf_paths fs ! i))" by simp
  then have "\<exists>j\<in>set [0..<length fs]. p \<in> set (map (Cons j) (map leaf_paths fs ! j))"
    using iq(2) by (intro bexI[of _ i]) simp_all
  then show "p \<in> set (leaf_paths (Gate k fs))" by simp
qed

declare leaf_paths.simps(2) [simp del]

primrec atom_at :: "'a formula \<Rightarrow> nat list \<Rightarrow> 'a" where
  "atom_at (Atom a) p = a"
| "atom_at (Gate k fs) p = (case p of [] \<Rightarrow> undefined | i # q \<Rightarrow> (map atom_at fs ! i) q)"

lemma atom_at_Gate [simp]: "i < length fs \<Longrightarrow> atom_at (Gate k fs) (i # q) = atom_at (fs ! i) q"
  by simp

declare atom_at.simps(2) [simp del]

section \<open>Interpolation at zero\<close>

definition interp :: "('f::field \<times> ('m \<Rightarrow> 'f)) list \<Rightarrow> 'm \<Rightarrow> 'f" where
  "interp pts = (\<lambda>m. poly (lagrange_interpolation_poly (map (\<lambda>(x, y). (x, y m)) pts)) 0)"

lemma interp_shamir:
  fixes xs :: "'f::field list"
  assumes "distinct xs" "length cs < length xs"
  shows "interp (map (\<lambda>x. (x, shamir_eval s cs x)) xs) = s"
proof
  fix m
  define P where "P = Poly (s m # map (\<lambda>c. c m) cs)"
  define xy where "xy = map (\<lambda>x. (x, poly P x)) xs"
  define L where "L = lagrange_interpolation_poly xy"
  have fst: "map fst xy = xs" by (simp add: xy_def o_def)
  have d: "distinct (map fst xy)" using assms(1) by (simp add: fst)
  have mem: "(x, poly P x) \<in> set xy" if "x \<in> set xs" for x using that by (auto simp add: xy_def)
  have Lx: "poly L x = poly P x" if "x \<in> set xs" for x
    unfolding L_def by (rule lagrange_interpolation_poly[OF d refl mem[OF that]])
  have degL: "degree L \<le> length xs - 1"
    using degree_lagrange_interpolation_poly[of xy] by (simp add: L_def xy_def)
  have degP: "degree P \<le> length cs"
    using degree_Poly_less[of "s m # map (\<lambda>c. c m) cs"] by (simp add: P_def)
  have "L = P"
  proof (rule ccontr)
    assume "L \<noteq> P"
    then have nz: "L - P \<noteq> 0" by simp
    have "card {x. poly (L - P) x = 0} \<le> degree (L - P)" using nz by (rule poly_roots_degree)
    moreover have "degree (L - P) \<le> length xs - 1"
      using degL degP assms(2) by (intro degree_diff_le) auto
    moreover have "set xs \<subseteq> {x. poly (L - P) x = 0}" using Lx by auto
    then have "card (set xs) \<le> card {x. poly (L - P) x = 0}"
      using poly_roots_finite[OF nz] by (intro card_mono)
    moreover have "card (set xs) = length xs" using assms(1) by (rule distinct_card)
    moreover have "0 < length xs" using assms(2) by auto
    ultimately show False by linarith
  qed
  have "map (\<lambda>(x, y). (x, y m)) (map (\<lambda>x. (x, shamir_eval s cs x)) xs) = xy"
    by (simp add: xy_def P_def shamir_eval_def)
  then have "interp (map (\<lambda>x. (x, shamir_eval s cs x)) xs) m = poly L 0" by (simp add: interp_def L_def)
  also have "\<dots> = poly P 0" using \<open>L = P\<close> by simp
  also have "\<dots> = s m" by (simp add: P_def)
  finally show "interp (map (\<lambda>x. (x, shamir_eval s cs x)) xs) m = s m" .
qed

lemma take_filter_props:
  assumes "k \<le> length (filter P [0..<n])"
  shows "length (take k (filter P [0..<n])) = k" "distinct (take k (filter P [0..<n]))"
    "\<And>i. i \<in> set (take k (filter P [0..<n])) \<Longrightarrow> i < n \<and> P i"
  using assms by (auto dest: in_set_takeD)

section \<open>Sequencing independent samplers\<close>

primrec seqs :: "'x spmf list \<Rightarrow> 'x list spmf" where
  "seqs [] = return_spmf []"
| "seqs (p # ps) = do { x \<leftarrow> p; xs \<leftarrow> seqs ps; return_spmf (x # xs) }"

lemma seqs_map_spmf:
  "seqs (map (\<lambda>x. map_spmf (F x) (P x)) xs)
   = map_spmf (\<lambda>ys. map (\<lambda>(x, y). F x y) (zip xs ys)) (seqs (map P xs))"
  by (induction xs) (simp_all add: map_spmf_conv_bind_spmf bind_spmf_assoc)

lemma seqs_length: "ys \<in> set_spmf (seqs ps) \<Longrightarrow> length ys = length ps"
  by (induction ps arbitrary: ys) auto

lemma lossless_seqs: "(\<And>p. p \<in> set ps \<Longrightarrow> lossless_spmf p) \<Longrightarrow> lossless_spmf (seqs ps)"
  by (induction ps) auto

section \<open>Coefficients for every gate\<close>

text \<open>A coefficient assignment maps each gate (by path) to its list of nonconstant
  coefficient vectors. \<open>rcoef f\<close> samples k-1 independent uniform vectors for every k-gate.\<close>

definition cglue :: "'c \<Rightarrow> (nat list \<Rightarrow> 'c) list \<Rightarrow> nat list \<Rightarrow> 'c" where
  "cglue c subs g = (case g of [] \<Rightarrow> c | i # q \<Rightarrow> (subs ! i) q)"

primrec rcoef :: "'a formula \<Rightarrow> (nat list \<Rightarrow> ('m \<Rightarrow> 'f) list) spmf" where
  "rcoef (Atom a) = return_spmf (\<lambda>g. [])"
| "rcoef (Gate k fs) = do {
     cs \<leftarrow> iid (k - 1) (spmf_of_set UNIV);
     subs \<leftarrow> seqs (map rcoef fs);
     return_spmf (cglue cs subs) }"

lemma lossless_rcoef: "lossless_spmf (rcoef f :: (nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f::finite) list) spmf)"
proof (induction f)
  case (Atom a) show ?case by simp
next
  case (Gate k fs)
  have "finite (UNIV :: ('m \<Rightarrow> 'f) set)" by simp
  then show ?case using Gate.IH by (auto intro!: lossless_seqs lossless_iid simp add: lossless_spmf_of_set)
qed

text \<open>What a set A of opened atoms sees of a share assignment: the shares at leaves whose
  atom is in A.\<close>

definition view :: "'a set \<Rightarrow> 'a formula \<Rightarrow> (nat list \<Rightarrow> 's::zero) \<Rightarrow> nat list \<Rightarrow> 's" where
  "view A f sh = (\<lambda>p. if p \<in> set (leaf_paths f) \<and> atom_at f p \<in> A then sh p else 0)"

section \<open>Sharing along a formula\<close>

locale formula_sharing =
  fixes pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
  assumes pt_inj: "inj_on pt {..<N}" and pt_nz: "i < N \<Longrightarrow> pt i \<noteq> 0"
begin

text \<open>Well-formed: every gate has 1 \<le> k \<le> fan-out \<le> N (Compiled::new checks this).\<close>

primrec wf :: "'a formula \<Rightarrow> bool" where
  "wf (Atom a) = True"
| "wf (Gate k fs) = (1 \<le> k \<and> k \<le> length fs \<and> length fs \<le> N \<and> list_all (\<lambda>b. b) (map wf fs))"

text \<open>\<open>dist f s \<rho> p\<close> is the secret arriving at the node with path p when the root secret is s
  and gate g uses the coefficients \<open>\<rho> g\<close> (Compiled::distribute).\<close>

primrec dist :: "'a formula \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> (nat list \<Rightarrow> ('m \<Rightarrow> 'f) list) \<Rightarrow> nat list \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "dist (Atom a) s \<rho> p = s"
| "dist (Gate k fs) s \<rho> p = (case p of [] \<Rightarrow> s
     | i # q \<Rightarrow> (map dist fs ! i) (shamir_eval s (take (k - 1) (\<rho> [])) (pt i)) (\<lambda>g. \<rho> (i # g)) q)"

lemma dist_Gate_Nil [simp]: "dist (Gate k fs) s \<rho> [] = s" by simp

lemma dist_Gate_Cons [simp]:
  "i < length fs \<Longrightarrow> dist (Gate k fs) s \<rho> (i # q)
     = dist (fs ! i) (shamir_eval s (take (k - 1) (\<rho> [])) (pt i)) (\<lambda>g. \<rho> (i # g)) q"
  by simp

declare dist.simps(2) [simp del]

text \<open>Reconstruction from the leaves of the atoms in A: at each gate take the first k
  satisfied children and interpolate (Compiled::plan and Compiled::reconstruct).\<close>

primrec recon :: "'a set \<Rightarrow> 'a formula \<Rightarrow> (nat list \<Rightarrow> ('m \<Rightarrow> 'f)) \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "recon A (Atom a) sh = sh []"
| "recon A (Gate k fs) sh = interp (map (\<lambda>i. (pt i, (map (recon A) fs ! i) (\<lambda>q. sh (i # q))))
     (take k (filter (\<lambda>i. sat A (fs ! i)) [0..<length fs])))"

text \<open>Correctness: if the shares at the leaves of A are the distributed ones and A satisfies
  the formula, reconstruction returns the root secret, whatever the coefficients were.\<close>

theorem recon_dist:
  assumes "wf f" "sat A f"
    and "\<And>p. p \<in> set (leaf_paths f) \<Longrightarrow> atom_at f p \<in> A \<Longrightarrow> sh p = dist f s \<rho> p"
  shows "recon A f sh = s"
  using assms
proof (induction f arbitrary: s \<rho> sh)
  case (Atom a)
  then show ?case using Atom.prems(3)[of "[]"] by simp
next
  case (Gate k fs)
  let ?n = "length fs"
  let ?P = "\<lambda>i. sat A (fs ! i)"
  define js where "js = take k (filter ?P [0..<?n])"
  define cs where "cs = take (k - 1) (\<rho> [])"
  from Gate.prems(1) have k: "1 \<le> k" "k \<le> ?n" "?n \<le> N" and wfs: "\<And>f. f \<in> set fs \<Longrightarrow> wf f"
    by (auto simp add: list_all_iff)
  from Gate.prems(2) have enough: "k \<le> length (filter ?P [0..<?n])" by (simp add: sat_Gate)
  have js: "length js = k" "distinct js" "\<And>i. i \<in> set js \<Longrightarrow> i < ?n \<and> ?P i"
    unfolding js_def using take_filter_props[OF enough] by blast+
  have child: "recon A (fs ! i) (\<lambda>q. sh (i # q)) = shamir_eval s cs (pt i)" if "i \<in> set js" for i
  proof (rule Gate.IH)
    show "fs ! i \<in> set fs" using js(3)[OF that] by simp
    then show "wf (fs ! i)" by (rule wfs)
    show "sat A (fs ! i)" using js(3)[OF that] by simp
    fix q assume q: "q \<in> set (leaf_paths (fs ! i))" "atom_at (fs ! i) q \<in> A"
    have "sh (i # q) = dist (Gate k fs) s \<rho> (i # q)"
      by (rule Gate.prems(3)) (use q js(3)[OF that] in \<open>auto simp add: leaf_paths_Gate\<close>)
    then show "sh (i # q) = dist (fs ! i) (shamir_eval s cs (pt i)) (\<lambda>g. \<rho> (i # g)) q"
      using js(3)[OF that] by (simp add: cs_def)
  qed
  have eq1: "map (\<lambda>i. (pt i, (map (recon A) fs ! i) (\<lambda>q. sh (i # q)))) js
      = map (\<lambda>x. (x, shamir_eval s cs x)) (map pt js)"
    using child js(3) by (auto simp add: o_def)
  have "set js \<subseteq> {..<N}" using js(3) k(3) by fastforce
  then have "inj_on pt (set js)" by (rule inj_on_subset[OF pt_inj])
  then have dpt: "distinct (map pt js)" using js(2) by (simp add: distinct_map)
  have len: "length cs < length (map pt js)" using js(1) k(1) by (simp add: cs_def)
  have "recon A (Gate k fs) sh = interp (map (\<lambda>i. (pt i, (map (recon A) fs ! i) (\<lambda>q. sh (i # q)))) js)"
    by (simp add: js_def)
  also have "\<dots> = interp (map (\<lambda>x. (x, shamir_eval s cs x)) (map pt js))" by (simp only: eq1)
  also have "\<dots> = s" using dpt len by (rule interp_shamir)
  finally show ?case .
qed

text \<open>Privacy: if the opened atoms A do not satisfy the formula, the distribution of the
  shares A sees does not depend on the root secret. The coefficients are uniform and
  independent per gate.\<close>

theorem share_private:
  fixes s s' :: "'m::finite \<Rightarrow> 'f"
  assumes "wf f" "\<not> sat A f"
  shows "map_spmf (\<lambda>\<rho>. view A f (dist f s \<rho>)) (rcoef f) = map_spmf (\<lambda>\<rho>. view A f (dist f s' \<rho>)) (rcoef f)"
  using assms
proof (induction f arbitrary: s s')
  case (Atom a)
  then show ?case by (simp add: view_def)
next
  case (Gate k fs)
  let ?n = "length fs"
  let ?U = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  define d where "d = k - 1"
  define xs where "xs = map pt [0..<?n]"
  define js where "js = filter (\<lambda>i. sat A (fs ! i)) [0..<?n]"
  define W where "W = (\<lambda>i (y :: 'm \<Rightarrow> 'f). map_spmf (\<lambda>\<rho>. view A (fs ! i) (dist (fs ! i) y \<rho>)) (rcoef (fs ! i)))"
  define Glue where "Glue = (\<lambda>(vs :: (nat list \<Rightarrow> 'm \<Rightarrow> 'f) list) p.
     case p of [] \<Rightarrow> 0 | i # q \<Rightarrow> if i < length vs then (vs ! i) q else 0)"
  define msk where "msk = (\<lambda>ys :: ('m \<Rightarrow> 'f) list. map (\<lambda>i. if sat A (fs ! i) then ys ! i else 0) [0..<?n])"
  define T where "T = (\<lambda>zs. map_spmf Glue (seqs (map (\<lambda>i. W i (zs ! i)) [0..<?n])))"
  define hh where "hh = (\<lambda>zs :: ('m \<Rightarrow> 'f) list.
     map (\<lambda>i. case map_of (zip js zs) i of Some z \<Rightarrow> z | None \<Rightarrow> 0) [0..<?n])"
  from Gate.prems(1) have k: "1 \<le> k" "k \<le> ?n" "?n \<le> N" and wfs: "\<And>f. f \<in> set fs \<Longrightarrow> wf f"
    by (auto simp add: list_all_iff)
  from Gate.prems(2) have few: "length js < k" by (simp add: sat_Gate js_def)
  have W0: "W i y = W i 0" if "i < ?n" "\<not> sat A (fs ! i)" for i y
    unfolding W_def using that by (intro Gate.IH) (auto intro: wfs)
  have key: "view A (Gate k fs) (dist (Gate k fs) s0 (cglue cs subs))
      = Glue (map (\<lambda>(i, \<rho>'). view A (fs ! i) (dist (fs ! i) (shamir_eval s0 cs (pt i)) \<rho>')) (zip [0..<?n] subs))"
    if "length cs = d" "length subs = ?n" for cs subs and s0 :: "'m \<Rightarrow> 'f"
  proof (rule ext)
    fix p
    show "view A (Gate k fs) (dist (Gate k fs) s0 (cglue cs subs)) p
      = Glue (map (\<lambda>(i, \<rho>'). view A (fs ! i) (dist (fs ! i) (shamir_eval s0 cs (pt i)) \<rho>')) (zip [0..<?n] subs)) p"
    proof (cases p)
      case Nil
      then show ?thesis by (simp add: view_def leaf_paths_Gate Glue_def)
    next
      case (Cons i q)
      show ?thesis
      proof (cases "i < ?n")
        case True
        have "(\<lambda>g. cglue cs subs (i # g)) = subs ! i" by (simp add: cglue_def)
        moreover have "cglue cs subs [] = cs" by (simp add: cglue_def)
        ultimately show ?thesis using True Cons that
          by (simp add: view_def leaf_paths_Gate Glue_def d_def)
      next
        case False
        then show ?thesis using Cons that by (simp add: view_def leaf_paths_Gate Glue_def)
      qed
    qed
  qed
  have A: "map_spmf (\<lambda>\<rho>. view A (Gate k fs) (dist (Gate k fs) s0 \<rho>)) (rcoef (Gate k fs))
      = shamir_share xs d s0 \<bind> (\<lambda>ys. T (msk ys))" for s0 :: "'m \<Rightarrow> 'f"
  proof -
    have "map_spmf (\<lambda>\<rho>. view A (Gate k fs) (dist (Gate k fs) s0 \<rho>)) (rcoef (Gate k fs))
        = iid d ?U \<bind> (\<lambda>cs. seqs (map rcoef fs) \<bind> (\<lambda>subs.
            return_spmf (view A (Gate k fs) (dist (Gate k fs) s0 (cglue cs subs)))))"
      by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc d_def)
    also have "\<dots> = iid d ?U \<bind> (\<lambda>cs. seqs (map rcoef fs) \<bind> (\<lambda>subs.
            return_spmf (Glue (map (\<lambda>(i, \<rho>'). view A (fs ! i) (dist (fs ! i) (shamir_eval s0 cs (pt i)) \<rho>')) (zip [0..<?n] subs)))))"
    proof (intro bind_spmf_cong refl)
      fix cs :: "('m \<Rightarrow> 'f) list" and subs :: "(nat list \<Rightarrow> ('m \<Rightarrow> 'f) list) list"
      assume "cs \<in> set_spmf (iid d ?U)" "subs \<in> set_spmf (seqs (map rcoef fs))"
      then have "length cs = d" "length subs = ?n" by (auto dest: set_iid_length seqs_length)
      then show "return_spmf (view A (Gate k fs) (dist (Gate k fs) s0 (cglue cs subs)))
        = return_spmf (Glue (map (\<lambda>(i, \<rho>'). view A (fs ! i) (dist (fs ! i) (shamir_eval s0 cs (pt i)) \<rho>')) (zip [0..<?n] subs)))"
        by (simp add: key)
    qed
    also have "\<dots> = iid d ?U \<bind> (\<lambda>cs. map_spmf Glue (seqs (map (\<lambda>i. W i (shamir_eval s0 cs (pt i))) [0..<?n])))"
    proof -
      have fs: "map (\<lambda>i. rcoef (fs ! i)) [0..<?n] = (map rcoef fs :: (nat list \<Rightarrow> ('m \<Rightarrow> 'f) list) spmf list)"
        by (rule nth_equalityI) simp_all
      show ?thesis
        unfolding W_def seqs_map_spmf fs
        by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
    qed
    also have "\<dots> = iid d ?U \<bind> (\<lambda>cs. T (msk (map (shamir_eval s0 cs) xs)))"
    proof -
      have e: "W i (shamir_eval s0 cs (pt i)) = W i (msk (map (shamir_eval s0 cs) xs) ! i)" if "i < ?n" for i cs
      proof (cases "sat A (fs ! i)")
        case True
        then show ?thesis using that by (simp add: msk_def xs_def)
      next
        case False
        have "msk (map (shamir_eval s0 cs) xs) ! i = 0" using that False by (simp add: msk_def)
        moreover have "W i (shamir_eval s0 cs (pt i)) = W i 0" using that False by (rule W0)
        ultimately show ?thesis by simp
      qed
      have e2: "map (\<lambda>i. W i (shamir_eval s0 cs (pt i))) [0..<?n]
          = map (\<lambda>i. W i (msk (map (shamir_eval s0 cs) xs) ! i)) [0..<?n]" for cs
        by (rule map_cong[OF refl]) (rule e, simp)
      show ?thesis unfolding T_def e2 ..
    qed
    also have "\<dots> = shamir_share xs d s0 \<bind> (\<lambda>ys. T (msk ys))"
      by (simp add: shamir_share_def bind_map_spmf o_def)
    finally show ?thesis .
  qed
  have B: "map_spmf msk (shamir_share xs d s0) = map_spmf hh (iid (length js) ?U)" for s0 :: "'m \<Rightarrow> 'f"
  proof -
    have "inj_on pt (set [0..<?n])" using k(3) by (intro inj_on_subset[OF pt_inj]) auto
    then have x1: "distinct xs" by (simp add: xs_def distinct_map)
    have x2: "0 \<notin> set xs"
    proof
      assume "0 \<in> set xs"
      then obtain i where "i < ?n" "pt i = 0" by (auto simp add: xs_def)
      then show False using pt_nz[of i] k(3) by simp
    qed
    have x3: "length xs = ?n" by (simp add: xs_def)
    have jsp: "distinct js" "set js \<subseteq> {..<?n}" "length js \<le> d" using few by (auto simp add: js_def d_def)
    have dn: "d < ?n" using k by (simp add: d_def)
    have m: "msk ys = hh (map ((!) ys) js)" for ys
      unfolding msk_def hh_def by (rule map_cong[OF refl]) (auto simp add: map_of_zip_map js_def)
    have p: "map_spmf (\<lambda>sh. map ((!) sh) js) (shamir_share xs d s0) = iid (length js) ?U"
      by (rule shamir_shares_uniform[OF x1 x2 x3 dn jsp])
    have m': "msk = (\<lambda>ys. hh (map ((!) ys) js))" by (rule ext) (rule m)
    have "map_spmf msk (shamir_share xs d s0)
        = map_spmf hh (map_spmf (\<lambda>sh. map ((!) sh) js) (shamir_share xs d s0))"
      by (simp add: spmf.map_comp o_def m')
    then show ?thesis by (simp only: p)
  qed
  have C: "shamir_share xs d s0 \<bind> (\<lambda>ys. T (msk ys)) = map_spmf hh (iid (length js) ?U) \<bind> T" for s0 :: "'m \<Rightarrow> 'f"
  proof -
    have "shamir_share xs d s0 \<bind> (\<lambda>ys. T (msk ys)) = map_spmf msk (shamir_share xs d s0) \<bind> T"
      by (simp add: bind_map_spmf o_def)
    then show ?thesis by (simp only: B)
  qed
  show ?case unfolding A C ..
qed

end

end
