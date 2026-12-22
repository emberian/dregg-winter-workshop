theory Row_Select
  imports Threshold_MLKEM_Release.MLKEM_Keygen
begin

text \<open>
  Key generation draws N field elements x uniformly from GF(3329), zero included, publishes
  every square x * x, drops the rows whose square is 0 and uses the first k rows that remain;
  the key bits are \<open>gf_bit\<close> of those k values. With fewer than k nonzero rows the attempt is
  discarded.

  This theory shows that on the event that there are enough rows the k selected values are
  independent uniform nonzero elements, independent of the zero pattern and of every row that
  is not selected (\<open>select_rows\<close>), and that their bits are fair coins independent of all N
  published squares (\<open>select_bits_fair\<close>).
\<close>

section \<open>Independent repetition: splitting and membership\<close>

lemma set_iid_elem: "xs \<in> set_spmf (iid k q) \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<in> set_spmf q"
  by (induction k arbitrary: xs) auto

lemma iid_append: "iid (a + b) p = iid a p \<bind> (\<lambda>xs. iid b p \<bind> (\<lambda>ys. return_spmf (xs @ ys)))"
  by (induction a) simp_all

lemma iid_split:
  assumes "k \<le> c"
  shows "iid c p \<bind> (\<lambda>ts. f (take k ts) (drop k ts)) = iid k p \<bind> (\<lambda>a. iid (c - k) p \<bind> (\<lambda>b. f a b))"
proof -
  have "iid c p \<bind> (\<lambda>ts. f (take k ts) (drop k ts)) = iid (k + (c - k)) p \<bind> (\<lambda>ts. f (take k ts) (drop k ts))"
    using assms by simp
  also have "\<dots> = iid k p \<bind> (\<lambda>a. iid (c - k) p \<bind> (\<lambda>b. f (take k (a @ b)) (drop k (a @ b))))"
    by (simp only: iid_append bind_spmf_assoc return_bind_spmf)
  also have "\<dots> = iid k p \<bind> (\<lambda>a. iid (c - k) p \<bind> (\<lambda>b. f a b))"
  proof (rule bind_spmf_cong[OF refl])
    fix a assume "a \<in> set_spmf (iid k p)"
    then have "length a = k" by (rule set_iid_length)
    then show "iid (c - k) p \<bind> (\<lambda>b. f (take k (a @ b)) (drop k (a @ b))) = iid (c - k) p \<bind> (\<lambda>b. f a b)"
      by simp
  qed
  finally show ?thesis .
qed

section \<open>Merging two lists along a pattern\<close>

text \<open>\<open>merge pat ts fs\<close> walks along \<open>pat\<close> and takes the next element of \<open>ts\<close> at a True and the next
  element of \<open>fs\<close> at a False. It is the inverse of splitting a list by a predicate.\<close>

primrec merge :: "bool list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "merge [] ts fs = []"
| "merge (b # bs) ts fs = (if b then hd ts # merge bs (tl ts) fs else hd fs # merge bs ts (tl fs))"

lemma merge_map_filter:
  "merge (map P xs) (map g (filter P xs)) (map g (filter (\<lambda>x. \<not> P x) xs)) = map g xs"
  by (induction xs) simp_all

lemma merge_filter: "merge (map P xs) (filter P xs) (filter (\<lambda>x. \<not> P x) xs) = xs"
  by (induction xs) simp_all

lemma merge_split:
  assumes "length ts = length (filter id pat)" "length fs = length (filter Not pat)"
    and "\<forall>t\<in>set ts. P t" "\<forall>f\<in>set fs. \<not> P f"
  shows "map P (merge pat ts fs) = pat \<and> filter P (merge pat ts fs) = ts
       \<and> filter (\<lambda>r. \<not> P r) (merge pat ts fs) = fs"
  using assms
proof (induction pat arbitrary: ts fs)
  case Nil
  then show ?case by simp
next
  case (Cons b pat)
  show ?case
  proof (cases b)
    case True
    with Cons.prems(1) obtain t ts' where ts: "ts = t # ts'" by (cases ts) auto
    have "map P (merge pat ts' fs) = pat \<and> filter P (merge pat ts' fs) = ts'
        \<and> filter (\<lambda>r. \<not> P r) (merge pat ts' fs) = fs"
      by (rule Cons.IH) (use Cons.prems ts True in auto)
    then show ?thesis using Cons.prems(3) ts True by simp
  next
    case False
    with Cons.prems(2) obtain f fs' where fs: "fs = f # fs'" by (cases fs) auto
    have "map P (merge pat ts fs') = pat \<and> filter P (merge pat ts fs') = ts
        \<and> filter (\<lambda>r. \<not> P r) (merge pat ts fs') = fs'"
      by (rule Cons.IH) (use Cons.prems fs False in auto)
    then show ?thesis using Cons.prems(4) fs False by simp
  qed
qed

section \<open>Independent draws from a mixture\<close>

text \<open>N independent draws from the mixture "draw b from \<open>pB\<close>, then draw from \<open>pT\<close> if b and from
  \<open>pF\<close> otherwise" are: N independent draws of the pattern, then independent draws from \<open>pT\<close> for
  the True positions and from \<open>pF\<close> for the False positions, merged along the pattern. Nothing
  is assumed lossless.\<close>

definition fill :: "'a spmf \<Rightarrow> 'a spmf \<Rightarrow> bool list \<Rightarrow> 'a list spmf" where
  "fill pT pF pat = iid (length (filter id pat)) pT \<bind> (\<lambda>ts. iid (length (filter Not pat)) pF \<bind> (\<lambda>fs.
     return_spmf (merge pat ts fs)))"

lemma fill_Cons:
  "fill pT pF (b # pat) = (if b then pT else pF) \<bind> (\<lambda>x. map_spmf (Cons x) (fill pT pF pat))"
proof (cases b)
  case True
  then show ?thesis by (simp add: fill_def map_spmf_conv_bind_spmf)
next
  case False
  have "fill pT pF (False # pat)
      = iid (length (filter id pat)) pT \<bind> (\<lambda>ts. pF \<bind> (\<lambda>x. iid (length (filter Not pat)) pF \<bind> (\<lambda>fs.
          return_spmf (x # merge pat ts fs))))"
    by (simp add: fill_def)
  also have "\<dots> = pF \<bind> (\<lambda>x. iid (length (filter id pat)) pT \<bind> (\<lambda>ts. iid (length (filter Not pat)) pF \<bind> (\<lambda>fs.
          return_spmf (x # merge pat ts fs))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = pF \<bind> (\<lambda>x. map_spmf (Cons x) (fill pT pF pat))"
    by (simp add: fill_def map_spmf_conv_bind_spmf)
  finally show ?thesis using False by simp
qed

lemma mix_iid_fill: "iid N (pB \<bind> (\<lambda>b. if b then pT else pF)) = iid N pB \<bind> (\<lambda>pat. fill pT pF pat)"
proof (induction N)
  case 0
  show ?case by (simp add: fill_def)
next
  case (Suc N)
  have "iid (Suc N) (pB \<bind> (\<lambda>b. if b then pT else pF))
      = pB \<bind> (\<lambda>b. (if b then pT else pF) \<bind> (\<lambda>x. iid N pB \<bind> (\<lambda>pat. map_spmf (Cons x) (fill pT pF pat))))"
    by (simp add: Suc.IH map_spmf_conv_bind_spmf)
  also have "\<dots> = pB \<bind> (\<lambda>b. iid N pB \<bind> (\<lambda>pat. (if b then pT else pF) \<bind> (\<lambda>x. map_spmf (Cons x) (fill pT pF pat))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = pB \<bind> (\<lambda>b. iid N pB \<bind> (\<lambda>pat. fill pT pF (b # pat)))"
    by (simp only: fill_Cons)
  also have "\<dots> = iid (Suc N) pB \<bind> (\<lambda>pat. fill pT pF pat)"
    by simp
  finally show ?case .
qed

lemma mix_iid:
  "iid N (pB \<bind> (\<lambda>b. if b then pT else pF))
   = iid N pB \<bind> (\<lambda>pat. iid (length (filter id pat)) pT \<bind> (\<lambda>ts. iid (length (filter Not pat)) pF \<bind> (\<lambda>fs.
       return_spmf (merge pat ts fs))))"
  by (simp only: mix_iid_fill fill_def[abs_def])

text \<open>Selection from a mixture whose two components are told apart by a predicate P. The first
  k draws that satisfy P, the remaining draws that satisfy P, and the draws that do not are
  independent given the pattern, and the first k are k independent draws from \<open>pT\<close>.\<close>

lemma mix_select:
  fixes g :: "bool list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'b spmf"
  assumes T: "\<And>t. t \<in> set_spmf pT \<Longrightarrow> P t" and F: "\<And>f. f \<in> set_spmf pF \<Longrightarrow> \<not> P f"
  shows "iid N (pB \<bind> (\<lambda>b. if b then pT else pF)) \<bind> (\<lambda>rows.
           if k \<le> length (filter P rows)
           then g (map P rows) (take k (filter P rows)) (drop k (filter P rows)) (filter (\<lambda>r. \<not> P r) rows)
           else return_pmf None)
       = iid N pB \<bind> (\<lambda>pat.
           if k \<le> length (filter id pat)
           then iid k pT \<bind> (\<lambda>sel. iid (length (filter id pat) - k) pT \<bind> (\<lambda>rest.
                  iid (length (filter Not pat)) pF \<bind> (\<lambda>fs. g pat sel rest fs)))
           else return_pmf None)"
    (is "?lhs = ?rhs")
proof -
  define body where "body = (\<lambda>rows.
      if k \<le> length (filter P rows)
      then g (map P rows) (take k (filter P rows)) (drop k (filter P rows)) (filter (\<lambda>r. \<not> P r) rows)
      else return_pmf None)"
  have inner: "iid (length (filter id pat)) pT \<bind> (\<lambda>ts. iid (length (filter Not pat)) pF \<bind> (\<lambda>fs. body (merge pat ts fs)))
      = (if k \<le> length (filter id pat)
         then iid k pT \<bind> (\<lambda>sel. iid (length (filter id pat) - k) pT \<bind> (\<lambda>rest.
                iid (length (filter Not pat)) pF \<bind> (\<lambda>fs. g pat sel rest fs)))
         else return_pmf None)" for pat
  proof -
    let ?c = "length (filter id pat)" and ?d = "length (filter Not pat)"
    have "iid ?c pT \<bind> (\<lambda>ts. iid ?d pF \<bind> (\<lambda>fs. body (merge pat ts fs)))
        = iid ?c pT \<bind> (\<lambda>ts. iid ?d pF \<bind> (\<lambda>fs.
            if k \<le> ?c then g pat (take k ts) (drop k ts) fs else return_pmf None))"
    proof (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl])
      fix ts fs
      assume ts: "ts \<in> set_spmf (iid ?c pT)" and fs: "fs \<in> set_spmf (iid ?d pF)"
      have lt: "length ts = ?c" using ts by (rule set_iid_length)
      have lf: "length fs = ?d" using fs by (rule set_iid_length)
      have pt: "\<forall>t\<in>set ts. P t" using set_iid_elem[OF ts] T by blast
      have pf: "\<forall>f\<in>set fs. \<not> P f" using set_iid_elem[OF fs] F by blast
      note m = merge_split[OF lt lf pt pf]
      show "body (merge pat ts fs) = (if k \<le> ?c then g pat (take k ts) (drop k ts) fs else return_pmf None)"
        by (simp add: body_def m lt)
    qed
    also have "\<dots> = (if k \<le> ?c then iid ?c pT \<bind> (\<lambda>ts. iid ?d pF \<bind> (\<lambda>fs. g pat (take k ts) (drop k ts) fs))
                     else return_pmf None)"
      by (cases "k \<le> ?c") simp_all
    also have "\<dots> = (if k \<le> ?c then iid k pT \<bind> (\<lambda>sel. iid (?c - k) pT \<bind> (\<lambda>rest. iid ?d pF \<bind> (\<lambda>fs. g pat sel rest fs)))
                     else return_pmf None)"
      by (cases "k \<le> ?c")
         (simp_all add: iid_split[where f="\<lambda>a b. iid (length (filter Not pat)) pF \<bind> (\<lambda>fs. g pat a b fs)"])
    finally show ?thesis .
  qed
  have "?lhs = iid N (pB \<bind> (\<lambda>b. if b then pT else pF)) \<bind> body"
    unfolding body_def ..
  also have "\<dots> = iid N pB \<bind> (\<lambda>pat. iid (length (filter id pat)) pT \<bind> (\<lambda>ts.
        iid (length (filter Not pat)) pF \<bind> (\<lambda>fs. body (merge pat ts fs))))"
    by (simp only: mix_iid bind_spmf_assoc return_bind_spmf)
  also have "\<dots> = ?rhs"
    by (simp only: inner)
  finally show ?thesis .
qed

section \<open>A uniform draw as a mixture\<close>

lemma spmf_of_set_split:
  assumes fin: "finite A"
  shows "spmf_of_set A = map_spmf P (spmf_of_set A)
      \<bind> (\<lambda>b. if b then spmf_of_set {x \<in> A. P x} else spmf_of_set {x \<in> A. \<not> P x})"
proof (rule spmf_eqI)
  fix x
  let ?T = "{y \<in> A. P y}" and ?F = "{y \<in> A. \<not> P y}"
  have fT: "finite ?T" and fF: "finite ?F" using fin by simp_all
  have pt: "spmf (if P y then spmf_of_set ?T else spmf_of_set ?F) x
      = (if P y then indicator ?T x / card ?T else indicator ?F x / card ?F)" for y
    by (simp add: spmf_of_set)
  have sets: "A \<inter> {y. P y} = ?T" "A \<inter> - {y. P y} = ?F" by auto
  have "spmf (map_spmf P (spmf_of_set A) \<bind> (\<lambda>b. if b then spmf_of_set ?T else spmf_of_set ?F)) x
      = (\<Sum>y\<in>A. spmf (if P y then spmf_of_set ?T else spmf_of_set ?F) x) / card A"
    by (simp add: bind_map_spmf o_def spmf_bind integral_spmf_of_set)
  also have "\<dots> = (\<Sum>y\<in>A. if P y then indicator ?T x / card ?T else indicator ?F x / card ?F) / card A"
    by (simp only: pt)
  also have "\<dots> = (card ?T * (indicator ?T x / card ?T) + card ?F * (indicator ?F x / card ?F)) / card A"
    by (simp only: sum.If_cases[OF fin] sets sum_constant)
  also have "\<dots> = indicator A x / card A"
  proof (cases "x \<in> A")
    case False
    then show ?thesis by (simp add: indicator_def)
  next
    case xA: True
    show ?thesis
    proof (cases "P x")
      case True
      then have "x \<in> ?T" using xA by simp
      then have "card ?T \<noteq> 0" using fT by auto
      then show ?thesis using xA True by (simp add: indicator_def)
    next
      case False
      then have "x \<in> ?F" using xA by simp
      then have "card ?F \<noteq> 0" using fF by auto
      then show ?thesis using xA False by (simp add: indicator_def)
    qed
  qed
  finally have "spmf (map_spmf P (spmf_of_set A) \<bind> (\<lambda>b. if b then spmf_of_set ?T else spmf_of_set ?F)) x
      = indicator A x / card A" .
  then show "spmf (spmf_of_set A) x
      = spmf (map_spmf P (spmf_of_set A) \<bind> (\<lambda>b. if b then spmf_of_set ?T else spmf_of_set ?F)) x"
    by (simp only: spmf_of_set)
qed

text \<open>A uniform element of GF(3329): first decide whether it is nonzero, then draw a uniform
  nonzero element or take 0.\<close>

lemma gf_uniform_mix:
  "spmf_of_set (UNIV :: gf3329 set)
   = map_spmf (\<lambda>x :: gf3329. x \<noteq> 0) (spmf_of_set UNIV) \<bind> (\<lambda>b. if b then spmf_of_set gf_units else return_spmf 0)"
proof -
  have a: "{x \<in> (UNIV :: gf3329 set). x \<noteq> 0} = gf_units" by (auto simp add: gf_units_def)
  have b: "{x \<in> (UNIV :: gf3329 set). \<not> x \<noteq> 0} = {0}" by auto
  have "spmf_of_set (UNIV :: gf3329 set) = map_spmf (\<lambda>x :: gf3329. x \<noteq> 0) (spmf_of_set UNIV)
      \<bind> (\<lambda>b. if b then spmf_of_set {x \<in> UNIV. x \<noteq> 0} else spmf_of_set {x \<in> UNIV. \<not> x \<noteq> 0})"
    by (rule spmf_of_set_split) simp
  then show ?thesis unfolding a b spmf_of_set_singleton .
qed

section \<open>Row selection\<close>

text \<open>A row is a field element with an attachment (its sharing randomness) drawn from an
  arbitrary \<open>q\<close>, independently of the element. \<open>nz_pat\<close> is the distribution of "the element is
  nonzero", \<open>unit_row q\<close> a row with a uniform nonzero element, \<open>zero_row q\<close> a row with element 0.\<close>

definition nzr :: "gf3329 \<times> 'a \<Rightarrow> bool" where "nzr r \<longleftrightarrow> fst r \<noteq> 0"

definition nz_pat :: "bool spmf" where
  "nz_pat = map_spmf (\<lambda>x :: gf3329. x \<noteq> 0) (spmf_of_set UNIV)"

definition unit_row :: "'a spmf \<Rightarrow> (gf3329 \<times> 'a) spmf" where
  "unit_row q = pair_spmf (spmf_of_set gf_units) q"

definition zero_row :: "'a spmf \<Rightarrow> (gf3329 \<times> 'a) spmf" where
  "zero_row q = pair_spmf (return_spmf 0) q"

lemma gf_uniform_nz_pat:
  "spmf_of_set (UNIV :: gf3329 set) = nz_pat \<bind> (\<lambda>b. if b then spmf_of_set gf_units else return_spmf 0)"
  unfolding nz_pat_def by (rule gf_uniform_mix)

lemma row_mix:
  "pair_spmf (spmf_of_set (UNIV :: gf3329 set)) q = nz_pat \<bind> (\<lambda>b. if b then unit_row q else zero_row q)"
proof -
  have "pair_spmf (spmf_of_set (UNIV :: gf3329 set)) q
      = pair_spmf (nz_pat \<bind> (\<lambda>b. if b then spmf_of_set gf_units else return_spmf 0)) q"
    by (simp only: gf_uniform_nz_pat)
  also have "\<dots> = nz_pat \<bind> (\<lambda>b. pair_spmf (if b then spmf_of_set gf_units else return_spmf 0) q)"
    by (simp only: pair_spmf_alt_def bind_spmf_assoc)
  also have "\<dots> = nz_pat \<bind> (\<lambda>b. if b then unit_row q else zero_row q)"
    by (rule bind_spmf_cong[OF refl]) (simp add: unit_row_def zero_row_def)
  finally show ?thesis .
qed

text \<open>The whole draw is carried by the pattern, the nonzero rows and the zero rows.\<close>

lemma rows_merge: "rs = merge (map nzr rs) (filter nzr rs) (filter (\<lambda>r. \<not> nzr r) rs)"
  by (rule merge_filter[symmetric])

text \<open>
  Draw N rows. If at least k of them are nonzero, output the pattern, the first k nonzero rows,
  the other nonzero rows and the zero rows; otherwise fail. This is the same as: draw the
  pattern; if it has at least k True positions, draw k rows with uniform nonzero elements for
  the selection, independently the remaining nonzero rows and the zero rows. So on the success
  event the selected rows are k independent rows with uniform nonzero elements, independent of
  the pattern and of all other rows.
\<close>

theorem select_rows:
  fixes q :: "'a spmf"
  shows "iid N (pair_spmf (spmf_of_set (UNIV :: gf3329 set)) q) \<bind> (\<lambda>rows. let nz = filter nzr rows in
       if k \<le> length nz then return_spmf (map nzr rows, take k nz, drop k nz, filter (\<lambda>r. \<not> nzr r) rows)
       else return_pmf None)
   = iid N nz_pat \<bind> (\<lambda>pat. let c = length (filter id pat) in
       if k \<le> c then iid k (unit_row q) \<bind> (\<lambda>sel :: (gf3329 \<times> 'a) list.
            iid (c - k) (unit_row q) \<bind> (\<lambda>rest :: (gf3329 \<times> 'a) list.
            iid (length (filter Not pat)) (zero_row q) \<bind> (\<lambda>fs :: (gf3329 \<times> 'a) list.
            return_spmf (pat, sel, rest, fs))))
       else return_pmf None)"
  unfolding Let_def row_mix
proof (rule mix_select[where P="nzr :: gf3329 \<times> 'a \<Rightarrow> bool"
      and g="\<lambda>pat sel rest fs. return_spmf (pat, sel, rest, fs)"])
  fix t
  assume "t \<in> set_spmf (unit_row q)"
  then show "nzr t" by (auto simp add: unit_row_def nzr_def gf_units_def)
next
  fix f
  assume "f \<in> set_spmf (zero_row q)"
  then show "\<not> nzr f" by (auto simp add: zero_row_def nzr_def)
qed

section \<open>The bits of the selected rows\<close>

text \<open>For k uniform nonzero elements, the bits are fair coins independent of the squares:
  @{thm [source] gf_mpc_keygen_exact} in the form used below.\<close>

lemma bits_fresh:
  "iid k (spmf_of_set gf_units) \<bind> (\<lambda>sel. h (map (\<lambda>x. x * x) sel) (map gf_bit sel))
   = iid k (spmf_of_set gf_units) \<bind> (\<lambda>sel. iid k coin_spmf \<bind> (\<lambda>bs. h (map (\<lambda>x. x * x) sel) bs))"
proof -
  let ?V = "spmf_of_set gf_units" and ?S = "spmf_of_set gf_squares"
  have ex: "map_spmf (\<lambda>xs. (map (\<lambda>x. x * x) xs, map gf_bit xs)) (iid k ?V) = pair_spmf (iid k ?S) (iid k coin_spmf)"
    using gf_mpc_keygen_exact[of "\<lambda>bs. bs" k] by simp
  have "map_spmf (map (\<lambda>x. x * x)) (iid k ?V)
      = map_spmf fst (map_spmf (\<lambda>xs. (map (\<lambda>x. x * x) xs, map gf_bit xs)) (iid k ?V))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf fst (pair_spmf (iid k ?S) (iid k coin_spmf))"
    by (simp only: ex)
  also have "\<dots> = iid k ?S"
    by (simp add: lossless_iid lossless_weight_spmfD)
  finally have sq: "map_spmf (map (\<lambda>x. x * x)) (iid k ?V) = iid k ?S" .
  have "iid k ?V \<bind> (\<lambda>sel. h (map (\<lambda>x. x * x) sel) (map gf_bit sel))
      = map_spmf (\<lambda>xs. (map (\<lambda>x. x * x) xs, map gf_bit xs)) (iid k ?V) \<bind> (\<lambda>(ss, bs). h ss bs)"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = pair_spmf (iid k ?S) (iid k coin_spmf) \<bind> (\<lambda>(ss, bs). h ss bs)"
    by (simp only: ex)
  also have "\<dots> = iid k ?S \<bind> (\<lambda>ss. iid k coin_spmf \<bind> (\<lambda>bs. h ss bs))"
    by (simp add: pair_spmf_alt_def)
  also have "\<dots> = map_spmf (map (\<lambda>x. x * x)) (iid k ?V) \<bind> (\<lambda>ss. iid k coin_spmf \<bind> (\<lambda>bs. h ss bs))"
    by (simp only: sq)
  also have "\<dots> = iid k ?V \<bind> (\<lambda>sel. iid k coin_spmf \<bind> (\<lambda>bs. h (map (\<lambda>x. x * x) sel) bs))"
    by (simp add: bind_map_spmf o_def)
  finally show ?thesis .
qed

text \<open>
  The general statement. The mixture components are told apart by P, and for k draws from \<open>pT\<close>
  the values \<open>bit\<close> are fair coins independent of the values \<open>sq\<close> (premise \<open>fresh\<close>). Let \<open>V\<close> be
  any function of the pattern, the \<open>sq\<close> values of the k selected draws, the remaining draws
  that satisfy P and the draws that do not. Then on the success event the bits of the selected
  draws are k fair coins independent of \<open>V\<close>.
\<close>

lemma select_view:
  fixes sq :: "'a \<Rightarrow> 's" and bit :: "'a \<Rightarrow> bool"
    and V :: "bool list \<Rightarrow> 's list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'v"
    and pB :: "bool spmf"
  assumes T: "\<And>t. t \<in> set_spmf pT \<Longrightarrow> P t" and F: "\<And>f. f \<in> set_spmf pF \<Longrightarrow> \<not> P f"
    and fresh: "\<And>h :: 's list \<Rightarrow> bool list \<Rightarrow> ('v \<times> bool list) spmf.
        iid k pT \<bind> (\<lambda>sel. h (map sq sel) (map bit sel))
        = iid k pT \<bind> (\<lambda>sel. iid k coin_spmf \<bind> (\<lambda>bs. h (map sq sel) bs))"
  shows "iid N (pB \<bind> (\<lambda>b. if b then pT else pF)) \<bind> (\<lambda>xs.
           if k \<le> length (filter P xs)
           then return_spmf (V (map P xs) (map sq (take k (filter P xs))) (drop k (filter P xs)) (filter (\<lambda>x. \<not> P x) xs),
                             map bit (take k (filter P xs)))
           else return_pmf None)
       = (iid N (pB \<bind> (\<lambda>b. if b then pT else pF)) \<bind> (\<lambda>xs.
           if k \<le> length (filter P xs)
           then return_spmf (V (map P xs) (map sq (take k (filter P xs))) (drop k (filter P xs)) (filter (\<lambda>x. \<not> P x) xs))
           else return_pmf None))
         \<bind> (\<lambda>v :: 'v. iid k coin_spmf \<bind> (\<lambda>bs :: bool list. return_spmf (v, bs)))"
    (is "?lhs = ?rhs")
proof -
  let ?c = "\<lambda>pat :: bool list. length (filter id pat)"
  let ?d = "\<lambda>pat :: bool list. length (filter Not pat)"
  let ?A = "\<lambda>pat. iid k pT \<bind> (\<lambda>sel. iid (?c pat - k) pT \<bind> (\<lambda>rest. iid (?d pat) pF \<bind> (\<lambda>fs.
      return_spmf (V pat (map sq sel) rest fs, map bit sel))))"
  let ?B = "\<lambda>pat. iid k pT \<bind> (\<lambda>sel. iid (?c pat - k) pT \<bind> (\<lambda>rest. iid (?d pat) pF \<bind> (\<lambda>fs.
      return_spmf (V pat (map sq sel) rest fs))))"
  let ?cont = "\<lambda>v :: 'v. iid k coin_spmf \<bind> (\<lambda>bs :: bool list. return_spmf (v, bs))"
  have L: "?lhs = iid N pB \<bind> (\<lambda>pat. if k \<le> ?c pat then ?A pat else return_pmf None)"
    by (rule mix_select[where P=P
          and g="\<lambda>pat sel rest fs. return_spmf (V pat (map sq sel) rest fs, map bit sel)", OF T F])
  have R: "iid N (pB \<bind> (\<lambda>b. if b then pT else pF)) \<bind> (\<lambda>xs.
           if k \<le> length (filter P xs)
           then return_spmf (V (map P xs) (map sq (take k (filter P xs))) (drop k (filter P xs)) (filter (\<lambda>x. \<not> P x) xs))
           else return_pmf None)
      = iid N pB \<bind> (\<lambda>pat. if k \<le> ?c pat then ?B pat else return_pmf None)"
    by (rule mix_select[where P=P
          and g="\<lambda>pat sel rest fs. return_spmf (V pat (map sq sel) rest fs)", OF T F])
  have C: "?A pat = ?B pat \<bind> ?cont" for pat
  proof -
    have "?A pat = iid k pT \<bind> (\<lambda>sel. iid k coin_spmf \<bind> (\<lambda>bs :: bool list. iid (?c pat - k) pT \<bind> (\<lambda>rest. iid (?d pat) pF \<bind> (\<lambda>fs.
        return_spmf (V pat (map sq sel) rest fs, bs)))))"
      by (rule fresh[of "\<lambda>ss bs. iid (length (filter id pat) - k) pT \<bind> (\<lambda>rest.
            iid (length (filter Not pat)) pF \<bind> (\<lambda>fs. return_spmf (V pat ss rest fs, bs)))"])
    also have "\<dots> = iid k pT \<bind> (\<lambda>sel. iid (?c pat - k) pT \<bind> (\<lambda>rest. iid k coin_spmf \<bind> (\<lambda>bs :: bool list. iid (?d pat) pF \<bind> (\<lambda>fs.
        return_spmf (V pat (map sq sel) rest fs, bs)))))"
      by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
    also have "\<dots> = iid k pT \<bind> (\<lambda>sel. iid (?c pat - k) pT \<bind> (\<lambda>rest. iid (?d pat) pF \<bind> (\<lambda>fs. iid k coin_spmf \<bind> (\<lambda>bs :: bool list.
        return_spmf (V pat (map sq sel) rest fs, bs)))))"
      by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule bind_commute_spmf)
    also have "\<dots> = ?B pat \<bind> ?cont"
      by (simp only: bind_spmf_assoc return_bind_spmf)
    finally show ?thesis .
  qed
  have "?lhs = iid N pB \<bind> (\<lambda>pat. if k \<le> ?c pat then ?A pat else return_pmf None)"
    by (rule L)
  also have "\<dots> = iid N pB \<bind> (\<lambda>pat. (if k \<le> ?c pat then ?B pat else return_pmf None) \<bind> ?cont)"
  proof (rule bind_spmf_cong[OF refl])
    fix pat :: "bool list"
    show "(if k \<le> ?c pat then ?A pat else return_pmf None)
        = (if k \<le> ?c pat then ?B pat else return_pmf None) \<bind> ?cont"
    proof (cases "k \<le> ?c pat")
      case True
      then show ?thesis using C[of pat] by (simp only: if_True)
    next
      case False
      then show ?thesis by (simp only: if_False return_None_bind_spmf)
    qed
  qed
  also have "\<dots> = (iid N pB \<bind> (\<lambda>pat. if k \<le> ?c pat then ?B pat else return_pmf None)) \<bind> ?cont"
    by (simp only: bind_spmf_assoc)
  also have "\<dots> = ?rhs"
    by (simp only: R)
  finally show ?thesis .
qed

text \<open>The view "the \<open>sq\<close> values of all N draws, in their original order".\<close>

lemma select_squares:
  fixes sq :: "'a \<Rightarrow> 's" and bit :: "'a \<Rightarrow> bool" and pB :: "bool spmf"
  assumes T: "\<And>t. t \<in> set_spmf pT \<Longrightarrow> P t" and F: "\<And>f. f \<in> set_spmf pF \<Longrightarrow> \<not> P f"
    and fresh: "\<And>h :: 's list \<Rightarrow> bool list \<Rightarrow> ('s list \<times> bool list) spmf.
        iid k pT \<bind> (\<lambda>sel. h (map sq sel) (map bit sel))
        = iid k pT \<bind> (\<lambda>sel. iid k coin_spmf \<bind> (\<lambda>bs. h (map sq sel) bs))"
  shows "iid N (pB \<bind> (\<lambda>b. if b then pT else pF)) \<bind> (\<lambda>xs.
           if k \<le> length (filter P xs) then return_spmf (map sq xs, map bit (take k (filter P xs)))
           else return_pmf None)
       = (iid N (pB \<bind> (\<lambda>b. if b then pT else pF)) \<bind> (\<lambda>xs.
           if k \<le> length (filter P xs) then return_spmf (map sq xs) else return_pmf None))
         \<bind> (\<lambda>ys :: 's list. iid k coin_spmf \<bind> (\<lambda>bs :: bool list. return_spmf (ys, bs)))"
proof -
  have recon: "merge (map P xs) (map sq (take k (filter P xs)) @ map sq (drop k (filter P xs)))
      (map sq (filter (\<lambda>x. \<not> P x) xs)) = map sq xs" for xs
  proof -
    have "map sq (take k (filter P xs)) @ map sq (drop k (filter P xs)) = map sq (filter P xs)"
      by (simp only: map_append[symmetric] append_take_drop_id)
    then show ?thesis by (simp only: merge_map_filter)
  qed
  show ?thesis
    using select_view[where V="\<lambda>pat ss rest fs. merge pat (ss @ map sq rest) (map sq fs)"
        and sq=sq and bit=bit and P=P and pT=pT and pF=pF and pB=pB and N=N and k=k, OF T F fresh]
    unfolding recon .
qed

text \<open>
  The headline. Draw N uniform field elements, publish all N squares (zeros included), and
  take the bits of the first k nonzero elements; fail if there are fewer than k. On the success
  event the bits are k fair coins independent of the list of all N squares.
\<close>

theorem select_bits_fair:
  "iid N (spmf_of_set (UNIV :: gf3329 set)) \<bind> (\<lambda>xs. let nz = filter (\<lambda>x. x \<noteq> 0) xs in
       if k \<le> length nz then return_spmf (map (\<lambda>x. x * x) xs, map gf_bit (take k nz)) else return_pmf None)
   = (iid N (spmf_of_set (UNIV :: gf3329 set)) \<bind> (\<lambda>xs.
       if k \<le> length (filter (\<lambda>x. x \<noteq> 0) xs) then return_spmf (map (\<lambda>x. x * x) xs) else return_pmf None))
     \<bind> (\<lambda>ys :: gf3329 list. iid k coin_spmf \<bind> (\<lambda>bs :: bool list. return_spmf (ys, bs)))"
  unfolding Let_def gf_uniform_nz_pat
proof (rule select_squares[where P="\<lambda>x :: gf3329. x \<noteq> 0" and sq="\<lambda>x :: gf3329. x * x" and bit=gf_bit])
  fix t :: gf3329
  assume "t \<in> set_spmf (spmf_of_set gf_units)"
  then show "t \<noteq> 0" by (simp add: gf_units_def)
next
  fix f :: gf3329
  assume "f \<in> set_spmf (return_spmf 0)"
  then show "\<not> f \<noteq> 0" by simp
next
  fix h :: "gf3329 list \<Rightarrow> bool list \<Rightarrow> (gf3329 list \<times> bool list) spmf"
  show "iid k (spmf_of_set gf_units) \<bind> (\<lambda>sel. h (map (\<lambda>x. x * x) sel) (map gf_bit sel))
      = iid k (spmf_of_set gf_units) \<bind> (\<lambda>sel. iid k coin_spmf \<bind> (\<lambda>bs. h (map (\<lambda>x. x * x) sel) bs))"
    by (rule bits_fresh[where h=h])
qed

text \<open>
  The same with the selected rows identified: the bits are fair coins independent of the zero
  pattern, the squares of the k selected elements, and the values (not only the squares) of
  the nonzero elements that are not selected. The list of all N squares is a function of these
  three (lemma \<open>merge_map_filter\<close>; the squares of the zero rows are 0).
\<close>

theorem select_bits_fair_split:
  "iid N (spmf_of_set (UNIV :: gf3329 set)) \<bind> (\<lambda>xs. let nz = filter (\<lambda>x. x \<noteq> 0) xs in
       if k \<le> length nz
       then return_spmf ((map (\<lambda>x. x \<noteq> 0) xs, map (\<lambda>x. x * x) (take k nz), drop k nz), map gf_bit (take k nz))
       else return_pmf None)
   = (iid N (spmf_of_set (UNIV :: gf3329 set)) \<bind> (\<lambda>xs. let nz = filter (\<lambda>x. x \<noteq> 0) xs in
       if k \<le> length nz
       then return_spmf (map (\<lambda>x. x \<noteq> 0) xs, map (\<lambda>x. x * x) (take k nz), drop k nz)
       else return_pmf None))
     \<bind> (\<lambda>v :: bool list \<times> gf3329 list \<times> gf3329 list.
          iid k coin_spmf \<bind> (\<lambda>bs :: bool list. return_spmf (v, bs)))"
  unfolding Let_def gf_uniform_nz_pat
proof (rule select_view[where P="\<lambda>x :: gf3329. x \<noteq> 0" and sq="\<lambda>x :: gf3329. x * x" and bit=gf_bit
      and V="\<lambda>pat ss rest fs. (pat, ss, rest)"])
  fix t :: gf3329
  assume "t \<in> set_spmf (spmf_of_set gf_units)"
  then show "t \<noteq> 0" by (simp add: gf_units_def)
next
  fix f :: gf3329
  assume "f \<in> set_spmf (return_spmf 0)"
  then show "\<not> f \<noteq> 0" by simp
next
  fix h :: "gf3329 list \<Rightarrow> bool list \<Rightarrow> ((bool list \<times> gf3329 list \<times> gf3329 list) \<times> bool list) spmf"
  show "iid k (spmf_of_set gf_units) \<bind> (\<lambda>sel. h (map (\<lambda>x. x * x) sel) (map gf_bit sel))
      = iid k (spmf_of_set gf_units) \<bind> (\<lambda>sel. iid k coin_spmf \<bind> (\<lambda>bs. h (map (\<lambda>x. x * x) sel) bs))"
    by (rule bits_fresh[where h=h])
qed

end
