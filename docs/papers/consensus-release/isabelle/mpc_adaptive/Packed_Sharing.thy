theory Packed_Sharing
  imports Core_Protocol
begin

text \<open>
  Packed sharings as the packed key generation uses them (\<open>packed.rs\<close> of pqtr-mpc): a polynomial
  that carries several values, one per slot point, and is read by the parties at their own
  points. This theory has the facts about one such polynomial that the session model needs:

  \<^item> \<open>fsh bs ps sl vs\<close> is the polynomial with the values \<open>sl\<close> at the slot points \<open>bs\<close> and the
    values \<open>vs\<close> at the points \<open>ps\<close> of some parties (\<open>Class\<close> in the code: a dealt polynomial is
    defined by its fixed slots and the stream values of its free members). With uniform \<open>vs\<close>
    it is the fresh sharing of \<open>sl\<close>; which parties are the free ones does not matter
    (\<open>fsh_recoord\<close>), and any \<open>length ps\<close> parties hold uniform values whatever \<open>sl\<close> is
    (\<open>fsh_at_uniform\<close>).
  \<^item> The kept share of a packed sharing, for a fixed set of corrupted parties: a fresh sharing
    of \<open>sl\<close> shows the corrupted parties what a sharing of any other \<open>sl'\<close> would, and a second
    fresh sharing of \<open>sl\<close> moved onto those shares is distributed as the first
    (\<open>packed_kept_static\<close>, the packed form of \<open>kept_sharing_static\<close>).
  \<^item> Functions of a point that are polynomials with a bounded number of coefficients (\<open>pdeg\<close>):
    sums, linear images, multiples by a scalar polynomial. Such a function is the fresh sharing
    through its own values (\<open>pdeg_fsh\<close>).
  \<^item> The step through a king (\<open>Round::TReturn\<close>, \<open>Round::Commit\<close>): what the king reads is a
    uniform polynomial (\<open>king_reads_uniform\<close>), and the interpolant of the values it opens
    minus a party's share of a mask sharing is a fresh sharing of the difference of the slot
    values (\<open>fresh_from_masked\<close>). These two are the law of the storage step: the reduced rows
    are a fresh sharing of degree D of the rows' slot values and every stored block is a fresh
    sharing of degree D_s of its column.
  \<^item> The re-randomisation before the opening (\<open>t = e_hat + z[me] * ext[FTM]\<close> in
    \<open>Round::Commit\<close>): the row that is opened is the uniform polynomial of its degree with its
    slot values (\<open>rerand_opened\<close>).
\<close>

section \<open>Uniform lists under an injective map\<close>

lemma uniform_lists_inj:
  fixes g :: "'a::finite list \<Rightarrow> 'a list"
  assumes inj: "inj_on g {vs. length vs = k}" and len: "\<And>vs. length vs = k \<Longrightarrow> length (g vs) = k"
  shows "map_spmf g (iid k (spmf_of_set UNIV)) = iid k (spmf_of_set (UNIV :: 'a set))"
proof -
  let ?A = "{vs :: 'a list. length vs = k}"
  have fin: "finite ?A" using finite_lists_length_eq[of "UNIV :: 'a set" k] by simp
  have sub: "g ` ?A \<subseteq> ?A" using len by auto
  have "card (g ` ?A) = card ?A" using inj by (rule card_image)
  then have img: "g ` ?A = ?A" using sub fin by (simp add: card_subset_eq)
  show ?thesis unfolding iid_uniform_lists using inj by (simp add: img)
qed

section \<open>Coefficients from values\<close>

definition pint :: "'f::field list \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "pint qs vs = the_inv_into {cs. length cs = length qs} (\<lambda>cs. map (pev cs) qs) vs"

lemma pev_bij:
  fixes qs :: "'f::{field,finite} list"
  assumes "distinct qs"
  shows "bij_betw (\<lambda>cs :: ('m::finite \<Rightarrow> 'f) list. map (pev cs) qs) {cs. length cs = length qs} {vs. length vs = length qs}"
proof -
  let ?f = "\<lambda>cs :: ('m \<Rightarrow> 'f) list. map (pev cs) qs"
  let ?A = "{cs :: ('m \<Rightarrow> 'f) list. length cs = length qs}"
  have fin: "finite ?A" using finite_lists_length_eq[of "UNIV :: ('m \<Rightarrow> 'f) set" "length qs"] by simp
  have inj: "inj_on ?f ?A" by (rule pev_inj[OF assms refl])
  have sub: "?f ` ?A \<subseteq> ?A" by auto
  have "card (?f ` ?A) = card ?A" using inj by (rule card_image)
  then have "?f ` ?A = ?A" using sub fin by (simp add: card_subset_eq)
  then show ?thesis using inj by (simp add: bij_betw_def)
qed

lemma pint_pev:
  fixes qs :: "'f::{field,finite} list" and cs :: "('m::finite \<Rightarrow> 'f) list"
  assumes "distinct qs" "length cs = length qs"
  shows "pint qs (map (pev cs) qs) = cs"
  unfolding pint_def by (rule the_inv_into_f_f[OF pev_inj[OF assms(1) refl]]) (simp add: assms(2))

lemma pev_pint:
  fixes qs :: "'f::{field,finite} list" and vs :: "('m::finite \<Rightarrow> 'f) list"
  assumes "distinct qs" "length vs = length qs"
  shows "map (pev (pint qs vs)) qs = vs"
  unfolding pint_def by (rule f_the_inv_into_f_bij_betw[OF pev_bij[OF assms(1)]]) (simp add: assms(2))

lemma length_pint:
  fixes qs :: "'f::{field,finite} list" and vs :: "('m::finite \<Rightarrow> 'f) list"
  assumes "distinct qs" "length vs = length qs"
  shows "length (pint qs vs) = length qs"
proof -
  have "(\<lambda>cs :: ('m \<Rightarrow> 'f) list. map (pev cs) qs) ` {cs. length cs = length qs} = {vs. length vs = length qs}"
    using pev_bij[OF assms(1)] by (rule bij_betw_imp_surj_on)
  then have "vs \<in> (\<lambda>cs :: ('m \<Rightarrow> 'f) list. map (pev cs) qs) ` {cs. length cs = length qs}"
    using assms(2) by simp
  then have "pint qs vs \<in> {cs. length cs = length qs}"
    unfolding pint_def by (rule the_inv_into_into[OF pev_inj[OF assms(1) refl]]) simp
  then show ?thesis by simp
qed

section \<open>The polynomial through slot values and the values of some parties\<close>

definition fsh :: "'f::field list \<Rightarrow> 'f list \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "fsh bs ps sl vs = pint (bs @ ps) (sl @ vs)"

locale ppts =
  fixes bs ps :: "'f::{field,finite} list"
  assumes bp_distinct: "distinct (bs @ ps)"
begin

lemma length_fsh:
  "length sl = length bs \<Longrightarrow> length vs = length ps
   \<Longrightarrow> length (fsh bs ps sl (vs :: ('m::finite \<Rightarrow> 'f) list)) = length bs + length ps"
  unfolding fsh_def using length_pint[OF bp_distinct, of "sl @ vs"] by simp

lemma fsh_both:
  "length sl = length bs \<Longrightarrow> length vs = length ps
   \<Longrightarrow> map (pev (fsh bs ps sl vs)) (bs @ ps) = sl @ (vs :: ('m::finite \<Rightarrow> 'f) list)"
  unfolding fsh_def by (rule pev_pint[OF bp_distinct]) simp

lemma fsh_slots:
  assumes "length sl = length bs" "length vs = length ps"
  shows "map (pev (fsh bs ps sl vs)) bs = (sl :: ('m::finite \<Rightarrow> 'f) list)"
  using fsh_both[OF assms] assms by simp

lemma fsh_vals:
  assumes "length sl = length bs" "length vs = length ps"
  shows "map (pev (fsh bs ps sl vs)) ps = (vs :: ('m::finite \<Rightarrow> 'f) list)"
  using fsh_both[OF assms] assms by simp

lemma fsh_slot_nth:
  assumes "length sl = length bs" "length vs = length ps" "u < length bs"
  shows "pev (fsh bs ps sl vs) (bs ! u) = (sl ! u :: 'm::finite \<Rightarrow> 'f)"
proof -
  have "map (pev (fsh bs ps sl vs)) bs ! u = sl ! u" by (simp only: fsh_slots[OF assms(1,2)])
  then show ?thesis using assms(3) by simp
qed

lemma fsh_val_nth:
  assumes "length sl = length bs" "length vs = length ps" "i < length ps"
  shows "pev (fsh bs ps sl vs) (ps ! i) = (vs ! i :: 'm::finite \<Rightarrow> 'f)"
proof -
  have "map (pev (fsh bs ps sl vs)) ps ! i = vs ! i" by (simp only: fsh_vals[OF assms(1,2)])
  then show ?thesis using assms(3) by simp
qed

lemma fsh_unique:
  "length cs = length bs + length ps
   \<Longrightarrow> fsh bs ps (map (pev cs) bs) (map (pev cs) ps) = (cs :: ('m::finite \<Rightarrow> 'f) list)"
  unfolding fsh_def using pint_pev[OF bp_distinct, of cs] by simp

text \<open>Any other \<open>length ps\<close> parties hold uniform values, whatever the slot values are.\<close>

lemma fsh_at_uniform:
  fixes ps' :: "'f list" and sl :: "('m::finite \<Rightarrow> 'f) list"
  assumes d': "distinct (bs @ ps')" and l': "length ps' = length ps" and ls: "length sl = length bs"
  shows "map_spmf (\<lambda>vs. map (pev (fsh bs ps sl vs)) ps') (iid (length ps) (spmf_of_set UNIV))
       = iid (length ps) (spmf_of_set UNIV)"
proof (rule uniform_lists_inj)
  interpret q: ppts bs ps' by unfold_locales (rule d')
  show "inj_on (\<lambda>vs :: ('m \<Rightarrow> 'f) list. map (pev (fsh bs ps sl vs)) ps') {vs. length vs = length ps}"
  proof (rule inj_onI)
    fix vs vs' :: "('m \<Rightarrow> 'f) list"
    assume "vs \<in> {vs. length vs = length ps}" "vs' \<in> {vs. length vs = length ps}"
    then have a: "length vs = length ps" "length vs' = length ps" by simp_all
    assume e: "map (pev (fsh bs ps sl vs)) ps' = map (pev (fsh bs ps sl vs')) ps'"
    have "fsh bs ps sl vs = fsh bs ps' (map (pev (fsh bs ps sl vs)) bs) (map (pev (fsh bs ps sl vs)) ps')"
      by (rule q.fsh_unique[symmetric]) (simp add: length_fsh[OF ls a(1)] l')
    also have "\<dots> = fsh bs ps' (map (pev (fsh bs ps sl vs')) bs) (map (pev (fsh bs ps sl vs')) ps')"
      by (simp only: fsh_slots[OF ls a(1)] fsh_slots[OF ls a(2)] e)
    also have "\<dots> = fsh bs ps sl vs'"
      by (rule q.fsh_unique) (simp add: length_fsh[OF ls a(2)] l')
    finally have "map (pev (fsh bs ps sl vs)) ps = map (pev (fsh bs ps sl vs')) ps" by simp
    then show "vs = vs'" by (simp only: fsh_vals[OF ls a(1)] fsh_vals[OF ls a(2)])
  qed
  show "length (map (pev (fsh bs ps sl vs)) ps') = length ps" for vs :: "('m \<Rightarrow> 'f) list"
    by (simp add: l')
qed

text \<open>The fresh sharing of \<open>sl\<close> does not depend on which parties' values are drawn.\<close>

lemma fsh_recoord:
  fixes ps' :: "'f list" and sl :: "('m::finite \<Rightarrow> 'f) list"
  assumes d': "distinct (bs @ ps')" and l': "length ps' = length ps" and ls: "length sl = length bs"
  shows "map_spmf (fsh bs ps sl) (iid (length ps) (spmf_of_set UNIV))
       = map_spmf (fsh bs ps' sl) (iid (length ps) (spmf_of_set UNIV))"
proof -
  interpret q: ppts bs ps' by unfold_locales (rule d')
  let ?I = "iid (length ps) (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set))"
  have "map_spmf (fsh bs ps sl) ?I = map_spmf (\<lambda>vs. fsh bs ps' sl (map (pev (fsh bs ps sl vs)) ps')) ?I"
  proof (rule map_spmf_cong[OF refl])
    fix vs assume "vs \<in> set_spmf ?I"
    then have l: "length vs = length ps" by (rule set_iid_length)
    have "fsh bs ps sl vs = fsh bs ps' (map (pev (fsh bs ps sl vs)) bs) (map (pev (fsh bs ps sl vs)) ps')"
      by (rule q.fsh_unique[symmetric]) (simp add: length_fsh[OF ls l] l')
    then show "fsh bs ps sl vs = fsh bs ps' sl (map (pev (fsh bs ps sl vs)) ps')"
      by (simp only: fsh_slots[OF ls l])
  qed
  also have "\<dots> = map_spmf (fsh bs ps' sl) (map_spmf (\<lambda>vs. map (pev (fsh bs ps sl vs)) ps') ?I)"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (fsh bs ps' sl) ?I" by (simp only: fsh_at_uniform[OF d' l' ls])
  finally show ?thesis .
qed

end

section \<open>Adding polynomials\<close>

lemma pev_add:
  assumes "length cs = length cs'"
  shows "pev (map2 (\<lambda>c c'. \<lambda>m. c m + c' m) cs cs') x = (\<lambda>m. pev cs x m + pev cs' x m)"
proof (rule ext)
  fix m
  have "Poly (map (\<lambda>c. c m) (map2 (\<lambda>c c'. \<lambda>m. c m + c' m) cs cs')) = Poly (map (\<lambda>c. c m) cs) + Poly (map (\<lambda>c. c m) cs')"
    using assms by (induction cs cs' rule: list_induct2) simp_all
  then show "pev (map2 (\<lambda>c c'. \<lambda>m. c m + c' m) cs cs') x m = pev cs x m + pev cs' x m"
    by (simp add: pev_def)
qed

lemma pev_zero: "pev (replicate k (\<lambda>_. 0)) x = (\<lambda>_. 0)"
  by (rule ext) (simp add: pev_def)

lemma pev_pad: "pev (cs @ replicate k (\<lambda>_. 0)) x = pev cs x"
  by (rule ext) (simp add: pev_def)

lemma pev_linear:
  assumes "vlinear L"
  shows "L (pev cs x) = pev (map L cs) x"
proof (cases cs)
  case Nil
  have "L (\<lambda>_. 0) = (\<lambda>m. 0 * L (\<lambda>_. 0) m)" using vlinear_scale[OF assms, of 0 "\<lambda>_. 0"] by simp
  then have "L (\<lambda>_. 0) = (\<lambda>_. 0)" by simp
  moreover have "pev ([] :: ('a \<Rightarrow> 'b) list) x = (\<lambda>_. 0)" by (rule ext) (simp add: pev_def)
  moreover have "pev ([] :: ('c \<Rightarrow> 'b) list) x = (\<lambda>_. 0)" by (rule ext) (simp add: pev_def)
  ultimately show ?thesis using Nil by simp
next
  case (Cons s cs')
  show ?thesis unfolding Cons list.map pev_shamir by (rule shamir_eval_linear[OF assms])
qed

section \<open>Moving a packed sharing to given values on a set of parties\<close>

text \<open>
  \<open>xs\<close> are the points of the parties, \<open>js\<close> a list of parties that contains the set C, as many
  as the sharing has free values. \<open>ptr\<close> adds the polynomial that is zero on the slots, takes the
  value \<open>w j - g j\<close> at every party j of C and 0 at the other parties of \<open>js\<close>.
\<close>

definition ptr :: "'f::field list \<Rightarrow> 'f list \<Rightarrow> nat list \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'm \<Rightarrow> 'f)
    \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "ptr bs xs js C w g k v = (\<lambda>m. v m + pev (fsh bs (map ((!) xs) js) (replicate (length bs) (\<lambda>_. 0))
       (map (\<lambda>j. if j \<in> C then (\<lambda>m. w j m - g j m) else (\<lambda>_. 0)) js)) (xs ! k) m)"

lemma ptr_local: "(\<And>j. j \<in> C \<Longrightarrow> g j = g' j) \<Longrightarrow> ptr bs xs js C w g = ptr bs xs js C w g'"
proof -
  assume a: "\<And>j. j \<in> C \<Longrightarrow> g j = g' j"
  have e: "map (\<lambda>j. if j \<in> C then (\<lambda>m. w j m - g j m) else (\<lambda>_. 0)) js
      = map (\<lambda>j. if j \<in> C then (\<lambda>m. w j m - g' j m) else (\<lambda>_. 0)) js"
    by (rule map_cong[OF refl]) (simp add: a)
  show ?thesis unfolding ptr_def[abs_def] e ..
qed

lemma ptr_through:
  fixes xs bs :: "'f::{field,finite} list" and sl zs :: "('m::finite \<Rightarrow> 'f) list"
  assumes d: "distinct (bs @ map ((!) xs) js)" and ls: "length sl = length bs" and lz: "length zs = length js"
  shows "ptr bs xs js C w (\<lambda>i. pev (fsh bs (map ((!) xs) js) sl zs) (xs ! i)) k (pev (fsh bs (map ((!) xs) js) sl zs) (xs ! k))
       = pev (fsh bs (map ((!) xs) js) sl (map (\<lambda>i. if js ! i \<in> C then w (js ! i) else zs ! i) [0..<length js])) (xs ! k)"
proof -
  let ?ps = "map ((!) xs) js"
  interpret ppts bs ?ps by unfold_locales (rule d)
  let ?g = "\<lambda>i. pev (fsh bs ?ps sl zs) (xs ! i)"
  let ?z0 = "replicate (length bs) (\<lambda>_. 0) :: ('m \<Rightarrow> 'f) list"
  let ?dv = "map (\<lambda>j. if j \<in> C then (\<lambda>m. w j m - ?g j m) else (\<lambda>_. 0)) js"
  let ?mx = "map (\<lambda>i. if js ! i \<in> C then w (js ! i) else zs ! i) [0..<length js]"
  define cs where "cs = fsh bs ?ps sl zs"
  define dl where "dl = fsh bs ?ps ?z0 ?dv"
  define cs' where "cs' = map2 (\<lambda>c c'. \<lambda>m. c m + c' m) cs dl"
  have lcs: "length cs = length bs + length ?ps" unfolding cs_def by (rule length_fsh) (simp_all add: ls lz)
  have ldl: "length dl = length bs + length ?ps" unfolding dl_def by (rule length_fsh) simp_all
  have lcs': "length cs' = length bs + length ?ps" by (simp add: cs'_def lcs ldl)
  have sum: "pev cs' x = (\<lambda>m. pev cs x m + pev dl x m)" for x
    unfolding cs'_def by (rule pev_add) (simp add: lcs ldl)
  have gj: "?g (js ! i) = zs ! i" if "i < length js" for i
    using fsh_val_nth[of sl zs i] that ls lz by simp
  have sl': "map (pev cs') bs = sl"
  proof (rule nth_equalityI)
    show "length (map (pev cs') bs) = length sl" by (simp add: ls)
    fix u assume "u < length (map (pev cs') bs)"
    then have u: "u < length bs" by simp
    have a: "pev cs (bs ! u) = sl ! u" unfolding cs_def by (rule fsh_slot_nth) (simp_all add: ls lz u)
    have b: "pev dl (bs ! u) = ?z0 ! u" unfolding dl_def by (rule fsh_slot_nth) (simp_all add: u)
    show "map (pev cs') bs ! u = sl ! u" using u by (simp add: sum a b)
  qed
  have vs': "map (pev cs') ?ps = ?mx"
  proof (rule nth_equalityI)
    show "length (map (pev cs') ?ps) = length ?mx" by simp
    fix i assume "i < length (map (pev cs') ?ps)"
    then have i: "i < length js" by simp
    have a: "pev cs (?ps ! i) = zs ! i" unfolding cs_def by (rule fsh_val_nth) (simp_all add: ls lz i)
    have b: "pev dl (?ps ! i) = ?dv ! i" unfolding dl_def by (rule fsh_val_nth) (simp_all add: i)
    have c: "?ps ! i = xs ! (js ! i)" using i by simp
    show "map (pev cs') ?ps ! i = ?mx ! i"
      using i by (simp add: sum a[unfolded c] b[unfolded c] gj[OF i] fun_eq_iff)
  qed
  have "fsh bs ?ps (map (pev cs') bs) (map (pev cs') ?ps) = cs'" by (rule fsh_unique[OF lcs'])
  then have e: "cs' = fsh bs ?ps sl ?mx" by (simp only: sl' vs')
  have "ptr bs xs js C w ?g k (pev cs (xs ! k)) = pev cs' (xs ! k)"
    by (simp add: ptr_def sum dl_def)
  then show ?thesis by (simp only: e cs_def)
qed

section \<open>The kept share of a packed sharing, for a fixed corrupted set\<close>

lemma packed_kept_static:
  fixes xs bs :: "'f::{field,finite} list" and sl sl' :: "('m::finite \<Rightarrow> 'f) list" and js :: "nat list" and C :: "nat set"
  assumes d: "distinct (bs @ map ((!) xs) js)" and dj: "distinct js" and C: "C \<subseteq> set js"
    and ls: "length sl = length bs" and ls': "length sl' = length bs"
  shows "map_spmf (\<lambda>vs. (\<lambda>j. if j \<in> C then Some (pev (fsh bs (map ((!) xs) js) sl vs) (xs ! j)) else None,
              map (\<lambda>k. pev (fsh bs (map ((!) xs) js) sl vs) (xs ! k)) [0..<n]))
           (iid (length js) (spmf_of_set UNIV))
       = map_spmf (\<lambda>(ws, zs). (\<lambda>j. if j \<in> C then Some (pev (fsh bs (map ((!) xs) js) sl' ws) (xs ! j)) else None,
              map (\<lambda>k. ptr bs xs js C (\<lambda>i. pev (fsh bs (map ((!) xs) js) sl' ws) (xs ! i))
                         (\<lambda>i. pev (fsh bs (map ((!) xs) js) sl zs) (xs ! i)) k
                         (pev (fsh bs (map ((!) xs) js) sl zs) (xs ! k))) [0..<n]))
           (pair_spmf (iid (length js) (spmf_of_set UNIV)) (iid (length js) (spmf_of_set UNIV)))"
proof -
  let ?ps = "map ((!) xs) js"
  interpret ppts bs ?ps by unfold_locales (rule d)
  let ?d = "length js"
  let ?U = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  let ?I = "iid ?d ?U"
  have lU: "lossless_spmf ?U" by simp
  define F where "F vs = (\<lambda>j. if j \<in> C then Some (vs ! posn js j) else None,
      map (\<lambda>k. pev (fsh bs ?ps sl vs) (xs ! k)) [0..<n])" for vs :: "('m \<Rightarrow> 'f) list"
  define mix where "mix ws zs = map (\<lambda>i. if js ! i \<in> C then ws ! i else zs ! i) [0..<?d]" for ws zs :: "('m \<Rightarrow> 'f) list"
  have pos: "\<exists>i. i < ?d \<and> js ! i = j \<and> posn js j = i" if "j \<in> C" for j
  proof -
    have "j \<in> set js" using that C by auto
    then obtain i where i: "i < ?d" "js ! i = j" by (auto simp add: in_set_conv_nth)
    have "posn js j = i" using posn_nth[OF dj i(1)] i(2) by simp
    then show ?thesis using i by auto
  qed
  have atC: "pev (fsh bs ?ps s vs) (xs ! j) = vs ! posn js j"
    if a1: "length s = length bs" and a2: "length vs = ?d" and a3: "j \<in> C" for s vs :: "('m \<Rightarrow> 'f) list" and j
  proof -
    obtain i where i: "i < ?d" "js ! i = j" "posn js j = i" using pos[OF a3] by auto
    have "pev (fsh bs ?ps s vs) (?ps ! i) = vs ! i" by (rule fsh_val_nth) (simp_all add: a1 a2 i)
    then show ?thesis using i by simp
  qed
  have real: "map_spmf (\<lambda>vs. (\<lambda>j. if j \<in> C then Some (pev (fsh bs ?ps sl vs) (xs ! j)) else None,
              map (\<lambda>k. pev (fsh bs ?ps sl vs) (xs ! k)) [0..<n])) ?I = map_spmf F ?I"
  proof (rule map_spmf_cong[OF refl])
    fix vs assume "vs \<in> set_spmf ?I"
    then have l: "length vs = ?d" by (rule set_iid_length)
    have "(\<lambda>j. if j \<in> C then Some (pev (fsh bs ?ps sl vs) (xs ! j)) else None)
        = (\<lambda>j. if j \<in> C then Some (vs ! posn js j) else None)"
      by (rule ext) (simp add: atC[OF ls l])
    then show "(\<lambda>j. if j \<in> C then Some (pev (fsh bs ?ps sl vs) (xs ! j)) else None,
              map (\<lambda>k. pev (fsh bs ?ps sl vs) (xs ! k)) [0..<n]) = F vs"
      by (simp add: F_def)
  qed
  have ideal: "map_spmf (\<lambda>(ws, zs). (\<lambda>j. if j \<in> C then Some (pev (fsh bs ?ps sl' ws) (xs ! j)) else None,
              map (\<lambda>k. ptr bs xs js C (\<lambda>i. pev (fsh bs ?ps sl' ws) (xs ! i))
                         (\<lambda>i. pev (fsh bs ?ps sl zs) (xs ! i)) k
                         (pev (fsh bs ?ps sl zs) (xs ! k))) [0..<n])) (pair_spmf ?I ?I)
      = map_spmf (\<lambda>(ws, zs). F (mix ws zs)) (pair_spmf ?I ?I)"
  proof (rule map_spmf_cong[OF refl], clarify)
    fix ws zs assume "(ws, zs) \<in> set_spmf (pair_spmf ?I ?I)"
    then have lw: "length ws = ?d" and lz: "length zs = ?d" by (auto dest: set_iid_length)
    define w where "w = (\<lambda>i. pev (fsh bs ?ps sl' ws) (xs ! i))"
    have wj: "w (js ! i) = ws ! i" if "i < ?d" for i
    proof -
      have "pev (fsh bs ?ps sl' ws) (?ps ! i) = ws ! i" by (rule fsh_val_nth) (simp_all add: ls' lw that)
      then show ?thesis using that by (simp add: w_def)
    qed
    have m: "map (\<lambda>i. if js ! i \<in> C then w (js ! i) else zs ! i) [0..<?d] = mix ws zs"
      unfolding mix_def by (rule map_cong[OF refl]) (simp add: wj)
    have th: "ptr bs xs js C w (\<lambda>i. pev (fsh bs ?ps sl zs) (xs ! i)) k (pev (fsh bs ?ps sl zs) (xs ! k))
            = pev (fsh bs ?ps sl (mix ws zs)) (xs ! k)" for k
      using ptr_through[OF d ls lz, of C w k] by (simp only: m)
    have lm: "length (mix ws zs) = ?d" by (simp add: mix_def)
    have v: "(\<lambda>j. if j \<in> C then Some (w j) else None) = (\<lambda>j. if j \<in> C then Some (mix ws zs ! posn js j) else None)"
    proof (rule ext)
      fix j
      show "(if j \<in> C then Some (w j) else None) = (if j \<in> C then Some (mix ws zs ! posn js j) else None)"
      proof (cases "j \<in> C")
        case True
        obtain i where i: "i < ?d" "js ! i = j" "posn js j = i" using pos[OF True] by auto
        have "mix ws zs ! i = ws ! i" using i True by (simp add: mix_def)
        then show ?thesis using True i wj[OF i(1)] by simp
      next
        case False then show ?thesis by simp
      qed
    qed
    show "(\<lambda>j. if j \<in> C then Some (pev (fsh bs ?ps sl' ws) (xs ! j)) else None,
              map (\<lambda>k. ptr bs xs js C (\<lambda>i. pev (fsh bs ?ps sl' ws) (xs ! i))
                         (\<lambda>i. pev (fsh bs ?ps sl zs) (xs ! i)) k
                         (pev (fsh bs ?ps sl zs) (xs ! k))) [0..<n]) = F (mix ws zs)"
      unfolding F_def by (simp only: v[unfolded w_def] th[unfolded w_def])
  qed
  have mixU: "map_spmf (\<lambda>(ws, zs). mix ws zs) (pair_spmf ?I ?I) = ?I"
    using mix_uniform[OF lU, of "\<lambda>i. js ! i \<in> C" ?d] by (simp add: mix_def)
  have "map_spmf (\<lambda>(ws, zs). F (mix ws zs)) (pair_spmf ?I ?I) = map_spmf F (map_spmf (\<lambda>(ws, zs). mix ws zs) (pair_spmf ?I ?I))"
    by (simp add: spmf.map_comp o_def split_def)
  also have "\<dots> = map_spmf F ?I" by (simp only: mixU)
  finally show ?thesis unfolding real ideal by simp
qed

section \<open>Functions of a point that are polynomials with at most K coefficients\<close>

definition pdeg :: "nat \<Rightarrow> ('f::field \<Rightarrow> ('m \<Rightarrow> 'f)) \<Rightarrow> bool" where
  "pdeg K f \<longleftrightarrow> (\<exists>cs. length cs = K \<and> (\<forall>x. f x = pev cs x))"

lemma pdeg_pev: "pdeg (length cs) (pev cs)"
  unfolding pdeg_def by auto

lemma pdeg_mono: "pdeg K f \<Longrightarrow> K \<le> K' \<Longrightarrow> pdeg K' f"
proof -
  assume "pdeg K f" and le: "K \<le> K'"
  then obtain cs where cs: "length cs = K" "\<And>x. f x = pev cs x" unfolding pdeg_def by auto
  have "length (cs @ replicate (K' - K) (\<lambda>_. 0)) = K'" using cs(1) le by simp
  moreover have "f x = pev (cs @ replicate (K' - K) (\<lambda>_. 0)) x" for x by (simp add: cs(2) pev_pad)
  ultimately show ?thesis unfolding pdeg_def by blast
qed

lemma pdeg_add: "pdeg K f \<Longrightarrow> pdeg K g \<Longrightarrow> pdeg K (\<lambda>x. \<lambda>m. f x m + g x m)"
proof -
  assume "pdeg K f" "pdeg K g"
  then obtain cs cs' where cs: "length cs = K" "\<And>x. f x = pev cs x" and cs': "length cs' = K" "\<And>x. g x = pev cs' x"
    unfolding pdeg_def by auto
  have "(\<lambda>m. f x m + g x m) = pev (map2 (\<lambda>c c'. \<lambda>m. c m + c' m) cs cs') x" for x
    by (simp add: pev_add cs cs')
  moreover have "length (map2 (\<lambda>c c'. \<lambda>m. c m + c' m) cs cs') = K" by (simp add: cs cs')
  ultimately show ?thesis unfolding pdeg_def by blast
qed

lemma pdeg_zero: "pdeg K (\<lambda>x. \<lambda>m. 0)"
  unfolding pdeg_def by (rule exI[where x="replicate K (\<lambda>_. 0)"]) (simp add: pev_zero)

lemma pdeg_sum: "(\<And>u. u < k \<Longrightarrow> pdeg K (f u)) \<Longrightarrow> pdeg K (\<lambda>x. \<lambda>m. \<Sum>u<(k::nat). f u x m)"
proof (induction k)
  case 0 show ?case by (simp add: pdeg_zero)
next
  case (Suc k)
  have "pdeg K (\<lambda>x. \<lambda>m. (\<Sum>u<k. f u x m) + f k x m)"
    by (rule pdeg_add) (simp_all add: Suc)
  then show ?case by simp
qed

lemma pdeg_linear: "vlinear L \<Longrightarrow> pdeg K f \<Longrightarrow> pdeg K (\<lambda>x. L (f x))"
proof -
  assume L: "vlinear L" and "pdeg K f"
  then obtain cs where cs: "length cs = K" "\<And>x. f x = pev cs x" unfolding pdeg_def by auto
  have "L (f x) = pev (map L cs) x" for x by (simp add: cs(2) pev_linear[OF L])
  moreover have "length (map L cs) = K" by (simp add: cs(1))
  ultimately show ?thesis unfolding pdeg_def by blast
qed

lemma Poly_coeff_upt: "(\<And>i. N \<le> i \<Longrightarrow> coeff q i = 0) \<Longrightarrow> Poly (map (coeff q) [0..<N]) = q"
  by (rule poly_eqI) (simp add: coeff_Poly_eq nth_default_def)

lemma pdeg_pmult:
  fixes p :: "'f::field poly"
  assumes p: "degree p \<le> a" and f: "pdeg K f"
  shows "pdeg (K + a) (\<lambda>x. \<lambda>m. poly p x * f x m)"
proof -
  obtain cs where cs: "length cs = K" "\<And>x. f x = pev cs x" using f unfolding pdeg_def by auto
  define q where "q m = p * Poly (map (\<lambda>c. c m) cs)" for m
  have hi: "coeff (q m) i = 0" if "K + a \<le> i" for m i
  proof (cases "K = 0")
    case True then show ?thesis using cs(1) by (simp add: q_def)
  next
    case False
    have "degree (Poly (map (\<lambda>c. c m) cs)) \<le> K - 1"
      by (rule degree_le) (auto simp add: coeff_Poly_eq nth_default_def cs(1))
    then have "degree (q m) \<le> a + (K - 1)"
      unfolding q_def using degree_mult_le[of p "Poly (map (\<lambda>c. c m) cs)"] p by linarith
    then have "degree (q m) < i" using that False by linarith
    then show ?thesis by (rule coeff_eq_0)
  qed
  define cs' where "cs' = map (\<lambda>i. \<lambda>m. coeff (q m) i) [0..<K + a]"
  have "pev cs' x m = poly p x * f x m" for x m
  proof -
    have "map (\<lambda>c. c m) cs' = map (coeff (q m)) [0..<K + a]" by (simp add: cs'_def)
    then have "Poly (map (\<lambda>c. c m) cs') = q m" using Poly_coeff_upt[of "K + a" "q m"] hi by simp
    then show ?thesis by (simp add: pev_def q_def cs(2))
  qed
  then have "(\<lambda>m. poly p x * f x m) = pev cs' x" for x by (simp add: fun_eq_iff)
  moreover have "length cs' = K + a" by (simp add: cs'_def)
  ultimately show ?thesis unfolding pdeg_def by blast
qed

lemma pdeg_const: "pdeg 1 (\<lambda>x. w)"
  unfolding pdeg_def by (rule exI[where x="[w]"]) (simp add: pev_def fun_eq_iff)

lemma pdeg_neg: "pdeg K f \<Longrightarrow> pdeg K (\<lambda>x. \<lambda>m. - f x m)"
proof -
  assume f: "pdeg K f"
  have "pdeg (K + 0) (\<lambda>x. \<lambda>m. poly [:- 1:] x * f x m)" by (rule pdeg_pmult[OF _ f]) simp
  then show ?thesis by simp
qed

lemma pdeg_diff: "pdeg K f \<Longrightarrow> pdeg K g \<Longrightarrow> pdeg K (\<lambda>x. \<lambda>m. f x m - g x m)"
  using pdeg_add[OF _ pdeg_neg, of K f g] by simp

lemma (in ppts) pdeg_fsh:
  fixes f :: "'f \<Rightarrow> ('m::finite \<Rightarrow> 'f)"
  assumes "pdeg (length bs + length ps) f"
  shows "f x = pev (fsh bs ps (map f bs) (map f ps)) x"
proof -
  obtain cs where cs: "length cs = length bs + length ps" "\<And>x. f x = pev cs x" using assms unfolding pdeg_def by auto
  have e: "f = pev cs" by (rule ext) (rule cs(2))
  show ?thesis unfolding e by (simp only: fsh_unique[OF cs(1)])
qed

section \<open>The unit interpolants of the slots and their vanishing polynomial\<close>

definition lagp :: "'f::field list \<Rightarrow> nat \<Rightarrow> 'f poly" where
  "lagp bs u = (\<Prod>v\<in>{..<length bs} - {u}. smult (inverse (bs ! u - bs ! v)) [:- (bs ! v), 1:])"

definition zp :: "'f::field list \<Rightarrow> 'f poly" where
  "zp bs = (\<Prod>b\<leftarrow>bs. [:- b, 1:])"

lemma lagp_at:
  assumes "distinct bs" "u < length bs" "v < length bs"
  shows "poly (lagp bs u) (bs ! v) = (if u = v then 1 else 0)"
proof (cases "u = v")
  case True
  have "poly (lagp bs u) (bs ! u) = (\<Prod>w\<in>{..<length bs} - {u}. inverse (bs ! u - bs ! w) * (bs ! u - bs ! w))"
    unfolding lagp_def poly_prod by (rule prod.cong[OF refl]) (simp add: algebra_simps)
  also have "\<dots> = (\<Prod>w\<in>{..<length bs} - {u}. 1)"
  proof (rule prod.cong[OF refl])
    fix w assume "w \<in> {..<length bs} - {u}"
    then have "bs ! u \<noteq> bs ! w" using assms(1,2) by (simp add: nth_eq_iff_index_eq)
    then show "inverse (bs ! u - bs ! w) * (bs ! u - bs ! w) = 1" by simp
  qed
  finally show ?thesis using True by simp
next
  case False
  have "poly (lagp bs u) (bs ! v) = (\<Prod>w\<in>{..<length bs} - {u}. inverse (bs ! u - bs ! w) * (bs ! v - bs ! w))"
    unfolding lagp_def poly_prod by (rule prod.cong[OF refl]) (simp add: algebra_simps)
  also have "\<dots> = 0"
    by (rule prod_zero) (use False assms(3) in \<open>auto intro: bexI[where x=v]\<close>)
  finally show ?thesis using False by simp
qed

lemma degree_lagp:
  assumes u: "u < length bs"
  shows "degree (lagp bs u) \<le> length bs - 1"
proof -
  have "degree (lagp bs u) \<le> (\<Sum>v\<in>{..<length bs} - {u}. degree (smult (inverse (bs ! u - bs ! v)) [:- (bs ! v), 1:]))"
    unfolding lagp_def
    using degree_prod_sum_le[of "{..<length bs} - {u}" "\<lambda>v. smult (inverse (bs ! u - bs ! v)) [:- (bs ! v), 1:]"]
    by (simp add: o_def)
  also have "\<dots> \<le> (\<Sum>v\<in>{..<length bs} - {u}. 1)"
  proof (rule sum_mono)
    fix v
    have "degree (smult (inverse (bs ! u - bs ! v)) [:- (bs ! v), 1:]) \<le> degree [:- (bs ! v), 1:]"
      by (rule degree_smult_le)
    then show "degree (smult (inverse (bs ! u - bs ! v)) [:- (bs ! v), 1:]) \<le> 1" by simp
  qed
  also have "\<dots> = card ({..<length bs} - {u})" by simp
  also have "\<dots> \<le> length bs - 1" using u by (simp add: card_Diff_singleton_if)
  finally show ?thesis .
qed

lemma poly_zp: "poly (zp bs) x = (\<Prod>b\<leftarrow>bs. x - b)"
  by (induction bs) (simp_all add: zp_def algebra_simps)

lemma zp_zero_iff: "poly (zp bs) x = 0 \<longleftrightarrow> x \<in> set bs"
  by (induction bs) (auto simp add: zp_def)

lemma degree_zp: "degree (zp bs) \<le> length bs"
proof (induction bs)
  case Nil show ?case by (simp add: zp_def)
next
  case (Cons b bs)
  have "zp (b # bs) = [:- b, 1:] * zp bs" by (simp add: zp_def)
  then have "degree (zp (b # bs)) \<le> degree [:- b, 1:] + degree (zp bs)" by (simp only: degree_mult_le)
  moreover have "degree [:- b, 1:] = 1" by simp
  ultimately show ?case using Cons by simp
qed

text \<open>The interpolant of slot values, as a king sends it to a member (\<open>dot(e, row)\<close> with \<open>e\<close>
  the unit interpolants of the slots at that member).\<close>

definition lint :: "'f::field list \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> 'f \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "lint bs ws x = (\<lambda>m. \<Sum>u<length bs. poly (lagp bs u) x * (ws ! u) m)"

lemma lint_slot:
  assumes "distinct bs" "v < length bs"
  shows "lint bs ws (bs ! v) = ws ! v"
proof (rule ext)
  fix m
  have "lint bs ws (bs ! v) m = (\<Sum>u<length bs. (if u = v then 1 else 0) * (ws ! u) m)"
    unfolding lint_def by (rule sum.cong[OF refl]) (simp add: lagp_at[OF assms(1) _ assms(2)])
  also have "\<dots> = (\<Sum>u<length bs. if u = v then (ws ! u) m else 0)"
    by (rule sum.cong[OF refl]) simp
  also have "\<dots> = (ws ! v) m" using assms(2) by simp
  finally show "lint bs ws (bs ! v) m = (ws ! v) m" .
qed

lemma pdeg_lint: "pdeg (length bs) (lint bs ws)"
proof (cases "length bs = 0")
  case True
  have "lint bs ws = (\<lambda>x. \<lambda>m. 0)" using True by (simp add: lint_def fun_eq_iff)
  then show ?thesis using True pdeg_zero[of 0] by simp
next
  case False
  have "pdeg (1 + (length bs - 1)) (\<lambda>x. \<lambda>m. poly (lagp bs u) x * (ws ! u) m)" if "u < length bs" for u
    by (rule pdeg_pmult[OF degree_lagp[OF that] pdeg_const])
  then have "pdeg (length bs) (\<lambda>x. \<lambda>m. poly (lagp bs u) x * (ws ! u) m)" if "u < length bs" for u using False that by simp
  then have "pdeg (length bs) (\<lambda>x. \<lambda>m. \<Sum>u<length bs. poly (lagp bs u) x * (ws ! u) m)"
    by (intro pdeg_sum)
  then show ?thesis by (simp add: lint_def[abs_def])
qed

section \<open>The step through a king\<close>

text \<open>
  A king receives a row masked by a dealt polynomial with as many coefficients, from as many
  members as that; so it reads the whole masked polynomial, and it is uniform whatever the row
  is (\<open>Round::TSend\<close> with the first component of a storage triple; \<open>Round::MulSend\<close> with the
  second half of a double sharing; \<open>Round::Square\<close> with a square mask, there on the slots'
  vanishing polynomial).
\<close>

lemma king_reads_uniform:
  fixes S :: "('m::finite \<Rightarrow> 'f::{field,finite}) list"
  assumes "length S = N"
  shows "map_spmf (\<lambda>Mc. map2 (\<lambda>s c. \<lambda>m. s m + c m) S Mc) (iid N (spmf_of_set UNIV)) = iid N (spmf_of_set UNIV)"
proof (rule uniform_lists_inj)
  show "inj_on (\<lambda>Mc. map2 (\<lambda>s c. \<lambda>m. s m + c m) S Mc) {vs. length vs = N}"
  proof (rule inj_onI)
    fix a b :: "('m \<Rightarrow> 'f) list"
    assume "a \<in> {vs. length vs = N}" "b \<in> {vs. length vs = N}"
    then have l: "length a = N" "length b = N" by simp_all
    assume e: "map2 (\<lambda>s c. \<lambda>m. s m + c m) S a = map2 (\<lambda>s c. \<lambda>m. s m + c m) S b"
    show "a = b"
    proof (rule nth_equalityI)
      show "length a = length b" by (simp add: l)
      fix i assume i: "i < length a"
      have "map2 (\<lambda>s c. \<lambda>m. s m + c m) S a ! i = map2 (\<lambda>s c. \<lambda>m. s m + c m) S b ! i" by (simp only: e)
      then have "(\<lambda>m. (S ! i) m + (a ! i) m) = (\<lambda>m. (S ! i) m + (b ! i) m)" using i l assms by simp
      then show "a ! i = b ! i" by (simp add: fun_eq_iff)
    qed
  qed
  show "length (map2 (\<lambda>s c. \<lambda>m. s m + c m) S vs) = N" if "length vs = N" for vs :: "('m \<Rightarrow> 'f) list"
    using that assms by simp
qed

text \<open>
  The king opens the slot values \<open>wl\<close> of what it read and sends every member the interpolant
  of them at the member's point. The member subtracts its share of a mask sharing whose slot
  values are \<open>ms\<close> (the second component of a storage triple, of degree D; a column component, of
  degree D_s; the first half of a double sharing). What the members then hold is the fresh
  sharing of \<open>wl - ms\<close>: with \<open>wl\<close> the slot values of row plus mask, a fresh sharing of the row's
  slot values, of the degree of the mask sharing.
\<close>

lemma (in ppts) fresh_from_masked:
  fixes wl ms :: "('m::finite \<Rightarrow> 'f) list"
  assumes lw: "length wl = length bs" and lm: "length ms = length bs" and db: "distinct bs"
  shows "map_spmf (\<lambda>Df. \<lambda>x. \<lambda>m. lint bs wl x m - pev (fsh bs ps ms Df) x m) (iid (length ps) (spmf_of_set UNIV))
       = map_spmf (\<lambda>vs. pev (fsh bs ps (map2 (\<lambda>w c. \<lambda>m. w m - c m) wl ms) vs)) (iid (length ps) (spmf_of_set UNIV))"
proof -
  let ?I = "iid (length ps) (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set))"
  let ?sl = "map2 (\<lambda>w c. \<lambda>m. w m - c m) wl ms"
  define g where "g Df = map (\<lambda>i. \<lambda>m. lint bs wl (ps ! i) m - (Df ! i) m) [0..<length ps]" for Df :: "('m \<Rightarrow> 'f) list"
  have gU: "map_spmf g ?I = ?I"
  proof (rule uniform_lists_inj)
    show "inj_on g {vs. length vs = length ps}"
    proof (rule inj_onI)
      fix a b :: "('m \<Rightarrow> 'f) list"
      assume "a \<in> {vs. length vs = length ps}" "b \<in> {vs. length vs = length ps}"
      then have l: "length a = length ps" "length b = length ps" by simp_all
      assume e: "g a = g b"
      show "a = b"
      proof (rule nth_equalityI)
        show "length a = length b" by (simp add: l)
        fix i assume i: "i < length a"
        have "g a ! i = g b ! i" by (simp only: e)
        then have "(\<lambda>m. lint bs wl (ps ! i) m - (a ! i) m) = (\<lambda>m. lint bs wl (ps ! i) m - (b ! i) m)"
          using i l by (simp add: g_def)
        then show "a ! i = b ! i" by (simp add: fun_eq_iff)
      qed
    qed
    show "length (g vs) = length ps" for vs by (simp add: g_def)
  qed
  have "map_spmf (\<lambda>Df. \<lambda>x. \<lambda>m. lint bs wl x m - pev (fsh bs ps ms Df) x m) ?I
      = map_spmf (\<lambda>Df. pev (fsh bs ps ?sl (g Df))) ?I"
  proof (rule map_spmf_cong[OF refl])
    fix Df assume "Df \<in> set_spmf ?I"
    then have l: "length Df = length ps" by (rule set_iid_length)
    define h where "h = (\<lambda>x. \<lambda>m. lint bs wl x m - pev (fsh bs ps ms Df) x m)"
    have "pdeg (length bs + length ps) (lint bs wl)" by (rule pdeg_mono[OF pdeg_lint]) simp
    moreover have "pdeg (length bs + length ps) (pev (fsh bs ps ms Df))"
      using pdeg_pev[of "fsh bs ps ms Df"] by (simp add: length_fsh[OF lm l])
    ultimately have pd: "pdeg (length bs + length ps) h" unfolding h_def by (rule pdeg_diff)
    have hs: "map h bs = ?sl"
    proof (rule nth_equalityI)
      show "length (map h bs) = length ?sl" by (simp add: lw lm)
      fix u assume "u < length (map h bs)"
      then have u: "u < length bs" by simp
      show "map h bs ! u = ?sl ! u"
        using u by (simp add: h_def lint_slot[OF db u] fsh_slot_nth[OF lm l u] lw lm)
    qed
    have hv: "map h ps = g Df"
    proof (rule nth_equalityI)
      show "length (map h ps) = length (g Df)" by (simp add: g_def)
      fix i assume "i < length (map h ps)"
      then have i: "i < length ps" by simp
      show "map h ps ! i = g Df ! i"
        using i by (simp add: h_def g_def fsh_val_nth[OF lm l i])
    qed
    have "h x = pev (fsh bs ps (map h bs) (map h ps)) x" for x by (rule pdeg_fsh[OF pd])
    then have "h = pev (fsh bs ps ?sl (g Df))" by (simp only: hs hv fun_eq_iff) simp
    then show "(\<lambda>x. \<lambda>m. lint bs wl x m - pev (fsh bs ps ms Df) x m) = pev (fsh bs ps ?sl (g Df))"
      by (simp add: h_def)
  qed
  also have "\<dots> = map_spmf (\<lambda>vs. pev (fsh bs ps ?sl vs)) (map_spmf g ?I)" by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (\<lambda>vs. pev (fsh bs ps ?sl vs)) ?I" by (simp only: gU)
  finally show ?thesis .
qed

section \<open>The re-randomisation before the opening\<close>

text \<open>
  \<open>t0\<close> is the row before it is re-randomised, a polynomial with at most
  \<open>length bs + length ps\<close> coefficients (degree D_c for the rows of the public vector, with the l
  slot points and D_c + 1 - l party points). The row that is opened is \<open>t0 + Z * r\<close> with Z the
  vanishing polynomial of the slots and r a fresh polynomial with \<open>length ps\<close> uniform
  coefficients. It is the fresh sharing of the slot values of \<open>t0\<close>: nothing else of \<open>t0\<close> is left
  in it.
\<close>

lemma (in ppts) rerand_opened:
  fixes t0 :: "'f \<Rightarrow> ('m::finite \<Rightarrow> 'f)"
  assumes t0: "pdeg (length bs + length ps) t0"
  shows "map_spmf (\<lambda>rs. \<lambda>x. \<lambda>m. t0 x m + poly (zp bs) x * pev rs x m) (iid (length ps) (spmf_of_set UNIV))
       = map_spmf (\<lambda>vs. pev (fsh bs ps (map t0 bs) vs)) (iid (length ps) (spmf_of_set UNIV))"
proof -
  let ?I = "iid (length ps) (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set))"
  define g where "g rs = map (\<lambda>a. \<lambda>m. t0 a m + poly (zp bs) a * pev rs a m) ps" for rs :: "('m \<Rightarrow> 'f) list"
  have dps: "distinct ps" using bp_distinct by simp
  have nz: "poly (zp bs) a \<noteq> 0" if "a \<in> set ps" for a
    using that bp_distinct by (auto simp add: zp_zero_iff)
  have gU: "map_spmf g ?I = ?I"
    unfolding g_def by (rule rerand_uniform[OF dps nz])
  have "map_spmf (\<lambda>rs. \<lambda>x. \<lambda>m. t0 x m + poly (zp bs) x * pev rs x m) ?I
      = map_spmf (\<lambda>rs. pev (fsh bs ps (map t0 bs) (g rs))) ?I"
  proof (rule map_spmf_cong[OF refl])
    fix rs assume "rs \<in> set_spmf ?I"
    then have l: "length rs = length ps" by (rule set_iid_length)
    define h where "h = (\<lambda>x. \<lambda>m. t0 x m + poly (zp bs) x * pev rs x m)"
    have "pdeg (length ps + length bs) (\<lambda>x. \<lambda>m. poly (zp bs) x * pev rs x m)"
      by (rule pdeg_pmult[OF degree_zp]) (use pdeg_pev[of rs] l in simp)
    then have "pdeg (length bs + length ps) (\<lambda>x. \<lambda>m. poly (zp bs) x * pev rs x m)" by (simp add: add.commute)
    then have pd: "pdeg (length bs + length ps) h" unfolding h_def by (rule pdeg_add[OF t0])
    have hs: "map h bs = map t0 bs"
      by (rule map_cong[OF refl]) (simp add: h_def zp_zero_iff[THEN iffD2])
    have hv: "map h ps = g rs" by (simp add: h_def g_def)
    have "h x = pev (fsh bs ps (map h bs) (map h ps)) x" for x by (rule pdeg_fsh[OF pd])
    then have "h = pev (fsh bs ps (map t0 bs) (g rs))" by (simp only: hs hv fun_eq_iff) simp
    then show "(\<lambda>x. \<lambda>m. t0 x m + poly (zp bs) x * pev rs x m) = pev (fsh bs ps (map t0 bs) (g rs))"
      by (simp add: h_def)
  qed
  also have "\<dots> = map_spmf (\<lambda>vs. pev (fsh bs ps (map t0 bs) vs)) (map_spmf g ?I)" by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (\<lambda>vs. pev (fsh bs ps (map t0 bs) vs)) ?I" by (simp only: gU)
  finally show ?thesis .
qed

end
