theory Function_Release_Malicious
  imports Function_Release_Ends
begin

text \<open>
  PROOF.md, Theorem 1 and Theorem 3, with ideal preprocessing and ideal private channels, for a
  static adversary that corrupts the validators in C (at most f of at least 3f + 1) and the
  owners in A and deviates in any way.

  The adversary: \<open>\<kappa>\<close>, the corrupted validators' shares of every free row of the stock; \<open>ad1\<close>,
  which sees the hand-out to the corrupted owners and every string as it is posted, decides in
  which order and with which answers honest owners are served, and at the end which strings the
  corrupted tickets carry and which honest strings make the decision; \<open>ad2\<close>, which sees all that
  and every post of the clearing, and chooses the corrupted posts of each round after the honest
  ones, and which honest posts are there when a round is read. Randomized adversaries are
  mixtures of these.

  \<open>REAL\<close> runs the validators' program on dealt rows and the owners' code. \<open>IDEAL\<close> gives the
  honest orders to the functionality \<open>fprice\<close> only; the rest of it is the simulator.
  \<open>malicious_private\<close>: the two are the same distribution of the adversary's view with the honest
  owners' outputs.
\<close>

datatype 'f act = Hand nat "'f amsg" | Close "nat \<Rightarrow> cord option" "nat set"

context rounds
begin

lemma finite_mtv: "finite {r. mtv Tn r}"
proof -
  let ?J = "{..<length wz}" and ?H = "{..<2 ^ kk + 1 :: nat}"
  have h: "h < 2 ^ kk + 1" if "j < length wz" "h < 2 ^ (wz ! j)" for j h :: nat
  proof -
    have "wz ! j \<le> kk" using that(1) by (intro member_le_sum_list) simp_all
    then have "(2 :: nat) ^ (wz ! j) \<le> 2 ^ kk" by simp
    then show ?thesis using that(2) by linarith
  qed
  let ?U = "(\<lambda>(x, j, h). MU x j h) ` ({..<Tn} \<times> ?J \<times> ?H)" and ?A = "(\<lambda>(x, j). MA x j) ` ({..<Tn} \<times> ?J)"
    and ?T = "(\<lambda>(x, j, h). MT x j h) ` ({..<Tn} \<times> ?J \<times> ?H)" and ?R = "(\<lambda>(x, b). MR x b) ` ({..<Tn} \<times> {..<bts})"
  have "{r. mtv Tn r} \<subseteq> ?U \<union> (?A \<union> (?T \<union> (?R \<union> (MB ` {..<Tn} \<union> (MZ ` {..<Tn} \<union> MP ` {..<Tn})))))"
  proof
    fix r assume "r \<in> {r. mtv Tn r}"
    then have m: "mtv Tn r" by simp
    show "r \<in> ?U \<union> (?A \<union> (?T \<union> (?R \<union> (MB ` {..<Tn} \<union> (MZ ` {..<Tn} \<union> MP ` {..<Tn})))))"
    proof (cases r)
      case (MU x j k)
      have "r \<in> ?U" by (rule image_eqI[where x = "(x, j, k)"]) (use m MU h[of j k] in simp_all)
      then show ?thesis by (rule UnI1)
    next
      case (MA x j)
      have "r \<in> ?A" by (rule image_eqI[where x = "(x, j)"]) (use m MA in simp_all)
      then show ?thesis by (rule UnI2[OF UnI1])
    next
      case (MT x j k)
      have "r \<in> ?T" by (rule image_eqI[where x = "(x, j, k)"]) (use m MT h[of j k] in simp_all)
      then show ?thesis by (rule UnI2[OF UnI2[OF UnI1]])
    next
      case (MR x b)
      have "r \<in> ?R" by (rule image_eqI[where x = "(x, b)"]) (use m MR in simp_all)
      then show ?thesis by (rule UnI2[OF UnI2[OF UnI2[OF UnI1]]])
    next
      case (MB x)
      have "r \<in> MB ` {..<Tn}" using m MB by simp
      then show ?thesis by (rule UnI2[OF UnI2[OF UnI2[OF UnI2[OF UnI1]]]])
    next
      case (MZ x)
      have "r \<in> MZ ` {..<Tn}" using m MZ by simp
      then show ?thesis by (rule UnI2[OF UnI2[OF UnI2[OF UnI2[OF UnI2[OF UnI1]]]]])
    next
      case (MP x)
      have "r \<in> MP ` {..<Tn}" using m MP by simp
      then show ?thesis by (rule UnI2[OF UnI2[OF UnI2[OF UnI2[OF UnI2[OF UnI2]]]]])
    qed
  qed
  then show ?thesis by (rule finite_subset) (intro finite_UnI finite_imageI finite_cartesian_product finite_lessThan)
qed

end

locale market = rounds pt n f C num P LL NH wz bts stp bit nc nl wts
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and n f C num P LL NH wz bts stp bit nc nl wts +
  fixes Tn :: nat and A :: "nat set" and al :: nat and plc :: "nat \<Rightarrow> nat \<times> nat" and rdm :: "'f list \<Rightarrow> cord"
    and Xh :: "nat \<Rightarrow> block" and \<kappa> :: "mrow + item \<Rightarrow> nat \<Rightarrow> 'f"
    and ad1 :: "'f list list list \<Rightarrow> (nat \<times> cord option) list \<Rightarrow> 'f act"
    and ad2 :: "'f list list list \<Rightarrow> (nat \<times> cord option) list \<Rightarrow> 'f adv"
  assumes cap: "2 * bd Tn + 1 \<le> int P" and pk: "wfc m \<Longrightarrow> rdm (map (pks plc m) [0..<al]) = m"
    and Xh: "\<And>x. x < Tn \<Longrightarrow> x \<notin> A \<Longrightarrow> wfb (Xh x)"
begin

section \<open>Before the decision\<close>

text \<open>\<open>r x msg\<close> is what honest owner x posts when its answers are \<open>msg\<close>: a string, or nothing. An
  owner is served once.\<close>

fun orders :: "nat \<Rightarrow> ((nat \<times> cord option) list \<Rightarrow> 'f act) \<Rightarrow> (nat \<Rightarrow> 'f amsg \<Rightarrow> cord option) \<Rightarrow> (nat \<times> cord option) list
    \<Rightarrow> (nat \<times> cord option) list \<times> (nat \<Rightarrow> cord option) \<times> nat set" where
  "orders 0 ad r es = (es, \<lambda>_. None, {})"
| "orders (Suc N) ad r es = (case ad es of Close s inc \<Rightarrow> (es, s, inc)
     | Hand x msg \<Rightarrow> if x < Tn \<and> x \<notin> A \<and> x \<notin> fst ` set es then orders N ad r (es @ [(x, r x msg)]) else (es, \<lambda>_. None, {}))"

text \<open>The decision: one string per ticket, that of its owner. A string of the wrong form is none.\<close>

definition strs :: "(nat \<times> cord option) list \<times> (nat \<Rightarrow> cord option) \<times> nat set \<Rightarrow> nat \<Rightarrow> cord option" where
  "strs e x = (if x \<in> A then (case fst (snd e) x of None \<Rightarrow> None | Some d \<Rightarrow> if wfc d then Some d else None)
     else if x \<in> snd (snd e) then (case map_of (fst e) x of None \<Rightarrow> None | Some y \<Rightarrow> y) else None)"

definition liv :: "(nat \<Rightarrow> cord option) \<Rightarrow> nat list" where "liv sg = filter (\<lambda>x. sg x \<noteq> None) [0..<Tn]"

definition corr :: "nat list" where "corr = filter (\<lambda>x. x \<in> A) [0..<Tn]"

text \<open>The answer rows of a ticket, and what they make an honest owner post.\<close>

definition answ :: "(mrow \<Rightarrow> 'f poly) \<Rightarrow> nat \<Rightarrow> 'f poly list" where
  "answ F x = map (apk plc F x) [0..<al] @ [F (MP x)]"

definition rresp :: "(mrow \<Rightarrow> 'f poly) \<Rightarrow> nat \<Rightarrow> 'f amsg \<Rightarrow> cord option" where
  "rresp F x msg = map_option (\<lambda>vs. csub (str (Xh x)) (rdm (butlast vs))) (fst (opn (\<lambda>_ _. msg) [] (answ F x)))"

section \<open>The real execution\<close>

definition mapf :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a res \<Rightarrow> 'b res" where
  "mapf g r = (case r of Fin x \<Rightarrow> Fin (g x) | Stall \<Rightarrow> Stall | Bad \<Rightarrow> Bad)"

text \<open>The view: the shares of the corrupted owners' answers, the strings, all posts. The output:
  the price, and each live honest owner's reading of its result.\<close>

definition hon :: "nat list \<Rightarrow> nat list" where "hon lv = filter (\<lambda>i. lv ! i \<notin> A) [0..<length lv]"

definition realv where
  "realv F = (let v0 = map (\<lambda>x. posts (answ (F \<circ> Inl) x)) corr; e = orders (Suc Tn) (ad1 v0) (rresp (F \<circ> Inl)) [];
     sg = strs e; lv = liv sg;
     rh = vrun (comps Tn) (trips Tn) nc (ad2 v0 (fst e)) (F \<circ> Inr) (rclr (length lv) (place cr (F \<circ> Inl) lv sg)) 0 0 0 []
   in ((v0, fst e, snd rh), mapf (\<lambda>(p, zs). (p, map (\<lambda>i. (lv ! i, oread (zs ! i - poly (F (Inl (MP (lv ! i)))) 0))) (hon lv))) (fst rh)))"

text \<open>The secrets of the stock: per ticket a uniform random order, uniform scalars and a uniform
  pad; per table, triple and coin uniform values.\<close>

definition samp :: "((nat \<Rightarrow> cord) \<times> (nat \<times> nat \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'f)) set" where
  "samp = {m. \<forall>x. (x \<in> {..<Tn} \<longrightarrow> m x \<in> {c. wfc c}) \<and> (x \<notin> {..<Tn} \<longrightarrow> m x = ([], [], False))}
    \<times> {a. \<forall>x. (x \<in> {..<Tn} \<times> {..<length wz} \<longrightarrow> a x \<in> UNIV) \<and> (x \<notin> {..<Tn} \<times> {..<length wz} \<longrightarrow> a x = 0)}
    \<times> {p. \<forall>x. (x \<in> {..<Tn} \<longrightarrow> p x \<in> UNIV) \<and> (x \<notin> {..<Tn} \<longrightarrow> p x = 0)}"

abbreviation "vitem \<equiv> itv (comps Tn) (trips Tn) nc"
definition names :: "(mrow + item) set" where "names = Inl ` {r. mtv Tn r} \<union> Inr ` {x. vitem x}"

definition allsec where
  "allsec s rs ab cs x = (case x of Inl r \<Rightarrow> if mtv Tn r then sm (fst s) (fst (snd s)) (snd (snd s)) r else 0
     | Inr y \<Rightarrow> if vitem y then isec rs ab cs y else 0)"

definition REAL where
  "REAL = bind_spmf (spmf_of_set samp) (\<lambda>s. bind_spmf (iid (comps Tn) U1) (\<lambda>rs. bind_spmf (iid (trips Tn) U2) (\<lambda>ab. bind_spmf (iid nc U1) (\<lambda>cs.
     map_spmf realv (spmf_of_set (fams names \<kappa> (allsec s rs ab cs)))))))"

section \<open>The ideal execution\<close>

text \<open>The functionality: from the live tickets and the corrupted tickets' orders ex, the book, its
  price, the corrupted owners' results, and the honest owners' fills.\<close>

definition book :: "nat list \<Rightarrow> (nat \<Rightarrow> block) \<Rightarrow> block list" where "book lv ex = map (\<lambda>x. if x \<in> A then ex x else Xh x) lv"

definition fprice where
  "fprice lv ex = (let X = book lv ex in (price X, \<lambda>i. if lv ! i \<in> A then rslt X i else 0,
     map (\<lambda>i. (lv ! i, side_fills (price X) (offered X - strict X (price X)) X ! i)) (hon lv)))"

text \<open>The simulator draws \<open>s = (m, x, p)\<close>: for a corrupted ticket m is its random order and p its
  pad; for an honest one m is the string it will post and p its padded result; x are the digit
  openings. K are sharings of zero with the corrupted shares \<open>\<kappa>\<close>. Whether an honest owner decodes
  its answers is a matter of who answered and how far from K.\<close>

definition sansw where "sansw K s x = map2 up (map (pks plc (fst s x)) [0..<al] @ [snd (snd s) x]) (answ K x)"
definition sresp :: "(mrow \<Rightarrow> 'f poly) \<Rightarrow> (nat \<Rightarrow> cord) \<Rightarrow> nat \<Rightarrow> 'f amsg \<Rightarrow> cord option" where
  "sresp K m x msg = (if okr (\<lambda>_ _. msg) [] (answ K x) then Some (m x) else None)"

definition sv0 where "sv0 K s = map (\<lambda>x. posts (sansw K s x)) corr"
definition sev where "sev K s = orders (Suc Tn) (ad1 (sv0 K s)) (sresp K (fst s)) []"
definition ext where "ext K s x = blk (cadd (fst s x) (the (strs (sev K s) x)))"

definition ideal where
  "ideal K s = (let sg = strs (sev (K \<circ> Inl) s); lv = liv sg; fp = fprice lv (ext (K \<circ> Inl) s)
     in map_spmf (\<lambda>rh. ((sv0 (K \<circ> Inl) s, fst (sev (K \<circ> Inl) s), snd rh), mapf (\<lambda>_. (fst fp, snd (snd fp))) (fst rh)))
       (lrun (ad2 (sv0 (K \<circ> Inl) s) (fst (sev (K \<circ> Inl) s))) (K \<circ> Inr) (sclr (fst fp) (\<lambda>i j. fst (snd s) (lv ! i, j))
          (\<lambda>i. fst (snd fp) i + snd (snd s) (lv ! i)) (length lv) (place cz (K \<circ> Inl) lv sg)) 0 0 0 []))"

definition IDEAL where
  "IDEAL = bind_spmf (spmf_of_set (fams names \<kappa> (\<lambda>_. 0))) (\<lambda>K. bind_spmf (spmf_of_set samp) (ideal K))"

section \<open>The coupling\<close>

lemma orders_cong: "(\<And>x msg. x < Tn \<Longrightarrow> x \<notin> A \<Longrightarrow> r x msg = r' x msg) \<Longrightarrow> orders N ad r es = orders N ad r' es"
  by (induction N arbitrary: es) (auto split: act.split)

lemma orders_ev: "y \<in> set (fst (orders N ad r es)) \<Longrightarrow> y \<in> set es \<or> (\<exists>x msg. y = (x, r x msg))"
proof (induction N arbitrary: es)
  case (Suc N)
  show ?case
  proof (cases "ad es")
    case (Hand x msg)
    show ?thesis
    proof (cases "x < Tn \<and> x \<notin> A \<and> x \<notin> fst ` set es")
      case True
      have "y \<in> set (es @ [(x, r x msg)]) \<or> (\<exists>x msg. y = (x, r x msg))"
        by (rule Suc.IH) (use Suc.prems Hand True in simp)
      then show ?thesis unfolding set_append list.set by blast
    next
      case False
      have "fst (orders (Suc N) ad r es) = es" by (simp only: orders.simps Hand act.case if_not_P[OF False] fst_conv)
      then show ?thesis using Suc.prems by simp
    qed
  qed (use Suc.prems in simp)
qed simp

lemma strs_wf:
  assumes "strs (sev K s) x = Some d" "x \<notin> A"
  shows "d = fst s x"
proof -
  have "map_of (fst (sev K s)) x = Some (Some d)" using assms by (auto simp add: strs_def split: if_splits option.splits)
  then have "(x, Some d) \<in> set (fst (sev K s))" by (rule map_of_SomeD)
  from orders_ev[OF this[unfolded sev_def]] show ?thesis by (auto simp add: sresp_def split: if_splits)
qed

lemma strs_A: "strs e x = Some d \<Longrightarrow> x \<in> A \<Longrightarrow> wfc d" by (auto simp add: strs_def split: option.splits if_splits)

lemma liv_in: "x \<in> set (liv sg) \<longleftrightarrow> x < Tn \<and> sg x \<noteq> None" by (auto simp add: liv_def)
lemma liv_dist: "distinct (liv sg)" by (simp add: liv_def)
lemma liv_len: "length (liv sg) \<le> Tn" unfolding liv_def by (rule order_trans[OF length_filter_le]) simp

lemma s_cong:
  assumes "fst s = fst s'" "\<And>x. x \<in> A \<Longrightarrow> x < Tn \<Longrightarrow> snd (snd s) x = snd (snd s') x"
  shows "sv0 K s = sv0 K s'" "sev K s = sev K s'" "ext K s = ext K s'"
proof -
  show v: "sv0 K s = sv0 K s'" unfolding sv0_def by (rule map_cong[OF refl]) (use assms in \<open>auto simp add: sansw_def corr_def\<close>)
  show e: "sev K s = sev K s'" unfolding sev_def v assms(1) ..
  show "ext K s = ext K s'" by (rule ext) (simp add: ext_def e assms(1))
qed

definition idx :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where "idx lv x = (THE i. i < length lv \<and> lv ! i = x)"
lemma idx: "distinct lv \<Longrightarrow> i < length lv \<Longrightarrow> idx lv (lv ! i) = i"
  unfolding idx_def by (rule the_equality) (auto simp add: nth_eq_iff_index_eq)

text \<open>What the simulator would have drawn: the strings, the digit openings and the padded results
  of the honest owners, instead of their random orders, scalars and pads.\<close>

definition flip :: "(nat \<Rightarrow> cord) \<Rightarrow> nat \<Rightarrow> cord" where
  "flip m x = (if x < Tn \<and> x \<notin> A then csub (str (Xh x)) (m x) else m x)"

definition bk where "bk K s = book (liv (strs (sev K s))) (ext K s)"

definition cpl where
  "cpl K s = (let s0 = (flip (fst s), snd s); lv = liv (strs (sev K s0))
     in (flip (fst s), \<lambda>y. if fst y \<in> set lv \<and> snd y < length wz then atv (bk K s0) (idx lv (fst y)) (snd y) - fst (snd s) y else fst (snd s) y,
         \<lambda>x. if x \<in> set lv \<and> x \<notin> A then snd (snd s) x + rslt (bk K s0) (idx lv x) else snd (snd s) x))"

lemma str_Xh: "x < Tn \<Longrightarrow> x \<notin> A \<Longrightarrow> wfc (str (Xh x)) \<and> blk (str (Xh x)) = Xh x" using blk_str[OF Xh] by simp

lemma samp_wf: "s \<in> samp \<Longrightarrow> x < Tn \<Longrightarrow> wfc (fst s x)" by (auto simp add: samp_def)

lemma samp_fin: "finite samp"
  unfolding samp_def by (intro finite_cartesian_product finite_set_of_finite_funs) (simp_all add: finite_wfc)

lemma samp_ne: "samp \<noteq> {}"
proof -
  have "(\<lambda>x. if x < Tn then str (0, 0, False) else ([], [], False), \<lambda>_. 0, \<lambda>_. 0) \<in> samp" by (simp add: samp_def)
  then show ?thesis by blast
qed

lemma cpl_bij: "map_spmf (cpl K) (spmf_of_set samp) = spmf_of_set samp"
proof -
  have inj: "inj_on (cpl K) samp"
  proof (rule inj_onI)
    fix s t assume s: "s \<in> samp" and t: "t \<in> samp" and e: "cpl K s = cpl K t"
    have f: "flip (fst s) = flip (fst t)" using arg_cong[OF e, of fst] by (simp add: cpl_def Let_def)
    have m: "fst s = fst t"
    proof
      fix x
      show "fst s x = fst t x"
      proof (cases "x < Tn \<and> x \<notin> A")
        case True
        then have "csub (str (Xh x)) (fst s x) = csub (str (Xh x)) (fst t x)" using fun_cong[OF f, of x] by (simp add: flip_def)
        then show ?thesis using csub_csub samp_wf[OF s] samp_wf[OF t] str_Xh True by metis
      next
        case False
        then show ?thesis using fun_cong[OF f, of x] unfolding flip_def if_not_P[OF False] by simp
      qed
    qed
    let ?s0 = "(flip (fst s), snd s)" and ?t0 = "(flip (fst t), snd t)"
    have pA: "snd (snd s) x = snd (snd t) x" if "x \<in> A" for x
      using fun_cong[OF arg_cong[OF arg_cong[OF e, of snd], of snd], of x] that by (simp add: cpl_def Let_def)
    have c: "sev K ?s0 = sev K ?t0" "ext K ?s0 = ext K ?t0" by (rule s_cong; use f pA in simp)+
    have b: "bk K ?s0 = bk K ?t0" unfolding bk_def c ..
    have a: "fst (snd s) = fst (snd t)"
    proof
      fix y show "fst (snd s) y = fst (snd t) y"
        using fun_cong[OF arg_cong[OF arg_cong[OF e, of snd], of fst], of y] by (simp add: cpl_def Let_def c b split: if_splits)
    qed
    have p: "snd (snd s) = snd (snd t)"
    proof
      fix x show "snd (snd s) x = snd (snd t) x"
        using fun_cong[OF arg_cong[OF arg_cong[OF e, of snd], of snd], of x] by (simp add: cpl_def Let_def c b split: if_splits)
    qed
    show "s = t" using m a p by (simp add: prod_eq_iff)
  qed
  have sub: "cpl K ` samp \<subseteq> samp"
  proof
    fix u assume "u \<in> cpl K ` samp"
    then obtain s where s: "s \<in> samp" "u = cpl K s" by blast
    let ?lv = "liv (strs (sev K (flip (fst s), snd s)))"
    have l: "x \<in> set ?lv \<Longrightarrow> x < Tn" for x by (simp add: liv_in)
    show "u \<in> samp" unfolding s(2) using s(1) l by (auto simp add: samp_def cpl_def Let_def flip_def)
  qed
  have "cpl K ` samp = samp" using inj sub samp_fin by (simp add: endo_inj_surj)
  then show ?thesis by (simp add: map_spmf_of_set_inj_on[OF inj])
qed

context
  fixes K :: "mrow + item \<Rightarrow> 'f poly" and s :: "(nat \<Rightarrow> cord) \<times> (nat \<times> nat \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'f)"
  assumes KF: "K \<in> fams names \<kappa> (\<lambda>_. 0)" and s: "s \<in> samp"
begin

private abbreviation "KL \<equiv> K \<circ> Inl"
private abbreviation "s0 \<equiv> (flip (fst s), snd s)"
private abbreviation "sg \<equiv> strs (sev KL s0)"
private abbreviation "lv \<equiv> liv sg"
private abbreviation "X \<equiv> bk KL s0"

definition dealt where "dealt r = up (if mtv Tn r then sm (fst s) (fst (snd s)) (snd (snd s)) r else 0) (KL r)"

lemma dealt_rl: "mtv Tn r \<Longrightarrow> rl (sm (fst s) (fst (snd s)) (snd (snd s)) r) (dealt r) (KL r)"
  using fams_zr[OF KF] by (simp add: dealt_def rl_def)

lemma answ_dealt:
  assumes x: "x < Tn"
  shows "answ dealt x = map2 up (map (pks plc (fst s x)) [0..<al] @ [snd (snd s) x]) (answ KL x)" and "\<forall>R\<in>set (answ KL x). zr R"
proof -
  have a: "rl (pks plc (fst s x) e) (apk plc dealt x e) (apk plc KL x e)" for e
    by (rule apk_rl[OF dealt_rl x samp_wf[OF s x]])
  have p: "rl (snd (snd s) x) (dealt (MP x)) (KL (MP x))" using dealt_rl[of "MP x"] x by simp
  have "map (apk plc dealt x) [0..<al] = map2 up (map (pks plc (fst s x)) [0..<al]) (map (apk plc KL x) [0..<al])"
    by (rule rl_maps(1)) (rule a)
  then show "answ dealt x = map2 up (map (pks plc (fst s x)) [0..<al] @ [snd (snd s) x]) (answ KL x)"
    using p by (simp add: answ_def rl_def)
  show "\<forall>R\<in>set (answ KL x). zr R" using a p by (auto simp add: answ_def rl_def)
qed

lemma okr_up:
  assumes "length us = length Ks" "\<forall>R\<in>set Ks. zr R"
  shows "okr (\<lambda>_ _. msg) h (map2 up us Ks) = okr (\<lambda>_ _. msg) h' Ks"
proof -
  have "agr (board msg i (up u R)) (up u R) = agr (board msg i R) R" for i u R
    unfolding agr_def board_def by (rule Collect_cong) (auto simp add: up_C)
  then show ?thesis using assms(1) by (auto simp add: okr_def)
qed

lemma resp_eq:
  assumes x: "x < Tn" "x \<notin> A"
  shows "rresp dealt x msg = sresp KL (flip (fst s)) x msg"
proof -
  let ?us = "map (pks plc (fst s x)) [0..<al] @ [snd (snd s) x]"
  note a = answ_dealt[OF x(1)]
  have l: "length ?us = length (answ KL x)" by (simp add: answ_def)
  have gen: "map (\<lambda>F. poly F 0) (map2 up us Ks) = us \<and> (\<forall>F\<in>set (map2 up us Ks). degree F \<le> f)"
    if "length us = length Ks" "\<forall>R\<in>set Ks. zr R" for us Ks
    using that by (induction us Ks rule: list_induct2) (simp_all add: up_0 up_deg)
  note g = gen[OF l a(2)]
  have dg: "degree F \<le> f" if "F \<in> set (answ dealt x)" for F using that g unfolding a(1) by blast
  have "fst (opn (\<lambda>_ _. msg) [] (answ dealt x)) = (if okr (\<lambda>_ _. msg) [] (answ KL x) then Some ?us else None)"
  proof -
    have "fst (opn (\<lambda>_ _. msg) [] (answ dealt x)) = (if okr (\<lambda>_ _. msg) [] (answ dealt x) then Some (map (\<lambda>F. poly F 0) (answ dealt x)) else None)"
      using opn_val[of "answ dealt x" "\<lambda>_ _. msg" "[]"] dg by simp
    then show ?thesis unfolding a(1) okr_up[OF l a(2), of msg "[]" "[]"] conjunct1[OF g] .
  qed
  then show ?thesis unfolding rresp_def sresp_def using pk[OF samp_wf[OF s x(1)]] x by (simp add: flip_def butlast_append)
qed

lemma v0_eq: "map (\<lambda>x. posts (answ dealt x)) corr = sv0 KL s0"
  unfolding sv0_def by (rule map_cong[OF refl]) (auto simp add: corr_def answ_dealt sansw_def flip_def)

lemma ev_eq: "orders (Suc Tn) (ad1 (sv0 KL s0)) (rresp dealt) [] = sev KL s0"
  unfolding sev_def fst_conv by (rule orders_cong) (rule resp_eq)

lemma live:
  assumes i: "i < length lv"
  shows "lv ! i < Tn" "\<exists>d. sg (lv ! i) = Some d \<and> wfc d" "X ! i = blk (cadd (fst s (lv ! i)) (the (sg (lv ! i))))"
    "lv ! i \<notin> A \<Longrightarrow> X ! i = Xh (lv ! i)" "wfb (X ! i)"
proof -
  let ?x = "lv ! i"
  have in': "?x \<in> set lv" by (rule nth_mem[OF i])
  then obtain d where d: "?x < Tn" "sg ?x = Some d" by (auto simp add: liv_in)
  show "?x < Tn" by (rule d(1))
  have w: "wfc (fst s ?x)" by (rule samp_wf[OF s d(1)])
  have wd: "wfc d"
  proof (cases "?x \<in> A")
    case True
    show ?thesis by (rule strs_A[OF d(2) True])
  next
    case False
    then show ?thesis using strs_wf[OF d(2)] d(1) by (simp add: flip_def)
  qed
  then show "\<exists>d. sg ?x = Some d \<and> wfc d" using d(2) by blast
  have Xi: "X ! i = (if ?x \<in> A then blk (cadd (fst s ?x) d) else Xh ?x)"
    using i d(2) by (simp add: bk_def book_def ext_def flip_def)
  have h: "blk (cadd (fst s ?x) d) = Xh ?x" if "?x \<notin> A"
    using strs_wf[OF d(2) that] that d(1) str_Xh[OF d(1) that] w by (simp add: flip_def cadd_csub)
  show "X ! i = blk (cadd (fst s ?x) (the (sg ?x)))" using Xi h d(2) by simp
  then show "wfb (X ! i)" using blk_wf[OF wfc_cadd] by simp
  show "X ! i = Xh ?x" if "?x \<notin> A" using Xi that by simp
qed

lemma lenX: "length X = length lv" by (simp add: bk_def book_def)

lemma goodX: "goodb X"
proof -
  have "wfb b" if "b \<in> set X" for b using that live(5) unfolding in_set_conv_nth lenX by blast
  moreover have "bd (length X) \<le> bd Tn"
    unfolding bd_def lenX using liv_len[of sg] by (intro iffD2[OF of_nat_le_iff] mult_le_mono) (auto simp add: max_def)
  ultimately show ?thesis unfolding goodb_def using cap by auto
qed

lemma cpl_facts: "fst (cpl KL s) = flip (fst s)" "sv0 KL (cpl KL s) = sv0 KL s0" "sev KL (cpl KL s) = sev KL s0" "ext KL (cpl KL s) = ext KL s0"
proof -
  show a: "fst (cpl KL s) = flip (fst s)" by (simp add: cpl_def Let_def)
  have b: "snd (snd (cpl KL s)) x = snd (snd s0) x" if "x \<in> A" for x using that by (simp add: cpl_def Let_def)
  show "sv0 KL (cpl KL s) = sv0 KL s0" "sev KL (cpl KL s) = sev KL s0" "ext KL (cpl KL s) = ext KL s0"
    by (rule s_cong; use a b in simp)+
qed

theorem real_ideal:
  "bind_spmf (iid (comps Tn) U1) (\<lambda>rs. bind_spmf (iid (trips Tn) U2) (\<lambda>ab. bind_spmf (iid nc U1) (\<lambda>cs.
     return_spmf (realv (\<lambda>x. up (allsec s rs ab cs x) (K x)))))) = ideal K (cpl KL s)"
proof -
  let ?B = "length lv" and ?adv = "ad2 (sv0 KL s0) (fst (sev KL s0))" and ?KR = "K \<circ> Inr"
  let ?fp = "fprice lv (ext KL s0)"
  let ?xv = "\<lambda>i j. fst (snd (cpl KL s)) (lv ! i, j)" and ?zv = "\<lambda>i. fst (snd ?fp) i + snd (snd (cpl KL s)) (lv ! i)"
  let ?R = "\<lambda>rh. ((sv0 KL s0, fst (sev KL s0), snd rh), mapf (\<lambda>(p, zs). (p, map (\<lambda>i. (lv ! i, oread (zs ! i - poly (dealt (MP (lv ! i))) 0))) (hon lv))) (fst rh))"
  let ?P = "rclr ?B (place cr dealt lv sg)" and ?S = "sclr (price X) ?xv ?zv ?B (place cz KL lv sg)"
  have Fl: "(\<lambda>x. up (allsec s rs ab cs x) (K x)) \<circ> Inl = dealt" for rs ab cs by (simp add: fun_eq_iff allsec_def dealt_def)
  have Fr: "(\<lambda>x. up (allsec s rs ab cs x) (K x)) \<circ> Inr = irow (comps Tn) (trips Tn) nc ?KR rs ab cs" for rs ab cs
    by (simp add: fun_eq_iff allsec_def irow_def)
  have rv: "realv (\<lambda>x. up (allsec s rs ab cs x) (K x)) = ?R (vrun (comps Tn) (trips Tn) nc ?adv (irow (comps Tn) (trips Tn) nc ?KR rs ab cs) ?P 0 0 0 [])" for rs ab cs
  proof -
    have "up (allsec s rs ab cs (Inl r)) (K (Inl r)) = dealt r" for r using fun_cong[OF Fl[of rs ab cs], of r] by simp
    then show ?thesis unfolding realv_def Fl Fr v0_eq Let_def ev_eq by simp
  qed
  have K0: "?KR x = 0" if "\<not> vitem x" for x using fams_0[OF KF, of "Inr x"] that by (auto simp add: names_def)
  have wK: "wfK ?KR" using fams_zr[OF KF] by (simp add: wfK_def)
  have "bind_spmf (iid (comps Tn) U1) (\<lambda>rs. bind_spmf (iid (trips Tn) U2) (\<lambda>ab. bind_spmf (iid nc U1) (\<lambda>cs.
     return_spmf (realv (\<lambda>x. up (allsec s rs ab cs x) (K x)))))) = map_spmf ?R (lrun ?adv ?KR ?P 0 0 0 [])"
  proof -
    have n: "need ?P (comps Tn - length ([] :: 'f list)) (trips Tn - length ([] :: ('f \<times> 'f) list)) (nc - length ([] :: 'f list))"
      using stock_suffices[OF liv_len] by simp
    show ?thesis unfolding rv using arg_cong[OF vrun_lrun[where adv = ?adv and h = "[]", OF K0 n], where f = "map_spmf ?R"]
      by (simp add: map_spmf_bind_spmf o_def)
  qed
  also have "lrun ?adv ?KR ?P 0 0 0 [] = lrun ?adv ?KR ?S 0 0 0 []"
  proof (rule clear_sim[where X = X and a = "\<lambda>i j. fst (snd s) (lv ! i, j)" and pad = "\<lambda>i. snd (snd s) (lv ! i)", unfolded lenX, OF wK goodX])
    fix r assume r: "prok (length lv) r"
    show "rl (sp X (\<lambda>i j. fst (snd s) (lv ! i, j)) (\<lambda>i. snd (snd s) (lv ! i)) r) (place cr dealt lv sg r) (place cz KL lv sg r)"
    proof (rule place_rl[where m = "fst s" and a = "fst (snd s)" and p = "snd (snd s)" and Tn = Tn])
      show "rl (sm (fst s) (fst (snd s)) (snd (snd s)) r) (dealt r) (KL r)" if "mtv Tn r" for r by (rule dealt_rl[OF that])
      show "lv ! i < Tn \<and> wfc (fst s (lv ! i)) \<and> (\<exists>d. sg (lv ! i) = Some d \<and> wfc d)" if i: "i < length lv" for i
        using live(1,2)[OF i] samp_wf[OF s live(1)[OF i]] by blast
    qed (rule live(3), assumption, rule r)
  next
    fix i j assume i: "i < length lv" and j: "j < length wz"
    show "fst (snd s) (lv ! i, j) = atv X i j - ?xv i j"
      using nth_mem[OF i] i j idx[OF liv_dist i] by (simp add: cpl_def Let_def)
  next
    fix i assume i: "i < length lv"
    show "snd (snd s) (lv ! i) = ?zv i - rslt X i"
      using nth_mem[OF i] i idx[OF liv_dist i] by (simp add: cpl_def Let_def fprice_def bk_def)
  qed
  also have "map_spmf ?R (lrun ?adv ?KR ?S 0 0 0 [])
      = map_spmf (\<lambda>rh. ((sv0 KL s0, fst (sev KL s0), snd rh), mapf (\<lambda>_. (fst ?fp, snd (snd ?fp))) (fst rh))) (lrun ?adv ?KR ?S 0 0 0 [])"
  proof (rule map_spmf_cong[OF refl])
    fix rh assume rh: "rh \<in> set_spmf (lrun ?adv ?KR ?S 0 0 0 [])"
    have z: "zr (place cz KL lv sg r)" for r
      using fams_zr[OF KF] by (cases r) (auto simp add: dU_def dT_def intro!: zrs)
    have p0: "price X < 2 ^ kk" by (rule price_lt) (use goodX in \<open>auto simp add: goodb_def wfb_def\<close>)
    have en: "ends ?adv (okres (price X) ?zv ?B) (lrun ?adv ?KR ?S 0 0 0 [])" by (rule sclr_ends[OF wK p0]) (rule z)
    from en rh have e: "fst rh = Fin x \<Longrightarrow> x = (price X, map ?zv [0..<length lv])" for x
      unfolding ends_def okres_def by blast
    have rd: "oread (map ?zv [0..<length lv] ! i - poly (dealt (MP (lv ! i))) 0) = side_fills (price X) (offered X - strict X (price X)) X ! i"
      if "i \<in> set (hon lv)" for i
    proof -
      have i: "i < length lv" "lv ! i \<notin> A" using that by (auto simp add: hon_def)
      have "poly (dealt (MP (lv ! i))) 0 = snd (snd s) (lv ! i)"
        using dealt_rl[of "MP (lv ! i)"] live(1)[OF i(1)] by (simp add: rl_def up_0)
      moreover have "?zv i = snd (snd s) (lv ! i) + rslt X i"
        using i nth_mem[OF i(1)] idx[OF liv_dist i(1)] by (simp add: cpl_def Let_def fprice_def)
      ultimately have "map ?zv [0..<length lv] ! i - poly (dealt (MP (lv ! i))) 0 = rslt X i" using i by simp
      then show ?thesis using owner_reads_fill[OF goodX, of i] i lenX by simp
    qed
    have fp: "fst ?fp = price X" "snd (snd ?fp) = map (\<lambda>i. (lv ! i, side_fills (price X) (offered X - strict X (price X)) X ! i)) (hon lv)"
      by (simp_all add: fprice_def bk_def Let_def)
    show "?R rh = ((sv0 KL s0, fst (sev KL s0), snd rh), mapf (\<lambda>_. (fst ?fp, snd (snd ?fp))) (fst rh))"
    proof (cases "fst rh")
      case (Fin x)
      have "map (\<lambda>i. (lv ! i, oread (map ?zv [0..<length lv] ! i - poly (dealt (MP (lv ! i))) 0))) (hon lv)
          = map (\<lambda>i. (lv ! i, side_fills (price X) (offered X - strict X (price X)) X ! i)) (hon lv)"
        by (rule map_cong[OF refl]) (simp only: rd)
      then show ?thesis unfolding Fin e[OF Fin] fp mapf_def by simp
    qed (simp_all add: mapf_def)
  qed
  also have "\<dots> = ideal K (cpl KL s)"
    unfolding ideal_def cpl_facts Let_def by (simp add: fprice_def bk_def Let_def)
  finally show ?thesis .
qed

end

section \<open>The theorems\<close>

text \<open>Theorem 1: perfect simulation.\<close>

theorem malicious_private: "REAL = IDEAL"
proof -
  let ?K = "spmf_of_set (fams names \<kappa> (\<lambda>_. 0))"
  have f: "spmf_of_set (fams names \<kappa> (allsec s rs ab cs)) = map_spmf (\<lambda>K x. up (allsec s rs ab cs x) (K x)) ?K" for s rs ab cs
    by (rule fams_shift) (auto simp add: names_def allsec_def image_iff split: sum.splits)
  let ?rs = "iid (comps Tn) U1" and ?ab = "iid (trips Tn) U2" and ?cs = "iid nc U1"
  have cm: "bind_spmf ?rs (\<lambda>rs. bind_spmf ?ab (\<lambda>ab. bind_spmf ?cs (\<lambda>cs. bind_spmf ?K (g rs ab cs))))
      = bind_spmf ?K (\<lambda>K. bind_spmf ?rs (\<lambda>rs. bind_spmf ?ab (\<lambda>ab. bind_spmf ?cs (\<lambda>cs. g rs ab cs K))))" for g :: "_ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> _ \<Rightarrow> 'z spmf"
    by (subst bind_commute_spmf[of ?cs], subst bind_commute_spmf[of ?ab], rule bind_commute_spmf)
  have e: "map_spmf realv (spmf_of_set (fams names \<kappa> (allsec s rs ab cs))) = bind_spmf ?K (\<lambda>K. return_spmf (realv (\<lambda>x. up (allsec s rs ab cs x) (K x))))" for s rs ab cs
    unfolding f spmf.map_comp by (simp add: map_spmf_conv_bind_spmf o_def)
  have "REAL = bind_spmf (spmf_of_set samp) (\<lambda>s. bind_spmf ?K (\<lambda>K. bind_spmf ?rs (\<lambda>rs. bind_spmf ?ab (\<lambda>ab. bind_spmf ?cs (\<lambda>cs.
      return_spmf (realv (\<lambda>x. up (allsec s rs ab cs x) (K x))))))))"
    unfolding REAL_def e cm ..
  also have "\<dots> = bind_spmf (spmf_of_set samp) (\<lambda>s. bind_spmf ?K (\<lambda>K. ideal K (cpl (K \<circ> Inl) s)))"
    by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule real_ideal) (auto simp add: set_spmf_of_set split: if_splits)
  also have "\<dots> = bind_spmf ?K (\<lambda>K. bind_spmf (map_spmf (cpl (K \<circ> Inl)) (spmf_of_set samp)) (ideal K))"
    unfolding bind_map_spmf o_def by (rule bind_commute_spmf)
  finally show ?thesis unfolding cpl_bij IDEAL_def .
qed

lemma names_fin: "finite names"
proof -
  have "{x. vitem x} \<subseteq> (\<lambda>(i, h). TH i h) ` ({..<comps Tn} \<times> {..<NH}) \<union> ((\<lambda>(i, l). TL i l) ` ({..<comps Tn} \<times> {..<LL})
      \<union> (IA ` {..<trips Tn} \<union> (IB ` {..<trips Tn} \<union> (IC ` {..<trips Tn} \<union> CO ` {..<nc}))))" (is "_ \<subseteq> ?S")
  proof
    fix x assume "x \<in> {x. vitem x}"
    then show "x \<in> ?S" by (cases x) (simp_all add: image_iff)
  qed
  moreover have "finite ?S" by (intro finite_UnI finite_imageI finite_cartesian_product finite_lessThan)
  ultimately have "finite {x. vitem x}" by (rule finite_subset)
  then show ?thesis unfolding names_def using finite_mtv by simp
qed

lemma ideal_ends:
  assumes K: "K \<in> fams names \<kappa> (\<lambda>_. 0)" and s: "s \<in> samp" and r: "r \<in> set_spmf (ideal K (cpl (K \<circ> Inl) s))"
  defines "sg \<equiv> strs (sev (K \<circ> Inl) (cpl (K \<circ> Inl) s))" and "X \<equiv> bk (K \<circ> Inl) (cpl (K \<circ> Inl) s)"
  shows "snd r \<noteq> Bad"
    and "\<forall>v es. timely (ad2 v es) \<Longrightarrow> snd r \<noteq> Stall"
    and "snd r = Fin (p, ys) \<Longrightarrow> p = price X \<and> ys = map (\<lambda>i. (liv sg ! i, side_fills p (offered X - strict X p) X ! i)) (hon (liv sg))"
    and "goodb X" "length X = length (liv sg)"
    and "\<And>i. i < length X \<Longrightarrow> liv sg ! i \<notin> A \<Longrightarrow> X ! i = Xh (liv sg ! i)"
proof -
  let ?KL = "K \<circ> Inl" and ?s = "cpl (K \<circ> Inl) s"
  note c = cpl_facts[OF K s]
  have Xe: "X = bk ?KL (flip (fst s), snd s)" and ge: "sg = strs (sev ?KL (flip (fst s), snd s))" by (simp_all add: X_def sg_def bk_def c)
  show gX: "goodb X" unfolding Xe by (rule goodX[OF K s])
  show lX: "length X = length (liv sg)" unfolding Xe ge by (rule lenX[OF K s])
  show "X ! i = Xh (liv sg ! i)" if "i < length X" "liv sg ! i \<notin> A" for i
    using live(4)[OF K s, of i] that lX unfolding Xe ge by simp
  have wK: "wfK (K \<circ> Inr)" using fams_zr[OF K] by (simp add: wfK_def)
  have z: "zr (place cz ?KL lv sg r)" for lv r
    using fams_zr[OF K] by (cases r) (auto simp add: dU_def dT_def intro!: zrs)
  have p0: "price X < 2 ^ kk" by (rule price_lt) (use gX in \<open>auto simp add: goodb_def wfb_def\<close>)
  have fp: "fst (fprice (liv sg) (ext ?KL ?s)) = price X"
    "snd (snd (fprice (liv sg) (ext ?KL ?s))) = map (\<lambda>i. (liv sg ! i, side_fills (price X) (offered X - strict X (price X)) X ! i)) (hon (liv sg))"
    by (simp_all add: fprice_def X_def bk_def sg_def Let_def)
  from r obtain rh where rh: "rh \<in> set_spmf (lrun (ad2 (sv0 ?KL ?s) (fst (sev ?KL ?s))) (K \<circ> Inr) (sclr (price X) (\<lambda>i j. fst (snd ?s) (liv sg ! i, j))
          (\<lambda>i. fst (snd (fprice (liv sg) (ext ?KL ?s))) i + snd (snd ?s) (liv sg ! i)) (length (liv sg)) (place cz ?KL (liv sg) sg)) 0 0 0 [])"
    and re: "snd r = mapf (\<lambda>_. (price X, map (\<lambda>i. (liv sg ! i, side_fills (price X) (offered X - strict X (price X)) X ! i)) (hon (liv sg)))) (fst rh)"
    unfolding ideal_def Let_def sg_def[symmetric] fp by auto
  have en: "ends (ad2 (sv0 ?KL ?s) (fst (sev ?KL ?s))) (okres (price X) (\<lambda>i. fst (snd (fprice (liv sg) (ext ?KL ?s))) i + snd (snd ?s) (liv sg ! i)) (length (liv sg)))
      (lrun (ad2 (sv0 ?KL ?s) (fst (sev ?KL ?s))) (K \<circ> Inr) (sclr (price X) (\<lambda>i j. fst (snd ?s) (liv sg ! i, j))
          (\<lambda>i. fst (snd (fprice (liv sg) (ext ?KL ?s))) i + snd (snd ?s) (liv sg ! i)) (length (liv sg)) (place cz ?KL (liv sg) sg)) 0 0 0 [])"
    by (rule sclr_ends[OF wK p0]) (rule z)
  note e = bspec[OF en[unfolded ends_def] rh]
  show "snd r \<noteq> Bad" using e re by (cases "fst rh") (auto simp add: mapf_def)
  show "snd r \<noteq> Stall" if "\<forall>v es. timely (ad2 v es)" using e that re by (cases "fst rh") (auto simp add: mapf_def)
  show "p = price X \<and> ys = map (\<lambda>i. (liv sg ! i, side_fills p (offered X - strict X p) X ! i)) (hon (liv sg))" if "snd r = Fin (p, ys)"
    using that re by (cases "fst rh") (auto simp add: mapf_def)
qed

text \<open>Theorem 3, for every run of the real execution: no error; the output is the price of a book
  in which every live honest order stands as its owner gave it, with the side-aware fills for the
  honest owners; and the batch ends if 2f + 1 honest posts are there in each round.\<close>

theorem malicious_correct:
  assumes "r \<in> set_spmf REAL"
  shows "snd r \<noteq> Bad" and "\<forall>v es. timely (ad2 v es) \<Longrightarrow> \<exists>p ys. snd r = Fin (p, ys)"
    and "snd r = Fin (p, ys) \<Longrightarrow> \<exists>X lv. p = price X \<and> length X = length lv \<and> distinct lv \<and> (\<forall>b\<in>set X. wfb b)
       \<and> (\<forall>i<length X. lv ! i \<notin> A \<longrightarrow> X ! i = Xh (lv ! i))
       \<and> ys = map (\<lambda>i. (lv ! i, side_fills p (offered X - strict X p) X ! i)) (hon lv)"
proof -
  have "\<exists>K s. K \<in> fams names \<kappa> (\<lambda>_. 0) \<and> s \<in> samp \<and> r \<in> set_spmf (ideal K (cpl (K \<circ> Inl) s))"
  proof -
    have "r \<in> set_spmf IDEAL" using assms by (simp add: malicious_private)
    then obtain K where K: "K \<in> fams names \<kappa> (\<lambda>_. 0)" "r \<in> set_spmf (bind_spmf (spmf_of_set samp) (ideal K))"
      unfolding IDEAL_def by (auto simp add: set_bind_spmf set_spmf_of_set split: if_splits)
    have "r \<in> set_spmf (bind_spmf (map_spmf (cpl (K \<circ> Inl)) (spmf_of_set samp)) (ideal K))" using K(2) by (simp only: cpl_bij)
    then obtain s where "s \<in> samp" "r \<in> set_spmf (ideal K (cpl (K \<circ> Inl) s))"
      by (auto simp add: set_bind_spmf set_spmf_of_set bind_map_spmf split: if_splits)
    then show ?thesis using K(1) by blast
  qed
  then obtain K s where K: "K \<in> fams names \<kappa> (\<lambda>_. 0)" and s: "s \<in> samp" and r: "r \<in> set_spmf (ideal K (cpl (K \<circ> Inl) s))" by blast
  note e = ideal_ends[OF K s r]
  show "snd r \<noteq> Bad" by (rule e(1))
  show "\<exists>p ys. snd r = Fin (p, ys)" if "\<forall>v es. timely (ad2 v es)" using e(1) e(2)[OF that] by (cases "snd r") auto
  show "\<exists>X lv. p = price X \<and> length X = length lv \<and> distinct lv \<and> (\<forall>b\<in>set X. wfb b)
       \<and> (\<forall>i<length X. lv ! i \<notin> A \<longrightarrow> X ! i = Xh (lv ! i))
       \<and> ys = map (\<lambda>i. (lv ! i, side_fills p (offered X - strict X p) X ! i)) (hon lv)" if "snd r = Fin (p, ys)"
    using e(3)[OF that] e(4,5,6) liv_dist unfolding goodb_def by blast
qed

text \<open>What these fills are, for the whole batch: every one is in the order's demand at the price, they
  add up to the units offered, and the units bought and sold are the most that any equilibrium
  allocation at this price trades.\<close>

corollary malicious_trades:
  assumes "r \<in> set_spmf REAL" "snd r = Fin (p, ys)"
  shows "\<exists>X lv xs. p = price X \<and> length X = length lv \<and> (\<forall>i<length X. lv ! i \<notin> A \<longrightarrow> X ! i = Xh (lv ! i))
     \<and> ys = map (\<lambda>i. (lv ! i, xs ! i)) (hon lv) \<and> length xs = length X \<and> (\<forall>i<length X. demands (X ! i) p (xs ! i))
     \<and> sum_list xs = offered X \<and> bought X xs = min (buy_demand X p) (sell_supply X p) \<and> sold X xs = bought X xs"
proof -
  obtain X lv where X: "p = price X" "length X = length lv" "\<forall>i<length X. lv ! i \<notin> A \<longrightarrow> X ! i = Xh (lv ! i)"
    "ys = map (\<lambda>i. (lv ! i, side_fills p (offered X - strict X p) X ! i)) (hon lv)"
    using malicious_correct(3)[OF assms] by blast
  have e: "equilibrium X p" unfolding X(1) using price_equilibrium[of X] by blast
  note m = side_aware_maximizes_crossing_trade[OF e]
  show ?thesis
    by (rule exI[of _ X], rule exI[of _ lv], rule exI[of _ "side_fills p (offered X - strict X p) X"]) (use X m in simp)
qed

text \<open>Neither execution loses probability, so the statements above are about whole distributions.\<close>

theorem real_lossless: "lossless_spmf REAL"
  unfolding REAL_def using samp_fin samp_ne fams_lossless[OF names_fin] by (simp add: lossless_iid)

end

end
