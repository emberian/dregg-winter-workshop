theory C1_Decoder
  imports C1_Quorum
begin

text \<open>
  The certificate decoder as coded (pqtr-c1 \<open>shamir::decode_interleaved\<close>, \<open>agreeing_rows\<close>,
  called by \<open>release::certify\<close> for vk, \<omega> and \<zeta>).

  Theory \<open>C1_Quorum\<close> counts the validators whose value equals the polynomial's. The code does
  not compare rows of 4096 or 8192 field elements with a decoded vector polynomial. It forms a
  few linear combinations of the columns (\<open>COMBINATIONS = 3\<close>), with coefficients that it
  derives from a seed; decodes each combination, a word of one field element per validator, by
  unique decoding of the Reed-Solomon code of degree at most f (Gao's algorithm, radius
  (m - f - 1) div 2 for m rows); counts a row as agreeing when it lies on the decoded
  polynomial in every combination; refuses unless \<open>need\<close> rows agree; and interpolates the
  first f + 1 agreeing rows in full to obtain the value at 0.

  This theory defines that rule as a function of the coefficients (\<open>decode_comb\<close>, executable
  as written; the coefficient lists are an argument, as they are an output of the code's
  \<open>combination_coeffs\<close>) and proves what it gives.
  \<^item> \<open>decode_comb_exact\<close>, for all coefficients: the rows it counts as agreeing are exactly
    those whose difference from the honest row is in the kernel of the combinations, and the
    value it returns differs from the honest value by a vector in that kernel.
  \<^item> \<open>decode_comb_honest\<close>: if no wrong row is in the kernel, the result is the honest value
    and the agreeing rows are the rows on the honest polynomial: the rule of \<open>C1_Quorum\<close>.
  \<^item> \<open>decode_comb_wrong_prob\<close> (theory \<open>C1_Decoder_Prob\<close>): for rows that do not depend on
    the coefficients, and k uniform combinations, the probability of any other result is at
    most f / q^k.
  \<^item> \<open>decode_comb_complete\<close>: with the wrong rows within the decoding radius and \<open>need\<close>
    honest rows it does not refuse.

  The per-combination decoder \<open>rs_dec\<close> is defined by search over the subsets of f + 1 rows;
  \<open>rs_dec_sound\<close> and \<open>rs_dec_complete\<close> say that it returns the polynomial of degree at
  most f within the unique-decoding radius of the word when there is one, and nothing
  otherwise. That is the specification of \<open>gao_decode\<close> together with the fast path in front
  of it; that the Rust function meets it is tested against this definition, not proved.
\<close>

section \<open>Combinations of columns\<close>

definition comb :: "'a::comm_ring_1 list \<Rightarrow> 'a list \<Rightarrow> 'a" where
  "comb c r = sum_list (map2 (*) c r)"

lemma comb_Nil [simp]: "comb [] r = 0" "comb c [] = 0"
  by (simp_all add: comb_def)

lemma comb_Cons [simp]: "comb (a # c) (x # r) = a * x + comb c r"
  by (simp add: comb_def)

lemma comb_diff:
  "length r = length r' \<Longrightarrow> comb c (map2 (-) r r') = comb c r - comb c r'"
proof (induction c arbitrary: r r')
  case Nil
  show ?case by simp
next
  case (Cons a c)
  show ?case
  proof (cases r)
    case Nil
    then show ?thesis using Cons.prems by simp
  next
    case r: (Cons x rs)
    then obtain x' rs' where r': "r' = x' # rs'" and l: "length rs = length rs'"
      using Cons.prems by (cases r') auto
    show ?thesis unfolding r r' using Cons.IH[OF l] by (simp add: algebra_simps)
  qed
qed

lemma comb_zero: "(\<forall>x\<in>set e. x = 0) \<Longrightarrow> comb c e = 0"
proof (induction c arbitrary: e)
  case Nil
  show ?case by simp
next
  case (Cons a c)
  then show ?case by (cases e) auto
qed

text \<open>A vector polynomial is a list of polynomials, one per column.\<close>

definition evalv :: "'a::comm_ring_1 poly list \<Rightarrow> 'a \<Rightarrow> 'a list" where
  "evalv Ps x = map (\<lambda>P. poly P x) Ps"

definition comb_poly :: "'a::comm_ring_1 list \<Rightarrow> 'a poly list \<Rightarrow> 'a poly" where
  "comb_poly c Ps = sum_list (map2 smult c Ps)"

lemma poly_comb_poly: "poly (comb_poly c Ps) x = comb c (evalv Ps x)"
proof (induction c arbitrary: Ps)
  case Nil
  show ?case by (simp add: comb_poly_def)
next
  case (Cons a c)
  show ?case
  proof (cases Ps)
    case Nil
    then show ?thesis by (simp add: comb_poly_def evalv_def)
  next
    case (Cons P Qs)
    have "poly (comb_poly c Qs) x = comb c (evalv Qs x)" by (rule Cons.IH)
    then show ?thesis unfolding Cons by (simp add: comb_poly_def evalv_def)
  qed
qed

lemma degree_comb_poly:
  "(\<forall>P\<in>set Ps. degree P \<le> f) \<Longrightarrow> degree (comb_poly c Ps) \<le> f"
proof (induction c arbitrary: Ps)
  case Nil
  show ?case by (simp add: comb_poly_def)
next
  case (Cons a c)
  show ?case
  proof (cases Ps)
    case Nil
    then show ?thesis by (simp add: comb_poly_def)
  next
    case Ps: (Cons P Qs)
    have a: "degree (smult a P) \<le> f" using Cons.prems Ps by (auto intro: order_trans[OF degree_smult_le])
    have b: "degree (comb_poly c Qs) \<le> f" by (rule Cons.IH) (use Cons.prems Ps in auto)
    have "comb_poly (a # c) Ps = smult a P + comb_poly c Qs" unfolding Ps by (simp add: comb_poly_def)
    then show ?thesis using degree_add_le[OF a b] by simp
  qed
qed

section \<open>Interpolation through a list of validators\<close>

definition interp :: "(nat \<Rightarrow> 'a::field) \<Rightarrow> nat list \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> 'a poly" where
  "interp \<alpha> bs g = lagrange_interpolation_poly (map (\<lambda>i. (\<alpha> i, g i)) bs)"

lemma interp_props:
  assumes d: "distinct bs" and inj: "inj_on \<alpha> (set bs)"
  shows "degree (interp \<alpha> bs g) \<le> length bs - 1"
    and "\<And>i. i \<in> set bs \<Longrightarrow> poly (interp \<alpha> bs g) (\<alpha> i) = g i"
proof -
  let ?pts = "map (\<lambda>i. (\<alpha> i, g i)) bs"
  have fsts: "map fst ?pts = map \<alpha> bs" by (simp add: o_def)
  have dist: "distinct (map fst ?pts)" unfolding fsts using d inj by (simp add: distinct_map)
  have "degree (interp \<alpha> bs g) \<le> length ?pts - 1"
    unfolding interp_def by (rule degree_lagrange_interpolation_poly)
  then show "degree (interp \<alpha> bs g) \<le> length bs - 1" by simp
  fix i assume "i \<in> set bs"
  then have "(\<alpha> i, g i) \<in> set ?pts" by auto
  from lagrange_interpolation_poly[OF dist refl this]
  show "poly (interp \<alpha> bs g) (\<alpha> i) = g i" by (simp add: interp_def)
qed

text \<open>The interpolant through f + 1 points of a polynomial of degree at most f is that
  polynomial.\<close>

lemma interp_eq:
  fixes P :: "'a::field poly"
  assumes d: "distinct bs" and inj: "inj_on \<alpha> (set bs)" and l: "length bs = f + 1"
    and dP: "degree P \<le> f" and on: "\<And>i. i \<in> set bs \<Longrightarrow> g i = poly P (\<alpha> i)"
  shows "interp \<alpha> bs g = P"
proof (rule poly_eq_of_agree[where d = f and A = "set bs" and \<alpha> = \<alpha>])
  show "degree (interp \<alpha> bs g) \<le> f" using interp_props(1)[OF d inj, of g] l by simp
  show "degree P \<le> f" by (rule dP)
  show "finite (set bs)" by simp
  show "inj_on \<alpha> (set bs)" by (rule inj)
  show "f < card (set bs)" using d l by (simp add: distinct_card)
  show "poly (interp \<alpha> bs g) (\<alpha> i) = poly P (\<alpha> i)" if "i \<in> set bs" for i
    using interp_props(2)[OF d inj that, of g] on[OF that] by simp
qed

section \<open>One combination: unique decoding\<close>

text \<open>P is within the unique-decoding radius of the word u on the validators S: degree at most
  f and, with e disagreements, 2e + f + 1 \<le> |S|.\<close>

definition near :: "(nat \<Rightarrow> 'a::field) \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> 'a poly \<Rightarrow> bool" where
  "near \<alpha> f S u P \<longleftrightarrow> degree P \<le> f \<and> 2 * card (S - agreeing \<alpha> P u S) + (f + 1) \<le> card S"

lemma near_agreeing:
  assumes fin: "finite S" and n: "near \<alpha> f S u P"
  shows "f + 1 \<le> card (agreeing \<alpha> P u S)"
proof -
  have sub: "agreeing \<alpha> P u S \<subseteq> S" by (auto simp add: agreeing_def)
  have "card (S - agreeing \<alpha> P u S) = card S - card (agreeing \<alpha> P u S)"
    by (rule card_Diff_subset[OF finite_subset[OF sub fin] sub])
  moreover have "card (agreeing \<alpha> P u S) \<le> card S" by (rule card_mono[OF fin sub])
  ultimately show ?thesis using n unfolding near_def by arith
qed

lemma near_unique:
  fixes P Q :: "'a::field poly"
  assumes fin: "finite S" and inj: "inj_on \<alpha> S" and P: "near \<alpha> f S u P" and Q: "near \<alpha> f S u Q"
  shows "P = Q"
proof -
  let ?A = "agreeing \<alpha> P u S" and ?B = "agreeing \<alpha> Q u S"
  have sA: "?A \<subseteq> S" and sB: "?B \<subseteq> S" by (auto simp add: agreeing_def)
  have "S - (?A \<inter> ?B) = (S - ?A) \<union> (S - ?B)" by auto
  then have "card (S - (?A \<inter> ?B)) \<le> card (S - ?A) + card (S - ?B)" by (simp add: card_Un_le)
  moreover have "card (S - (?A \<inter> ?B)) = card S - card (?A \<inter> ?B)"
    by (rule card_Diff_subset) (use fin sA in \<open>auto intro: finite_subset\<close>)
  moreover have "card (?A \<inter> ?B) \<le> card S" by (rule card_mono[OF fin]) (use sA in auto)
  ultimately have c: "f < card (?A \<inter> ?B)" using P Q unfolding near_def by arith
  show ?thesis
  proof (rule poly_eq_of_agree[where d = f and A = "?A \<inter> ?B" and \<alpha> = \<alpha>])
    show "degree P \<le> f" "degree Q \<le> f" using P Q by (simp_all add: near_def)
    show "finite (?A \<inter> ?B)" using fin sA by (auto intro: finite_subset)
    show "inj_on \<alpha> (?A \<inter> ?B)" using inj by (rule inj_on_subset) (use sA in auto)
    show "f < card (?A \<inter> ?B)" by (rule c)
    show "poly P (\<alpha> i) = poly Q (\<alpha> i)" if "i \<in> ?A \<inter> ?B" for i using that by (auto simp add: agreeing_def)
  qed
qed

text \<open>The sublists of a given length, in the order of the list.\<close>

fun ksub :: "nat \<Rightarrow> 'b list \<Rightarrow> 'b list list" where
  "ksub 0 xs = [[]]"
| "ksub (Suc k) [] = []"
| "ksub (Suc k) (x # xs) = map ((#) x) (ksub k xs) @ ksub (Suc k) xs"

lemma ksub_props:
  "bs \<in> set (ksub k xs) \<Longrightarrow> length bs = k \<and> set bs \<subseteq> set xs \<and> (distinct xs \<longrightarrow> distinct bs)"
proof (induction k xs arbitrary: bs rule: ksub.induct)
  case (1 xs)
  then show ?case by simp
next
  case (2 k)
  then show ?case by simp
next
  case (3 k x xs)
  from "3.prems" consider (a) bs' where "bs = x # bs'" "bs' \<in> set (ksub k xs)" | (b) "bs \<in> set (ksub (Suc k) xs)"
    by auto
  then show ?case
  proof cases
    case a
    from "3.IH"(1)[OF a(2)] show ?thesis unfolding a(1) by auto
  next
    case b
    from "3.IH"(2)[OF b] show ?thesis by auto
  qed
qed

lemma ksub_take_filter:
  "k \<le> length (filter Q xs) \<Longrightarrow> take k (filter Q xs) \<in> set (ksub k xs)"
proof (induction k xs rule: ksub.induct)
  case (1 xs)
  show ?case by simp
next
  case (2 k)
  then show ?case by simp
next
  case (3 k x xs)
  show ?case
  proof (cases "Q x")
    case True
    then have "k \<le> length (filter Q xs)" using "3.prems" by simp
    from "3.IH"(1)[OF this] show ?thesis using True by simp
  next
    case False
    then have "Suc k \<le> length (filter Q xs)" using "3.prems" by simp
    from "3.IH"(2)[OF this] show ?thesis using False by simp
  qed
qed

text \<open>The decoder of one combination: the first interpolant of f + 1 rows that is within the
  radius. \<open>who\<close> lists the validators whose rows were received.\<close>

definition rs_dec :: "(nat \<Rightarrow> 'a::field) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> 'a poly option" where
  "rs_dec \<alpha> f who u = find (near \<alpha> f (set who) u) (map (\<lambda>bs. interp \<alpha> bs u) (ksub (f + 1) who))"

lemma rs_dec_sound: "rs_dec \<alpha> f who u = Some P \<Longrightarrow> near \<alpha> f (set who) u P"
  by (auto simp add: rs_dec_def find_Some_iff)

lemma rs_dec_complete:
  fixes P :: "'a::field poly"
  assumes d: "distinct who" and inj: "inj_on \<alpha> (set who)" and n: "near \<alpha> f (set who) u P"
  shows "rs_dec \<alpha> f who u = Some P"
proof -
  let ?A = "agreeing \<alpha> P u (set who)"
  let ?ag = "filter (\<lambda>i. i \<in> ?A) who"
  let ?bs = "take (f + 1) ?ag"
  have "set ?ag = ?A" by (auto simp add: agreeing_def)
  moreover have "distinct ?ag" using d by simp
  ultimately have "length ?ag = card ?A" by (metis distinct_card)
  then have len: "f + 1 \<le> length ?ag" using near_agreeing[OF _ n] by simp
  have mem: "?bs \<in> set (ksub (f + 1) who)" by (rule ksub_take_filter[OF len])
  have bl: "length ?bs = f + 1" using len by simp
  have bd: "distinct ?bs" using d by simp
  have bsub: "set ?bs \<subseteq> ?A" using set_take_subset[of "f + 1" ?ag] by auto
  have binj: "inj_on \<alpha> (set ?bs)" using inj by (rule inj_on_subset) (use bsub in \<open>auto simp add: agreeing_def\<close>)
  have "interp \<alpha> ?bs u = P"
    by (rule interp_eq[OF bd binj bl]) (use n bsub in \<open>auto simp add: near_def agreeing_def\<close>)
  then have "P \<in> set (map (\<lambda>bs. interp \<alpha> bs u) (ksub (f + 1) who))" using mem by force
  then have "rs_dec \<alpha> f who u \<noteq> None" using n by (auto simp add: rs_dec_def find_None_iff)
  then obtain P' where P': "rs_dec \<alpha> f who u = Some P'" by auto
  have "P' = P" by (rule near_unique[OF _ inj rs_dec_sound[OF P'] n]) simp
  then show ?thesis using P' by simp
qed

section \<open>The decoder\<close>

text \<open>The value at 0 of the vector polynomial through the rows of the validators \<open>bs\<close>, column
  by column. The number of columns is the length of the first row.\<close>

definition interp0 :: "(nat \<Rightarrow> 'a::field) \<Rightarrow> nat list \<Rightarrow> (nat \<Rightarrow> 'a list) \<Rightarrow> 'a list" where
  "interp0 \<alpha> bs y = map (\<lambda>j. poly (interp \<alpha> bs (\<lambda>i. y i ! j)) 0) [0..<length (y (hd bs))]"

text \<open>The validators whose row lies, in every combination, on the polynomial decoded for that
  combination; nothing if some combination does not decode.\<close>

definition agreeing_comb :: "(nat \<Rightarrow> 'a::field) \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> 'a list list \<Rightarrow> (nat \<Rightarrow> 'a list) \<Rightarrow> nat list option" where
  "agreeing_comb \<alpha> f who cs y =
     (let ds = map (\<lambda>c. rs_dec \<alpha> f who (\<lambda>i. comb c (y i))) cs in
      if None \<in> set ds then None
      else Some (filter (\<lambda>i. list_all2 (\<lambda>c d. poly (the d) (\<alpha> i) = comb c (y i)) cs ds) who))"

lemma agreeing_comb_alt:
  "agreeing_comb \<alpha> f who cs y =
     (if \<exists>c\<in>set cs. rs_dec \<alpha> f who (\<lambda>i. comb c (y i)) = None then None
      else Some (filter (\<lambda>i. \<forall>c\<in>set cs. poly (the (rs_dec \<alpha> f who (\<lambda>i. comb c (y i)))) (\<alpha> i) = comb c (y i)) who))"
proof -
  let ?g = "\<lambda>c. rs_dec \<alpha> f who (\<lambda>i. comb c (y i))"
  have a: "None \<in> set (map ?g cs) \<longleftrightarrow> (\<exists>c\<in>set cs. ?g c = None)"
  proof
    assume "None \<in> set (map ?g cs)"
    then obtain c where c: "c \<in> set cs" "None = ?g c" by auto
    show "\<exists>c\<in>set cs. ?g c = None" by (rule bexI[OF _ c(1)]) (simp add: c(2)[symmetric])
  next
    assume "\<exists>c\<in>set cs. ?g c = None"
    then obtain c where c: "c \<in> set cs" "?g c = None" by blast
    have "None \<in> ?g ` set cs" by (rule image_eqI[OF _ c(1)]) (simp add: c(2))
    then show "None \<in> set (map ?g cs)" by simp
  qed
  have b: "list_all2 (\<lambda>c d. poly (the d) (\<alpha> i) = comb c (y i)) cs (map ?g cs)
      \<longleftrightarrow> (\<forall>c\<in>set cs. poly (the (?g c)) (\<alpha> i) = comb c (y i))" for i
    by (simp add: list_all2_map2 list_all2_same)
  show ?thesis unfolding agreeing_comb_def Let_def a b by simp
qed

text \<open>\<open>decode_interleaved\<close>: the value at 0, the agreeing validators and the others, in the
  order received. \<open>cs\<close> are the coefficient lists of the combinations.\<close>

definition decode_comb :: "(nat \<Rightarrow> 'a::field) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a list list \<Rightarrow> nat list \<Rightarrow> (nat \<Rightarrow> 'a list)
    \<Rightarrow> ('a list \<times> nat list \<times> nat list) option" where
  "decode_comb \<alpha> f need cs who y =
     (if length who < need \<or> length who < f + 1 then None
      else case agreeing_comb \<alpha> f who cs y of
        None \<Rightarrow> None
      | Some ag \<Rightarrow>
          if length ag < need \<or> length ag < f + 1 then None
          else Some (interp0 \<alpha> (take (f + 1) ag) y, ag, filter (\<lambda>i. i \<notin> set ag) who))"

lemma decode_comb_SomeD:
  assumes "decode_comb \<alpha> f need cs who y = Some (v, ag, off)"
  shows "agreeing_comb \<alpha> f who cs y = Some ag" and "need \<le> length ag" and "f + 1 \<le> length ag"
    and "v = interp0 \<alpha> (take (f + 1) ag) y" and "off = filter (\<lambda>i. i \<notin> set ag) who"
  using assms unfolding decode_comb_def
  by (cases "agreeing_comb \<alpha> f who cs y"; simp split: if_splits)+

section \<open>What a decoding says, for all coefficients\<close>

text \<open>
  The setting of \<open>certified_is_honest\<close>, for rows: the validators \<open>who\<close> are distinct with
  distinct points; at most f of them are in C; the row of every other one is the row of the
  vector polynomial \<open>Ph\<close>, whose components have degree at most f; rows and coefficient lists
  have one length.
\<close>

locale decoding =
  fixes \<alpha> :: "nat \<Rightarrow> 'a::field" and f :: nat and who :: "nat list" and C :: "nat set"
    and Ph :: "'a poly list" and y :: "nat \<Rightarrow> 'a list"
  assumes dist: "distinct who" and inj: "inj_on \<alpha> (set who)"
    and corrupt: "card (set who \<inter> C) \<le> f"
    and deg: "\<And>P. P \<in> set Ph \<Longrightarrow> degree P \<le> f"
    and honest: "\<And>i. i \<in> set who \<Longrightarrow> i \<notin> C \<Longrightarrow> y i = evalv Ph (\<alpha> i)"
    and len: "\<And>i. i \<in> set who \<Longrightarrow> length (y i) = length Ph"
begin

definition err :: "nat \<Rightarrow> 'a list" where
  "err i = map2 (-) (y i) (evalv Ph (\<alpha> i))"

definition in_kernel :: "'a list list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "in_kernel cs e \<longleftrightarrow> (\<forall>c\<in>set cs. comb c e = 0)"

lemma comb_err: "i \<in> set who \<Longrightarrow> comb c (err i) = comb c (y i) - poly (comb_poly c Ph) (\<alpha> i)"
  unfolding err_def poly_comb_poly by (rule comb_diff) (simp add: len evalv_def)

lemma err_honest: "i \<in> set who \<Longrightarrow> y i = evalv Ph (\<alpha> i) \<Longrightarrow> in_kernel cs (err i)"
  by (simp add: in_kernel_def comb_err poly_comb_poly)

text \<open>If the combinations decode and at least 2f + 1 rows agree, every decoded polynomial is
  the combination of the honest one.\<close>

lemma decoded_is_honest:
  assumes ag: "agreeing_comb \<alpha> f who cs y = Some ag" and n: "2 * f + 1 \<le> length ag" and c: "c \<in> set cs"
  shows "rs_dec \<alpha> f who (\<lambda>i. comb c (y i)) = Some (comb_poly c Ph)"
proof -
  let ?u = "\<lambda>c i. comb c (y i)"
  from ag have ne: "\<forall>c\<in>set cs. rs_dec \<alpha> f who (?u c) \<noteq> None"
    and agd: "ag = filter (\<lambda>i. \<forall>c\<in>set cs. poly (the (rs_dec \<alpha> f who (?u c))) (\<alpha> i) = ?u c i) who"
    by (auto simp add: agreeing_comb_alt split: if_splits)
  from ne c obtain Pc where Pc: "rs_dec \<alpha> f who (?u c) = Some Pc" by auto
  have nr: "near \<alpha> f (set who) (?u c) Pc" by (rule rs_dec_sound[OF Pc])
  let ?G = "set ag - C"
  have agsub: "set ag \<subseteq> set who" using agd by auto
  have "distinct ag" using agd dist by simp
  then have "card (set ag) = length ag" by (rule distinct_card)
  moreover have "card (set ag) \<le> card (?G \<union> (set who \<inter> C))"
    by (rule card_mono) (use agsub in auto)
  moreover have "card (?G \<union> (set who \<inter> C)) \<le> card ?G + card (set who \<inter> C)" by (rule card_Un_le)
  ultimately have cG: "f < card ?G" using n corrupt by linarith
  have "Pc = comb_poly c Ph"
  proof (rule poly_eq_of_agree[where d = f and A = ?G and \<alpha> = \<alpha>])
    show "degree Pc \<le> f" using nr by (simp add: near_def)
    show "degree (comb_poly c Ph) \<le> f" by (rule degree_comb_poly) (use deg in auto)
    show "finite ?G" by simp
    show "inj_on \<alpha> ?G" using inj by (rule inj_on_subset) (use agsub in auto)
    show "f < card ?G" by (rule cG)
    fix i assume i: "i \<in> ?G"
    then have iw: "i \<in> set who" and iC: "i \<notin> C" using agsub by auto
    have "poly Pc (\<alpha> i) = ?u c i" using i agd c Pc by auto
    also have "\<dots> = poly (comb_poly c Ph) (\<alpha> i)" by (simp add: honest[OF iw iC] poly_comb_poly)
    finally show "poly Pc (\<alpha> i) = poly (comb_poly c Ph) (\<alpha> i)" .
  qed
  then show ?thesis using Pc by simp
qed

text \<open>The agreeing rows are those whose error is in the kernel of the combinations, and the
  value differs from the honest one by a vector in that kernel.\<close>

theorem decode_comb_exact:
  assumes dec: "decode_comb \<alpha> f need cs who y = Some (v, ag, off)" and need: "2 * f + 1 \<le> need"
    and clen: "\<And>c. c \<in> set cs \<Longrightarrow> length c = length Ph"
  shows "ag = filter (\<lambda>i. in_kernel cs (err i)) who"
    and "off = filter (\<lambda>i. \<not> in_kernel cs (err i)) who"
    and "in_kernel cs (map2 (-) v (evalv Ph 0))"
    and "length v = length Ph"
proof -
  note d = decode_comb_SomeD[OF dec]
  define ag' where "ag' = ag"
  have ac: "agreeing_comb \<alpha> f who cs y = Some ag'" and l: "need \<le> length ag'" "f + 1 \<le> length ag'"
    and v: "v = interp0 \<alpha> (take (f + 1) ag') y" and off: "off = filter (\<lambda>i. i \<notin> set ag') who"
    using d by (simp_all add: ag'_def)
  have n: "2 * f + 1 \<le> length ag'" using l need by simp
  have hon: "rs_dec \<alpha> f who (\<lambda>i. comb c (y i)) = Some (comb_poly c Ph)" if "c \<in> set cs" for c
    by (rule decoded_is_honest[OF ac n that])
  have "Some ag' = Some (filter (\<lambda>i. \<forall>c\<in>set cs. poly (the (rs_dec \<alpha> f who (\<lambda>i. comb c (y i)))) (\<alpha> i) = comb c (y i)) who)"
    using ac hon by (simp add: agreeing_comb_alt split: if_splits)
  then have agd0: "ag' = filter (\<lambda>i. \<forall>c\<in>set cs. poly (the (rs_dec \<alpha> f who (\<lambda>i. comb c (y i)))) (\<alpha> i) = comb c (y i)) who"
    by simp
  have agd: "ag' = filter (\<lambda>i. \<forall>c\<in>set cs. poly (comb_poly c Ph) (\<alpha> i) = comb c (y i)) who"
    unfolding agd0 by (rule filter_cong[OF refl]) (simp add: hon)
  have ker: "ag' = filter (\<lambda>i. in_kernel cs (err i)) who"
    unfolding agd
  proof (rule filter_cong[OF refl])
    fix i assume i: "i \<in> set who"
    have "comb c (err i) = 0 \<longleftrightarrow> poly (comb_poly c Ph) (\<alpha> i) = comb c (y i)" for c
      using comb_err[OF i, of c] by auto
    then show "(\<forall>c\<in>set cs. poly (comb_poly c Ph) (\<alpha> i) = comb c (y i)) = in_kernel cs (err i)"
      by (simp add: in_kernel_def)
  qed
  show A: "ag = filter (\<lambda>i. in_kernel cs (err i)) who" using ker by (simp add: ag'_def)
  have "filter (\<lambda>i. i \<notin> set ag') who = filter (\<lambda>i. \<not> in_kernel cs (err i)) who"
    by (rule filter_cong[OF refl]) (simp add: ker)
  then show "off = filter (\<lambda>i. \<not> in_kernel cs (err i)) who" using off by simp
  let ?bs = "take (f + 1) ag'"
  have bd: "distinct ?bs" using agd dist by simp
  have bl: "length ?bs = f + 1" using l by simp
  have bsub: "set ?bs \<subseteq> set ag'" by (rule set_take_subset)
  have bwho: "set ?bs \<subseteq> set who" using bsub agd by auto
  have binj: "inj_on \<alpha> (set ?bs)" using inj by (rule inj_on_subset) (rule bwho)
  have hd: "hd ?bs \<in> set ?bs" using bl by (cases ?bs) auto
  have cols: "length (y (hd ?bs)) = length Ph" using len hd bwho by auto
  let ?L = "map (\<lambda>j. interp \<alpha> ?bs (\<lambda>i. y i ! j)) [0..<length Ph]"
  have vL: "v = evalv ?L 0" unfolding v interp0_def cols by (simp add: evalv_def)
  show "length v = length Ph" unfolding vL by (simp add: evalv_def)
  have degL: "\<forall>P\<in>set ?L. degree P \<le> f" using interp_props(1)[OF bd binj] bl by auto
  have rowL: "evalv ?L (\<alpha> i) = y i" if "i \<in> set ?bs" for i
  proof -
    have "evalv ?L (\<alpha> i) = map (\<lambda>j. y i ! j) [0..<length Ph]"
      using interp_props(2)[OF bd binj that] by (simp add: evalv_def)
    also have "\<dots> = y i"
    proof -
      have li: "length (y i) = length Ph" using len[of i] that bwho by auto
      show ?thesis using map_nth[of "y i"] by (simp add: li)
    qed
    finally show ?thesis .
  qed
  show "in_kernel cs (map2 (-) v (evalv Ph 0))"
    unfolding in_kernel_def
  proof
    fix c assume c: "c \<in> set cs"
    have "comb_poly c ?L = comb_poly c Ph"
    proof (rule poly_eq_of_agree[where d = f and A = "set ?bs" and \<alpha> = \<alpha>])
      show "degree (comb_poly c ?L) \<le> f" by (rule degree_comb_poly[OF degL])
      show "degree (comb_poly c Ph) \<le> f" by (rule degree_comb_poly) (use deg in auto)
      show "finite (set ?bs)" by simp
      show "inj_on \<alpha> (set ?bs)" by (rule binj)
      show "f < card (set ?bs)" using bd bl by (simp add: distinct_card)
      fix i assume i: "i \<in> set ?bs"
      then have "i \<in> set ag'" using bsub by auto
      then have h: "poly (comb_poly c Ph) (\<alpha> i) = comb c (y i)" using agd c by auto
      have "poly (comb_poly c ?L) (\<alpha> i) = comb c (evalv ?L (\<alpha> i))" by (rule poly_comb_poly)
      also have "\<dots> = comb c (y i)" by (simp only: rowL[OF i])
      also have "\<dots> = poly (comb_poly c Ph) (\<alpha> i)" by (simp only: h)
      finally show "poly (comb_poly c ?L) (\<alpha> i) = poly (comb_poly c Ph) (\<alpha> i)" .
    qed
    then have "comb c (evalv ?L 0) = comb c (evalv Ph 0)" by (metis poly_comb_poly)
    moreover have "comb c (map2 (-) v (evalv Ph 0)) = comb c v - comb c (evalv Ph 0)"
      by (rule comb_diff) (simp add: vL evalv_def)
    ultimately show "comb c (map2 (-) v (evalv Ph 0)) = 0" by (simp add: vL)
  qed
qed

text \<open>If no row off the honest polynomial has its error in the kernel, the decoder's answer is
  the rule of \<open>C1_Quorum\<close>: the honest value, and the rows on the honest polynomial.\<close>

theorem decode_comb_honest:
  assumes dec: "decode_comb \<alpha> f need cs who y = Some (v, ag, off)" and need: "2 * f + 1 \<le> need"
    and clen: "\<And>c. c \<in> set cs \<Longrightarrow> length c = length Ph"
    and nok: "\<And>i. i \<in> set who \<Longrightarrow> in_kernel cs (err i) \<Longrightarrow> y i = evalv Ph (\<alpha> i)"
  shows "v = evalv Ph 0" and "ag = filter (\<lambda>i. y i = evalv Ph (\<alpha> i)) who"
    and "off = filter (\<lambda>i. y i \<noteq> evalv Ph (\<alpha> i)) who"
proof -
  note ex = decode_comb_exact[OF dec need clen]
  have iff: "in_kernel cs (err i) \<longleftrightarrow> y i = evalv Ph (\<alpha> i)" if "i \<in> set who" for i
    using nok[OF that] err_honest[OF that] by blast
  have "filter (\<lambda>i. in_kernel cs (err i)) who = filter (\<lambda>i. y i = evalv Ph (\<alpha> i)) who"
    by (rule filter_cong[OF refl]) (rule iff)
  then show A: "ag = filter (\<lambda>i. y i = evalv Ph (\<alpha> i)) who" using ex(1) by simp
  have "filter (\<lambda>i. \<not> in_kernel cs (err i)) who = filter (\<lambda>i. y i \<noteq> evalv Ph (\<alpha> i)) who"
    by (rule filter_cong[OF refl]) (simp add: iff)
  then show "off = filter (\<lambda>i. y i \<noteq> evalv Ph (\<alpha> i)) who" using ex(2) by simp
  note d = decode_comb_SomeD[OF dec]
  have l: "f + 1 \<le> length ag" and v: "v = interp0 \<alpha> (take (f + 1) ag) y" using d by simp_all
  let ?bs = "take (f + 1) ag"
  have bd: "distinct ?bs" using A dist by simp
  have bl: "length ?bs = f + 1" using l by simp
  have bsub: "set ?bs \<subseteq> set ag" by (rule set_take_subset)
  have bwho: "set ?bs \<subseteq> set who" using bsub A by auto
  have binj: "inj_on \<alpha> (set ?bs)" using inj by (rule inj_on_subset) (rule bwho)
  have hd: "hd ?bs \<in> set ?bs" using bl by (cases ?bs) auto
  have cols: "length (y (hd ?bs)) = length Ph" using len hd bwho by auto
  have "interp \<alpha> ?bs (\<lambda>i. y i ! j) = Ph ! j" if j: "j < length Ph" for j
  proof (rule interp_eq[OF bd binj bl])
    show "degree (Ph ! j) \<le> f" using deg j by simp
    fix i assume "i \<in> set ?bs"
    then have "y i = evalv Ph (\<alpha> i)" using bsub A by auto
    then show "y i ! j = poly (Ph ! j) (\<alpha> i)" using j by (simp add: evalv_def)
  qed
  then have "v = map (\<lambda>j. poly (Ph ! j) 0) [0..<length Ph]"
    unfolding v interp0_def cols by simp
  also have "\<dots> = evalv Ph 0" unfolding evalv_def by (rule nth_equalityI) simp_all
  finally show "v = evalv Ph 0" .
qed

text \<open>It does not refuse when the rows in C are within the decoding radius and \<open>need\<close> rows are
  honest. With n = 3f + 1 rows of which f are wrong, 2f + f + 1 \<le> n.\<close>

theorem decode_comb_complete:
  assumes radius: "2 * card (set who \<inter> C) + (f + 1) \<le> length who"
    and enough: "need \<le> card (set who - C)" and need: "f + 1 \<le> need"
  shows "decode_comb \<alpha> f need cs who y \<noteq> None"
proof -
  let ?u = "\<lambda>c i. comb c (y i)"
  have cw: "card (set who) = length who" using dist by (rule distinct_card)
  have nearH: "near \<alpha> f (set who) (?u c) (comb_poly c Ph)" for c
  proof -
    have "set who - agreeing \<alpha> (comb_poly c Ph) (?u c) (set who) \<subseteq> set who \<inter> C"
      using honest by (auto simp add: agreeing_def poly_comb_poly)
    then have "card (set who - agreeing \<alpha> (comb_poly c Ph) (?u c) (set who)) \<le> card (set who \<inter> C)"
      by (intro card_mono) auto
    moreover have "degree (comb_poly c Ph) \<le> f" by (rule degree_comb_poly) (use deg in auto)
    ultimately show ?thesis using radius cw by (simp add: near_def)
  qed
  have decH: "rs_dec \<alpha> f who (?u c) = Some (comb_poly c Ph)" for c
    by (rule rs_dec_complete[OF dist inj nearH])
  define ag where "ag = filter (\<lambda>i. \<forall>c\<in>set cs. poly (comb_poly c Ph) (\<alpha> i) = ?u c i) who"
  have ac: "agreeing_comb \<alpha> f who cs y = Some ag"
    by (simp add: agreeing_comb_alt decH ag_def)
  have "set who - C \<subseteq> set ag" using honest by (auto simp add: ag_def poly_comb_poly)
  then have "card (set who - C) \<le> card (set ag)" by (intro card_mono) auto
  also have "\<dots> \<le> length ag" by (rule card_length)
  finally have la: "need \<le> length ag" using enough by simp
  have "card (set who - C) \<le> card (set who)" by (intro card_mono) auto
  then have "need \<le> length who" using enough cw by simp
  then show ?thesis using la need by (simp add: decode_comb_def ac)
qed

end

end
