theory Dealt_Session
  imports Full_Wire MPC_Adaptive.Dealt_Rows
begin

text \<open>
  The dealers as parties of the session.

  \<open>Core_Protocol\<close> draws the sharings a session works on as uniform sharings: \<open>smu\<close> (one row
  per key bit, secret uniform and nonzero) and \<open>rmu\<close> (the rows of the randomness r). In the
  code no such sharing is drawn. Every member deals: for each chunk it draws a secret and d
  further coefficients and sends each member one share (\<open>Party::deal\<close>). A member then computes k
  rows per chunk, row \<open>(j, c) = \<Sum>i. \<alpha>_i ^ j * (share of chunk c from dealer i)\<close>
  (\<open>vandermonde_extractor\<close>, \<open>Party::receive_deals\<close>). The collectors publish the square of the
  secret of every main row; the rows whose square is 0 are dropped and the first \<open>length bl\<close>
  of the others become the bit candidates (\<open>select_rows\<close>); further rows are the rows of r
  (\<open>Party::keygen_output\<close>). With too few nonzero rows the attempt is discarded.

  This theory puts that into the session. Its randomness is one sharing per dealer and chunk
  (\<open>dmu\<close>), and besides it what \<open>Full_State\<close> draws. A corrupted set C sees
  \<^item> the whole sharing of every dealer in C (its seed gives them),
  \<^item> the share every member of C received from every dealer (its inbox, dealer by dealer),
  \<^item> the squares of all main rows, the zero ones included,
  \<^item> and, when there are enough rows, the view of \<open>Full_State\<close> of the session on the
    selected rows and the rows of r.
  \<open>dproj\<close> reads the base session off the dealt one. Theorem \<open>dealt_ext\<close> is the obligation of
  \<open>leak_ext\<close>: that view, jointly with the base randomness, is a function of the base view and
  of independent randomness. So the session with dealers is again an instance of
  \<open>attempt_keygen\<close> (\<open>dl.ext\<close>), with the simulator of the base session.

  The proof has no counting in it. For a corrupted set C of at most d members there are k
  dealers outside C (\<open>k + d \<le> n\<close>), and the Vandermonde matrix on their points has an inverse.
  So the extracted rows at any set of positions can be moved to any other values by adding to
  the sharings of those k dealers, without changing what C holds of the sharings it did not
  deal itself except through its shares of the moved rows. \<open>sg\<close> exchanges the selected rows
  and the rows of r of a dealing with an independent base randomness. It is an involution of
  a finite set on which both are uniform, so it preserves the joint distribution; after it,
  the base randomness is the independent one, and the dealers' view is a function of the
  first dealing and of what C holds of the base randomness.

  Consequences that are no longer assumptions about the base session: that the bit
  candidates have uniform nonzero secrets (they are the selected rows), and that r is a
  uniform sharing (it is extracted). What stays as drawn: the blinds and masks of
  \<open>Full_State\<close>, which in the code are extracted rows as well.

  All n members deal and follow the protocol here; a corrupted dealer is one whose sharing C
  knows. Dealers that send wrong shares are the subject of \<open>Wire_Errors\<close>.
\<close>

section \<open>Tools\<close>

lemma involution_uniform:
  assumes "finite A" and cl: "\<And>x. x \<in> A \<Longrightarrow> f x \<in> A" and inv: "\<And>x. x \<in> A \<Longrightarrow> f (f x) = x"
  shows "map_spmf f (spmf_of_set A) = spmf_of_set A"
proof -
  have inj: "inj_on f A" by (rule inj_on_inverseI[where g=f]) (rule inv)
  have "f ` A = A"
  proof
    show "f ` A \<subseteq> A" using cl by auto
    show "A \<subseteq> f ` A"
    proof
      fix x assume x: "x \<in> A"
      have "f (f x) \<in> f ` A" using cl[OF x] by (rule imageI)
      then show "x \<in> f ` A" by (simp add: inv[OF x])
    qed
  qed
  then show ?thesis using inj by (simp add: map_spmf_of_set_inj_on)
qed

lemma iid_uniform_set:
  assumes fin: "finite S"
  shows "iid k (spmf_of_set S) = spmf_of_set {zs. set zs \<subseteq> S \<and> length zs = k}"
proof (induction k)
  case 0
  have "{zs. set zs \<subseteq> S \<and> length zs = 0} = {[]}" by auto
  then show ?case by (simp add: spmf_of_set_singleton)
next
  case (Suc k)
  let ?T = "{zs. set zs \<subseteq> S \<and> length zs = k}"
  have fT: "finite ?T" by (rule finite_lists_length_eq[OF fin])
  have img: "(\<lambda>(z, zs). z # zs) ` (S \<times> ?T) = {zs. set zs \<subseteq> S \<and> length zs = Suc k}"
  proof
    show "(\<lambda>(z, zs). z # zs) ` (S \<times> ?T) \<subseteq> {zs. set zs \<subseteq> S \<and> length zs = Suc k}" by auto
    show "{zs. set zs \<subseteq> S \<and> length zs = Suc k} \<subseteq> (\<lambda>(z, zs). z # zs) ` (S \<times> ?T)"
    proof
      fix zs assume "zs \<in> {zs. set zs \<subseteq> S \<and> length zs = Suc k}"
      then obtain y ys where "zs = y # ys" "y \<in> S" "set ys \<subseteq> S" "length ys = k"
        by (cases zs) auto
      then have "zs = (\<lambda>(z, zs). z # zs) (y, ys)" "(y, ys) \<in> S \<times> ?T" by simp_all
      then show "zs \<in> (\<lambda>(z, zs). z # zs) ` (S \<times> ?T)" by (rule image_eqI)
    qed
  qed
  have inj: "inj_on (\<lambda>(z, zs). z # zs) (S \<times> ?T)" by (auto simp add: inj_on_def)
  have "iid (Suc k) (spmf_of_set S) = map_spmf (\<lambda>(z, zs). z # zs) (pair_spmf (spmf_of_set S) (spmf_of_set ?T))"
    by (simp add: Suc.IH pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = spmf_of_set {zs. set zs \<subseteq> S \<and> length zs = Suc k}"
    by (simp add: pair_spmf_of_set[OF fin fT] map_spmf_of_set_inj_on[OF inj] img)
  finally show ?case .
qed

text \<open>The position of an element in a list without repetitions.\<close>

definition pidx :: "'a list \<Rightarrow> 'a \<Rightarrow> nat" where
  "pidx ps p = the (map_of (zip ps [0..<length ps]) p)"

lemma pidx_nth: "distinct ps \<Longrightarrow> i < length ps \<Longrightarrow> pidx ps (ps ! i) = i"
  by (simp add: pidx_def map_of_zip_nth)

lemma pidx_mem:
  assumes "distinct ps" "p \<in> set ps"
  shows "pidx ps p < length ps" "ps ! pidx ps p = p"
proof -
  obtain i where i: "i < length ps" "ps ! i = p" using assms(2) by (auto simp add: in_set_conv_nth)
  have "pidx ps p = i" using pidx_nth[OF assms(1) i(1)] i(2) by simp
  then show "pidx ps p < length ps" "ps ! pidx ps p = p" using i by simp_all
qed

text \<open>A sharing as its layers: layer 0 is the secret, layer \<open>l + 1\<close> the coefficient of
  \<open>X ^ (l + 1)\<close>. Every layer is a vector over the chunk index.\<close>

definition lay :: "('c \<Rightarrow> 'f) \<times> ('c \<Rightarrow> 'f) list \<Rightarrow> nat \<Rightarrow> 'c \<Rightarrow> 'f" where
  "lay q l = (case l of 0 \<Rightarrow> fst q | Suc l' \<Rightarrow> snd q ! l')"

definition mk :: "nat \<Rightarrow> (nat \<Rightarrow> 'c \<Rightarrow> 'f) \<Rightarrow> ('c \<Rightarrow> 'f) \<times> ('c \<Rightarrow> 'f) list" where
  "mk d f = (f 0, map (\<lambda>l. f (Suc l)) [0..<d])"

lemma lay_mk: "l \<le> d \<Longrightarrow> lay (mk d f) l = f l"
  by (cases l) (simp_all add: lay_def mk_def)

lemma mk_lay: "length (snd q) = d \<Longrightarrow> mk d (lay q) = q"
proof -
  assume l: "length (snd q) = d"
  have "map (\<lambda>l. snd q ! l) [0..<d] = snd q" using l map_nth[of "snd q"] by simp
  then show ?thesis by (simp add: mk_def lay_def prod_eq_iff)
qed

lemma mk_cong: "(\<And>l. l \<le> d \<Longrightarrow> f l = g l) \<Longrightarrow> mk d f = mk d g"
  by (simp add: mk_def)

lemma length_snd_mk [simp]: "length (snd (mk d f)) = d"
  by (simp add: mk_def)

lemma shamir_eval_lay:
  fixes q :: "('c \<Rightarrow> 'f::field) \<times> ('c \<Rightarrow> 'f) list"
  shows "shamir_eval (fst q) (snd q) x c = (\<Sum>l<Suc (length (snd q)). lay q l c * x ^ l)"
proof -
  obtain s cs where q: "q = (s, cs)" by (cases q)
  have nth: "(s c # map (\<lambda>v. v c) cs) ! l = lay q l c" if "l < Suc (length cs)" for l
    using that by (cases l) (simp_all add: lay_def q)
  have "shamir_eval s cs x c = poly (Poly (s c # map (\<lambda>v. v c) cs)) x"
    by (simp only: shamir_eval_def)
  also have "\<dots> = (\<Sum>l<length (s c # map (\<lambda>v. v c) cs). (s c # map (\<lambda>v. v c) cs) ! l * x ^ l)"
    by (rule poly_Poly_sum)
  also have "\<dots> = (\<Sum>l<Suc (length cs). lay q l c * x ^ l)"
    by (rule sum.cong) (simp_all add: nth)
  finally show ?thesis unfolding q by simp
qed

lemma ksh_lay: "length (snd q) = d \<Longrightarrow> ksh xs q m c = (\<Sum>l<Suc d. lay q l c * (xs ! m) ^ l)"
  using shamir_eval_lay[of q "xs ! m" c] by (simp add: ksh_def)

text \<open>The Vandermonde matrix at distinct points has a right inverse.\<close>

lemma vand_inverse:
  fixes as :: "'f::{field,finite} list"
  assumes d: "distinct as"
  shows "\<exists>M :: nat \<Rightarrow> nat \<Rightarrow> 'f. \<forall>j<length as. \<forall>j'.
           (\<Sum>a<length as. (as ! a) ^ j * M a j') = (if j = j' then 1 else 0)"
proof -
  let ?k = "length as"
  let ?A = "{xs :: (unit \<Rightarrow> 'f) list. length xs = ?k}"
  have fin: "finite ?A" using finite_lists_length_eq[of "UNIV :: (unit \<Rightarrow> 'f) set" ?k] by simp
  have inj: "inj_on (vext as) ?A" by (rule vext_inj[OF d])
  have sub: "vext as ` ?A \<subseteq> ?A" by auto
  have "card (vext as ` ?A) = card ?A" using inj by (rule card_image)
  then have img: "vext as ` ?A = ?A" using sub fin by (simp add: card_subset_eq)
  have ex: "\<exists>ys. vext as ys = map (\<lambda>j. \<lambda>_ :: unit. if j = j' then 1 else 0) [0..<?k]" for j'
  proof -
    have "map (\<lambda>j. \<lambda>_ :: unit. if j = j' then (1 :: 'f) else 0) [0..<?k] \<in> ?A" by simp
    then have "map (\<lambda>j. \<lambda>_ :: unit. if j = j' then (1 :: 'f) else 0) [0..<?k] \<in> vext as ` ?A" by (simp only: img)
    then show ?thesis by auto
  qed
  obtain Y where Y: "\<And>j'. vext as (Y j') = map (\<lambda>j. \<lambda>_ :: unit. if j = j' then 1 else 0) [0..<?k]"
    using ex by metis
  define M where "M a j' = (Y j' ! a) ()" for a j'
  have "(\<Sum>a<?k. (as ! a) ^ j * M a j') = (if j = j' then 1 else 0)" if j: "j < ?k" for j j'
  proof -
    have "vext as (Y j') ! j = (\<lambda>_. if j = j' then 1 else 0)" using j by (simp add: Y)
    then have "(\<lambda>c. \<Sum>i<?k. (as ! i) ^ j * (Y j' ! i) c) = (\<lambda>_ :: unit. if j = j' then 1 else 0)"
      using j by (simp add: vext_nth)
    then have "(\<Sum>i<?k. (as ! i) ^ j * (Y j' ! i) ()) = (if j = j' then 1 else 0)" by (rule fun_cong)
    then show ?thesis by (simp add: M_def)
  qed
  then show ?thesis by blast
qed

section \<open>The session with dealers\<close>

type_synonym 'ch dshr = "('ch \<Rightarrow> gf3329) \<times> ('ch \<Rightarrow> gf3329) list"

text \<open>
  k is the number of rows extracted per chunk, \<open>'ch\<close> the chunk index. A position is a pair
  \<open>(j, c)\<close> of a row \<open>j < k\<close> and a chunk. \<open>mp\<close> lists the positions of the main rows in the
  order in which the code selects from them, \<open>wp\<close> gives the position of every row of r.
  \<open>k + d \<le> n\<close>: at least k dealers are outside any corrupted set of at most d members (in the
  code k is the number of members minus the bound on corrupt ones, and the bound is d in a
  session from which nobody has been excluded).
\<close>

locale core_dealt = core_full rho_gen enc rho_of that_of A Ls Le bl encaps decaps kem_key_gen n d slot_list \<kappa> kty
  for rho_gen :: "'rho spmf"
    and enc :: "'rho \<Rightarrow> ('m::finite \<Rightarrow> gf3329) \<Rightarrow> 'ek"
    and rho_of :: "'ek \<Rightarrow> 'rho"
    and that_of :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and A :: "'rho \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and Ls Le :: "('b::finite \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and bl :: "'b list"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m + 'w::finite \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list"
    and \<kappa> :: nat
    and kty :: "'kk::finite itself" +
  fixes k :: nat
    and mp :: "(nat \<times> 'ch::finite) list"
    and wp :: "'w \<Rightarrow> nat \<times> 'ch"
  assumes kd: "k + d \<le> n"
    and mp_distinct: "distinct mp"
    and mp_lt: "p \<in> set mp \<Longrightarrow> fst p < k"
    and wp_inj: "inj wp"
    and wp_lt: "fst (wp w) < k"
    and wp_mp: "wp w \<notin> set mp"
begin

subsection \<open>Dealing, extraction, selection\<close>

definition dmu :: "'ch dshr list spmf" where
  "dmu = iid n (dsh d)"

text \<open>Layer l of the row extracted at a position.\<close>

definition xl :: "'ch dshr list \<Rightarrow> nat \<Rightarrow> nat \<times> 'ch \<Rightarrow> gf3329" where
  "xl qs l p = (\<Sum>i<n. pts ! i ^ fst p * lay (qs ! i) l (snd p))"

definition nzp :: "'ch dshr list \<Rightarrow> (nat \<times> 'ch) list" where
  "nzp qs = filter (\<lambda>p. xl qs 0 p \<noteq> 0) mp"

definition dok :: "'ch dshr list \<Rightarrow> bool" where
  "dok qs \<longleftrightarrow> length bl \<le> length (nzp qs)"

definition selp :: "'ch dshr list \<Rightarrow> (nat \<times> 'ch) list" where
  "selp qs = take (length bl) (nzp qs)"

text \<open>The base session of a dealing: the selected rows as the sharing of the bit candidates,
  the rows at \<open>wp\<close> as the sharing of r.\<close>

definition dproj :: "'ch dshr list \<Rightarrow> ('b, 'w) zrand" where
  "dproj qs = ((map (xl qs 0) (selp qs), map (\<lambda>l. \<lambda>b. xl qs (Suc l) (selp qs ! idx b)) [0..<d]),
               mk d (\<lambda>l w. xl qs l (wp w)))"

text \<open>What a set C sees of a dealing.\<close>

definition dvw :: "nat set \<Rightarrow> 'ch dshr list
    \<Rightarrow> 'ch dshr option list \<times> (nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) list \<times> gf3329 list" where
  "dvw C qs = (map (\<lambda>i. if i \<in> C then Some (qs ! i) else None) [0..<n],
               map (\<lambda>i. kview pts C (qs ! i)) [0..<n],
               map (\<lambda>p. xl qs 0 p * xl qs 0 p) mp)"

definition dres :: "nat set \<Rightarrow> 'ch dshr option list \<times> (nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) list \<times> gf3329 list
    \<Rightarrow> 'ch dshr option list \<times> (nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) list \<times> gf3329 list" where
  "dres C v = (map (\<lambda>i. if i \<in> C then fst v ! i else None) [0..<n],
               map (\<lambda>i. \<lambda>j. if j \<in> C then (fst (snd v) ! i) j else None) [0..<n],
               snd (snd v))"

lemma dvw_res: "C \<subseteq> C' \<Longrightarrow> dvw C qs = dres C (dvw C' qs)"
  by (auto simp add: dvw_def dres_def kview_def fun_eq_iff)

subsection \<open>The supports\<close>

definition SD :: "'ch dshr list set" where
  "SD = {qs. set qs \<subseteq> UNIV \<times> {cs. length cs = d} \<and> length qs = n}"

definition SB :: "('b, 'w) zrand set" where
  "SB = ({xs. set xs \<subseteq> gf_units \<and> length xs = length bl} \<times> {cs. length cs = d}) \<times> (UNIV \<times> {cs. length cs = d})"

lemma fin_len: "finite {cs :: ('x::finite \<Rightarrow> gf3329) list. length cs = d}"
  using finite_lists_length_eq[of "UNIV :: ('x \<Rightarrow> gf3329) set" d] by simp

lemma fin_SD: "finite SD"
  unfolding SD_def by (rule finite_lists_length_eq) (simp add: fin_len)

lemma fin_SB: "finite SB"
proof -
  have "finite {xs :: gf3329 list. set xs \<subseteq> gf_units \<and> length xs = length bl}"
    by (rule finite_lists_length_eq) simp
  then show ?thesis unfolding SB_def by (simp add: fin_len)
qed

lemma dmu_uniform: "dmu = spmf_of_set SD"
proof -
  have "dsh d = spmf_of_set (UNIV \<times> {cs :: ('ch \<Rightarrow> gf3329) list. length cs = d})"
    by (simp add: dsh_def iid_uniform_lists pair_spmf_of_set fin_len)
  then show ?thesis unfolding dmu_def SD_def by (simp add: iid_uniform_set fin_len)
qed

lemma smuz_uniform: "smuz = spmf_of_set SB"
proof -
  have a: "smu = spmf_of_set ({xs. set xs \<subseteq> gf_units \<and> length xs = length bl} \<times> {cs. length cs = d})"
    unfolding smu_def
    by (simp add: iid_uniform_set iid_uniform_lists pair_spmf_of_set fin_len finite_lists_length_eq)
  have b: "(rmu :: (('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list) spmf) = spmf_of_set (UNIV \<times> {cs. length cs = d})"
    unfolding rmu_def by (simp add: iid_uniform_lists pair_spmf_of_set fin_len)
  have "finite ({xs :: gf3329 list. set xs \<subseteq> gf_units \<and> length xs = length bl} \<times> {cs :: ('b \<Rightarrow> gf3329) list. length cs = d})"
    by (simp add: fin_len finite_lists_length_eq)
  then show ?thesis unfolding smuz_def SB_def a b by (simp add: pair_spmf_of_set fin_len)
qed

lemma SD_nth:
  assumes "qs \<in> SD" "i < n"
  shows "length (snd (qs ! i)) = d"
proof -
  have "qs ! i \<in> set qs" using assms by (simp add: SD_def)
  then have "qs ! i \<in> UNIV \<times> {cs. length cs = d}" using assms(1) by (auto simp add: SD_def)
  then show ?thesis by auto
qed

lemma SB_D:
  assumes "r \<in> SB"
  shows "length (fst (fst r)) = length bl" "set (fst (fst r)) \<subseteq> gf_units"
    "length (snd (fst r)) = d" "length (snd (snd r)) = d"
  using assms by (auto simp add: SB_def)

lemma idx_nth:
  assumes "i < length bl"
  shows "idx (bl ! i) = i"
proof -
  have "bl ! idx (bl ! i) = bl ! i" by (rule idx(2))
  then show ?thesis using bl(1) idx(1)[of "bl ! i"] assms by (simp add: nth_eq_iff_index_eq)
qed

lemma selp_props:
  shows "distinct (selp qs)" and "set (selp qs) \<subseteq> set mp"
    and "p \<in> set (selp qs) \<Longrightarrow> xl qs 0 p \<noteq> 0"
    and "p \<in> set (selp qs) \<Longrightarrow> fst p < k"
    and "wp w \<notin> set (selp qs)"
    and "dok qs \<Longrightarrow> length (selp qs) = length bl"
proof -
  show "distinct (selp qs)" using mp_distinct by (simp add: selp_def nzp_def)
  show s: "set (selp qs) \<subseteq> set mp" by (auto simp add: selp_def nzp_def dest: in_set_takeD)
  show "p \<in> set (selp qs) \<Longrightarrow> xl qs 0 p \<noteq> 0" by (auto simp add: selp_def nzp_def dest: in_set_takeD)
  show "p \<in> set (selp qs) \<Longrightarrow> fst p < k" by (rule mp_lt) (use s in auto)
  show "wp w \<notin> set (selp qs)" using s wp_mp[of w] by auto
  show "dok qs \<Longrightarrow> length (selp qs) = length bl" by (simp add: selp_def dok_def)
qed

subsection \<open>Moving extracted rows\<close>

text \<open>For a set C of at most d members: a matrix that is zero on the dealers in C and a right
  inverse of the extraction.\<close>

lemma pivot_matrix:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
  shows "\<exists>M :: nat \<Rightarrow> nat \<Rightarrow> gf3329. (\<forall>i\<in>C. \<forall>j'. M i j' = 0)
     \<and> (\<forall>j<k. \<forall>j'<k. (\<Sum>i<n. pts ! i ^ j * M i j') = (if j = j' then 1 else 0))"
proof -
  define av where "av = sorted_list_of_set ({..<n} - C)"
  have fC: "finite C" using C(1) by (rule finite_subset) simp
  have av: "distinct av" "set av = {..<n} - C" by (simp_all add: av_def)
  have "length av = card ({..<n} - C)" using distinct_card[OF av(1)] av(2) by simp
  also have "\<dots> = n - card C" using C(1) fC by (simp add: card_Diff_subset)
  finally have lav: "k \<le> length av" using kd C(2) by simp
  define pv where "pv = take k av"
  have pv: "distinct pv" "set pv \<subseteq> {..<n} - C" "length pv = k"
    using av lav by (auto simp add: pv_def dest: in_set_takeD)
  define as where "as = map ((!) pts) pv"
  have lp: "length pts = n" by (rule gf_points(3)[OF mpc_n_le])
  have das: "distinct as" unfolding as_def
    using pv(1,2) gf_points(1)[OF mpc_n_le] lp
    by (auto simp add: distinct_map inj_on_def nth_eq_iff_index_eq subset_iff)
  have las: "length as = k" by (simp add: as_def pv(3))
  obtain M0 :: "nat \<Rightarrow> nat \<Rightarrow> gf3329"
    where M0: "\<And>j j'. j < k \<Longrightarrow> (\<Sum>a<k. (as ! a) ^ j * M0 a j') = (if j = j' then 1 else 0)"
    using vand_inverse[OF das] unfolding las by blast
  define M where "M i j' = (if i \<in> set pv then M0 (pidx pv i) j' else 0)" for i j'
  have z: "M i j' = 0" if "i \<in> C" for i j' using that pv(2) by (auto simp add: M_def)
  have s: "(\<Sum>i<n. pts ! i ^ j * M i j') = (if j = j' then 1 else 0)" if j: "j < k" for j j'
  proof -
    have bij: "bij_betw ((!) pv) {..<k} (set pv)"
      using pv(1,3) by (auto simp add: bij_betw_def inj_on_def nth_eq_iff_index_eq set_conv_nth)
    have "(\<Sum>i<n. pts ! i ^ j * M i j') = (\<Sum>i\<in>set pv. pts ! i ^ j * M0 (pidx pv i) j')"
      using pv(2) by (intro sum.mono_neutral_cong_right) (auto simp add: M_def)
    also have "\<dots> = (\<Sum>a<k. pts ! (pv ! a) ^ j * M0 (pidx pv (pv ! a)) j')"
      by (rule sum.reindex_bij_betw[OF bij, symmetric])
    also have "\<dots> = (\<Sum>a<k. (as ! a) ^ j * M0 a j')"
      by (rule sum.cong[OF refl]) (simp add: as_def pv(3) pidx_nth[OF pv(1)])
    finally show ?thesis using M0[OF j] by simp
  qed
  show ?thesis using z s by blast
qed

definition Mv :: "nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> gf3329" where
  "Mv C = (SOME M. (\<forall>i\<in>C. \<forall>j'. M i j' = 0)
     \<and> (\<forall>j<k. \<forall>j'<k. (\<Sum>i<n. pts ! i ^ j * M i j') = (if j = j' then 1 else 0)))"

lemma Mv:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
  shows "i \<in> C \<Longrightarrow> Mv C i j' = 0"
    and "j < k \<Longrightarrow> j' < k \<Longrightarrow> (\<Sum>i<n. pts ! i ^ j * Mv C i j') = (if j = j' then 1 else 0)"
proof -
  define P where "P M \<longleftrightarrow> (\<forall>i\<in>C. \<forall>j'. M i j' = 0)
     \<and> (\<forall>j<k. \<forall>j'<k. (\<Sum>i<n. pts ! i ^ j * M i j') = (if j = j' then 1 else 0))" for M :: "nat \<Rightarrow> nat \<Rightarrow> gf3329"
  have "\<exists>M. P M" unfolding P_def by (rule pivot_matrix[OF C])
  then have "P (SOME M. P M)" by (rule someI_ex)
  moreover have "Mv C = (SOME M. P M)" unfolding Mv_def P_def ..
  ultimately have "(\<forall>i\<in>C. \<forall>j'. Mv C i j' = 0)
     \<and> (\<forall>j<k. \<forall>j'<k. (\<Sum>i<n. pts ! i ^ j * Mv C i j') = (if j = j' then 1 else 0))"
    by (simp add: P_def)
  then show "i \<in> C \<Longrightarrow> Mv C i j' = 0"
    and "j < k \<Longrightarrow> j' < k \<Longrightarrow> (\<Sum>i<n. pts ! i ^ j * Mv C i j') = (if j = j' then 1 else 0)"
    by blast+
qed

text \<open>Add \<open>D l (j, c)\<close> to layer l of the row extracted at \<open>(j, c)\<close>, by changing the sharings
  of dealers outside C.\<close>

definition gsw :: "nat set \<Rightarrow> 'ch dshr list \<Rightarrow> (nat \<Rightarrow> nat \<times> 'ch \<Rightarrow> gf3329) \<Rightarrow> 'ch dshr list" where
  "gsw C qs D = map (\<lambda>i. mk d (\<lambda>l c. lay (qs ! i) l c + (\<Sum>j<k. Mv C i j * D l (j, c)))) [0..<n]"

lemma gsw_SD: "gsw C qs D \<in> SD"
  by (auto simp add: gsw_def SD_def mk_def)

lemma lay_gsw:
  assumes "i < n" "l \<le> d"
  shows "lay (gsw C qs D ! i) l c = lay (qs ! i) l c + (\<Sum>j<k. Mv C i j * D l (j, c))"
  using assms by (simp add: gsw_def lay_mk)

lemma xl_gsw:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and l: "l \<le> d" and j: "j < k"
  shows "xl (gsw C qs D) l (j, c) = xl qs l (j, c) + D l (j, c)"
proof -
  have inner: "(\<Sum>i<n. pts ! i ^ j * (\<Sum>j'<k. Mv C i j' * D l (j', c))) = D l (j, c)"
  proof -
    have "(\<Sum>i<n. pts ! i ^ j * (\<Sum>j'<k. Mv C i j' * D l (j', c)))
        = (\<Sum>i<n. \<Sum>j'<k. pts ! i ^ j * Mv C i j' * D l (j', c))"
      by (simp add: sum_distrib_left mult.assoc)
    also have "\<dots> = (\<Sum>j'<k. \<Sum>i<n. pts ! i ^ j * Mv C i j' * D l (j', c))" by (rule sum.swap)
    also have "\<dots> = (\<Sum>j'<k. (\<Sum>i<n. pts ! i ^ j * Mv C i j') * D l (j', c))"
      by (simp add: sum_distrib_right)
    also have "\<dots> = (\<Sum>j'<k. if j' = j then D l (j', c) else 0)"
      by (rule sum.cong[OF refl]) (simp add: Mv(2)[OF C j])
    also have "\<dots> = D l (j, c)" using j by (simp add: sum.delta)
    finally show ?thesis .
  qed
  have "xl (gsw C qs D) l (j, c)
      = (\<Sum>i<n. pts ! i ^ j * lay (qs ! i) l c + pts ! i ^ j * (\<Sum>j'<k. Mv C i j' * D l (j', c)))"
    unfolding xl_def by (rule sum.cong[OF refl]) (simp add: lay_gsw[OF _ l] distrib_left)
  then show ?thesis by (simp add: sum.distrib inner xl_def)
qed

lemma gsw_C:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and qs: "qs \<in> SD" and i: "i \<in> C"
  shows "gsw C qs D ! i = qs ! i"
proof -
  have i': "i < n" using i C(1) by auto
  have "gsw C qs D ! i = mk d (lay (qs ! i))" using i' by (simp add: gsw_def Mv(1)[OF C i])
  then show ?thesis by (simp add: mk_lay[OF SD_nth[OF qs i']])
qed

subsection \<open>Exchanging the base session of a dealing\<close>

text \<open>The layers of a base randomness at the positions \<open>sl\<close> of the bit candidates and at the
  positions of the rows of r.\<close>

definition nv :: "('b, 'w) zrand \<Rightarrow> (nat \<times> 'ch) list \<Rightarrow> nat \<Rightarrow> nat \<times> 'ch \<Rightarrow> gf3329" where
  "nv r sl l p = (if p \<in> set sl
       then (case l of 0 \<Rightarrow> fst (fst r) ! pidx sl p | Suc l' \<Rightarrow> (snd (fst r) ! l') (bl ! pidx sl p))
       else lay (snd r) l (Hilbert_Choice.inv wp p))"

definition Df :: "'ch dshr list \<Rightarrow> ('b, 'w) zrand \<Rightarrow> nat \<Rightarrow> nat \<times> 'ch \<Rightarrow> gf3329" where
  "Df qs r l p = (if p \<in> set (selp qs) \<union> range wp then nv r (selp qs) l p - xl qs l p else 0)"

definition sw :: "nat set \<Rightarrow> 'ch dshr list \<Rightarrow> ('b, 'w) zrand \<Rightarrow> 'ch dshr list" where
  "sw C qs r = gsw C qs (Df qs r)"

definition sg :: "nat set \<Rightarrow> ('b, 'w) zrand \<times> 'ch dshr list \<Rightarrow> ('b, 'w) zrand \<times> 'ch dshr list" where
  "sg C t = (if dok (snd t) then (dproj (snd t), sw C (snd t) (fst t)) else t)"

lemma xl_sw:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and l: "l \<le> d" and j: "fst p < k"
  shows "xl (sw C qs r) l p = (if p \<in> set (selp qs) \<union> range wp then nv r (selp qs) l p else xl qs l p)"
  using xl_gsw[OF C l j, of qs "Df qs r" "snd p"] by (simp add: sw_def Df_def)

lemma nzp_sw:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and r: "r \<in> SB" and ok: "dok qs"
  shows "nzp (sw C qs r) = nzp qs"
  unfolding nzp_def
proof (rule filter_cong[OF refl])
  fix p assume p: "p \<in> set mp"
  have j: "fst p < k" using p by (rule mp_lt)
  have nw: "p \<notin> range wp" using p wp_mp by auto
  show "(xl (sw C qs r) 0 p \<noteq> 0) = (xl qs 0 p \<noteq> 0)"
  proof (cases "p \<in> set (selp qs)")
    case True
    have i: "pidx (selp qs) p < length (fst (fst r))"
      using pidx_mem(1)[OF selp_props(1) True] selp_props(6)[OF ok] SB_D(1)[OF r] by simp
    have "fst (fst r) ! pidx (selp qs) p \<in> set (fst (fst r))" using i by (rule nth_mem)
    then have "fst (fst r) ! pidx (selp qs) p \<in> gf_units" using SB_D(2)[OF r] by auto
    then have "nv r (selp qs) 0 p \<noteq> 0" using True by (simp add: nv_def gf_units_def)
    then show ?thesis using True selp_props(3)[OF True] by (simp add: xl_sw[OF C le0 j])
  next
    case False
    then show ?thesis using nw by (simp add: xl_sw[OF C le0 j])
  qed
qed

lemma selp_sw:
  assumes "C \<subseteq> {..<n}" "card C \<le> d" "r \<in> SB" "dok qs"
  shows "selp (sw C qs r) = selp qs" "dok (sw C qs r)"
  using assms(4) by (simp_all add: selp_def dok_def nzp_sw[OF assms])

lemma dproj_SB: "dok qs \<Longrightarrow> dproj qs \<in> SB"
  using selp_props(3)[of _ qs] selp_props(6)[of qs]
  by (auto simp add: dproj_def SB_def gf_units_def mk_def)

lemma dproj_sw:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and r: "r \<in> SB" and ok: "dok qs"
  shows "dproj (sw C qs r) = r"
proof -
  let ?sl = "selp qs"
  let ?q = "sw C qs r"
  have sl: "selp ?q = ?sl" by (rule selp_sw(1)[OF C r ok])
  have len: "length ?sl = length bl" by (rule selp_props(6)[OF ok])
  note rd = SB_D[OF r]
  have mem: "?sl ! i \<in> set ?sl" if "i < length bl" for i using that len by simp
  have px: "pidx ?sl (?sl ! i) = i" if "i < length bl" for i
    using pidx_nth[OF selp_props(1), of i qs] that len by simp
  have at: "xl ?q l (?sl ! i) = nv r ?sl l (?sl ! i)" if "l \<le> d" "i < length bl" for l i
    using mem[OF that(2)] by (simp add: xl_sw[OF C that(1) selp_props(4)[OF mem[OF that(2)]]])
  have a: "map (xl ?q 0) ?sl = fst (fst r)"
    by (rule nth_equalityI) (simp_all add: len rd at nv_def px mem)
  have b: "map (\<lambda>l. \<lambda>b. xl ?q (Suc l) (?sl ! idx b)) [0..<d] = snd (fst r)"
  proof (rule nth_equalityI)
    show "length (map (\<lambda>l. \<lambda>b. xl ?q (Suc l) (?sl ! idx b)) [0..<d]) = length (snd (fst r))" by (simp add: rd)
    fix l assume "l < length (map (\<lambda>l. \<lambda>b. xl ?q (Suc l) (?sl ! idx b)) [0..<d])"
    then have l: "l < d" by simp
    have "(\<lambda>b. xl ?q (Suc l) (?sl ! idx b)) = snd (fst r) ! l"
    proof (rule ext)
      fix b
      have "xl ?q (Suc l) (?sl ! idx b) = nv r ?sl (Suc l) (?sl ! idx b)" using l by (simp add: at idx(1))
      also have "\<dots> = (snd (fst r) ! l) (bl ! idx b)" by (simp add: nv_def mem[OF idx(1)] px[OF idx(1)])
      finally show "xl ?q (Suc l) (?sl ! idx b) = (snd (fst r) ! l) b" by (simp add: idx(2))
    qed
    then show "map (\<lambda>l. \<lambda>b. xl ?q (Suc l) (?sl ! idx b)) [0..<d] ! l = snd (fst r) ! l" using l by simp
  qed
  have c: "mk d (\<lambda>l w. xl ?q l (wp w)) = snd r"
  proof -
    have "mk d (\<lambda>l w. xl ?q l (wp w)) = mk d (lay (snd r))"
    proof (rule mk_cong)
      fix l assume l: "l \<le> d"
      show "(\<lambda>w. xl ?q l (wp w)) = lay (snd r) l"
        by (rule ext) (simp add: xl_sw[OF C l wp_lt] nv_def selp_props(5) inv_f_f[OF wp_inj])
    qed
    then show ?thesis by (simp add: mk_lay[OF rd(4)])
  qed
  show ?thesis by (simp add: dproj_def sl a b c prod_eq_iff)
qed

lemma nv_dproj:
  assumes ok: "dok qs" and l: "l \<le> d" and p: "p \<in> set (selp qs) \<union> range wp"
  shows "nv (dproj qs) (selp qs) l p = xl qs l p"
proof (cases "p \<in> set (selp qs)")
  case True
  note pm = pidx_mem[OF selp_props(1) True]
  have lt: "pidx (selp qs) p < length bl" using pm(1) selp_props(6)[OF ok] by simp
  show ?thesis
  proof (cases l)
    case 0
    then show ?thesis using True pm by (simp add: nv_def dproj_def)
  next
    case (Suc l')
    then have "l' < d" using l by simp
    then show ?thesis using True pm Suc by (simp add: nv_def dproj_def idx_nth[OF lt])
  qed
next
  case False
  then obtain w where w: "p = wp w" using p by auto
  show ?thesis using False by (simp add: nv_def dproj_def w lay_mk[OF l] inv_f_f[OF wp_inj])
qed

lemma sw_sw:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and r: "r \<in> SB" and qs: "qs \<in> SD" and ok: "dok qs"
  shows "sw C (sw C qs r) (dproj qs) = qs"
proof (rule nth_equalityI)
  let ?q = "sw C qs r"
  show "length (sw C ?q (dproj qs)) = length qs" using qs by (simp add: sw_def gsw_def SD_def)
  fix i assume "i < length (sw C ?q (dproj qs))"
  then have i: "i < n" by (simp add: sw_def gsw_def)
  have sl: "selp ?q = selp qs" by (rule selp_sw(1)[OF C r ok])
  have neg: "Df ?q (dproj qs) l (j, c) = - Df qs r l (j, c)" if l: "l \<le> d" and j: "j < k" for l j c
  proof (cases "(j, c) \<in> set (selp qs) \<union> range wp")
    case True
    have j': "fst (j, c) < k" using j by simp
    show ?thesis using True
      by (simp add: Df_def sl xl_sw[OF C l j'] nv_dproj[OF ok l True] del: Un_iff)
  next
    case False
    then show ?thesis by (simp add: Df_def sl del: Un_iff)
  qed
  have "sw C ?q (dproj qs) ! i = mk d (\<lambda>l c. lay (?q ! i) l c + (\<Sum>j<k. Mv C i j * Df ?q (dproj qs) l (j, c)))"
    using i by (simp add: sw_def[of C ?q] gsw_def)
  also have "\<dots> = mk d (lay (qs ! i))"
  proof (rule mk_cong)
    fix l assume l: "l \<le> d"
    show "(\<lambda>c. lay (?q ! i) l c + (\<Sum>j<k. Mv C i j * Df ?q (dproj qs) l (j, c))) = lay (qs ! i) l"
    proof (rule ext)
      fix c
      have a: "lay (?q ! i) l c = lay (qs ! i) l c + (\<Sum>j<k. Mv C i j * Df qs r l (j, c))"
        unfolding sw_def by (rule lay_gsw[OF i l])
      have b: "(\<Sum>j<k. Mv C i j * Df ?q (dproj qs) l (j, c)) = - (\<Sum>j<k. Mv C i j * Df qs r l (j, c))"
        unfolding sum_negf[symmetric] by (rule sum.cong[OF refl]) (simp add: neg[OF l])
      show "lay (?q ! i) l c + (\<Sum>j<k. Mv C i j * Df ?q (dproj qs) l (j, c)) = lay (qs ! i) l c"
        by (simp add: a b)
    qed
  qed
  also have "\<dots> = qs ! i" by (rule mk_lay[OF SD_nth[OF qs i]])
  finally show "sw C ?q (dproj qs) ! i = qs ! i" .
qed

lemma sg_closed:
  assumes "t \<in> SB \<times> SD"
  shows "sg C t \<in> SB \<times> SD"
  using assms by (auto simp add: sg_def dproj_SB sw_def gsw_SD)

lemma sg_sg:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and t: "t \<in> SB \<times> SD"
  shows "sg C (sg C t) = t"
proof (cases "dok (snd t)")
  case True
  obtain r qs where t': "t = (r, qs)" by (cases t)
  have r: "r \<in> SB" and qs: "qs \<in> SD" using t t' by simp_all
  have ok: "dok qs" using True t' by simp
  show ?thesis
    by (simp add: sg_def t' ok selp_sw(2)[OF C r ok] dproj_sw[OF C r ok] sw_sw[OF C r qs ok])
next
  case False
  then show ?thesis by (simp add: sg_def)
qed

text \<open>The exchange preserves the joint distribution of a base randomness and a dealing.\<close>

lemma sg_measure:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
  shows "map_spmf (sg C) (pair_spmf smuz dmu) = pair_spmf smuz dmu"
proof -
  have fin: "finite (SB \<times> SD)" by (simp add: fin_SB fin_SD)
  show ?thesis unfolding smuz_uniform dmu_uniform pair_spmf_of_set[OF fin_SB fin_SD]
    by (rule involution_uniform[OF fin]) (simp_all only: sg_closed sg_sg[OF C])
qed

subsection \<open>What C sees after the exchange depends on the base randomness through its view\<close>

lemma nv_share:
  assumes r: "r \<in> SB" and ok: "dok qs"
  shows "p \<in> set (selp qs) \<Longrightarrow> (\<Sum>l<Suc d. nv r (selp qs) l p * (pts ! m) ^ l) = xsh (fst r) m (bl ! pidx (selp qs) p)"
    and "p \<notin> set (selp qs) \<Longrightarrow> (\<Sum>l<Suc d. nv r (selp qs) l p * (pts ! m) ^ l) = ksh pts (snd r) m (Hilbert_Choice.inv wp p)"
proof -
  note rd = SB_D[OF r]
  show "(\<Sum>l<Suc d. nv r (selp qs) l p * (pts ! m) ^ l) = xsh (fst r) m (bl ! pidx (selp qs) p)"
    if p: "p \<in> set (selp qs)"
  proof -
    let ?i = "pidx (selp qs) p"
    have lt: "?i < length bl" using pidx_mem(1)[OF selp_props(1) p] selp_props(6)[OF ok] by simp
    have e: "nv r (selp qs) l p = lay (x0 (fst (fst r)), snd (fst r)) l (bl ! ?i)" for l
      using p by (cases l) (simp_all add: nv_def lay_def x0_def idx_nth[OF lt])
    have "xsh (fst r) m (bl ! ?i) = (\<Sum>l<Suc d. lay (x0 (fst (fst r)), snd (fst r)) l (bl ! ?i) * (pts ! m) ^ l)"
      using shamir_eval_lay[of "(x0 (fst (fst r)), snd (fst r))" "pts ! m" "bl ! ?i"]
      by (simp add: xsh_def rd(3) del: sum.lessThan_Suc)
    then show ?thesis by (simp only: e)
  qed
  show "(\<Sum>l<Suc d. nv r (selp qs) l p * (pts ! m) ^ l) = ksh pts (snd r) m (Hilbert_Choice.inv wp p)"
    if p: "p \<notin> set (selp qs)"
    using p by (simp add: nv_def ksh_lay[OF rd(4)] del: sum.lessThan_Suc)
qed

lemma dvw_sw_cong:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and r: "r \<in> SB" and r': "r' \<in> SB"
    and qs: "qs \<in> SD" and ok: "dok qs" and v: "cviewz C r = cviewz C r'"
  shows "dvw C (sw C qs r) = dvw C (sw C qs r')"
proof -
  let ?sl = "selp qs"
  have vs: "sqs (fst (fst r)) = sqs (fst (fst r'))" using v by (simp add: cviewz_def cview_def)
  have vx: "xsh (fst r) m = xsh (fst r') m" if "m \<in> C" for m
  proof -
    have "(\<lambda>j. if j \<in> C then Some (xsh (fst r) j) else None) = (\<lambda>j. if j \<in> C then Some (xsh (fst r') j) else None)"
      using v by (simp add: cviewz_def cview_def)
    then have "(if m \<in> C then Some (xsh (fst r) m) else None) = (if m \<in> C then Some (xsh (fst r') m) else None)"
      by (rule fun_cong)
    then show ?thesis using that by simp
  qed
  have vk: "ksh pts (snd r) m = ksh pts (snd r') m" if "m \<in> C" for m
  proof -
    have "kview pts C (snd r) = kview pts C (snd r')" using v by (simp add: cviewz_def)
    then have "kview pts C (snd r) m = kview pts C (snd r') m" by simp
    then show ?thesis using that by (simp add: kview_def)
  qed
  text \<open>The dealers in C.\<close>
  have c1: "map (\<lambda>i. if i \<in> C then Some (sw C qs r ! i) else None) [0..<n]
          = map (\<lambda>i. if i \<in> C then Some (sw C qs r' ! i) else None) [0..<n]"
    by (rule map_cong[OF refl]) (simp add: sw_def gsw_C[OF C qs])
  text \<open>The squares.\<close>
  have c3: "map (\<lambda>p. xl (sw C qs r) 0 p * xl (sw C qs r) 0 p) mp = map (\<lambda>p. xl (sw C qs r') 0 p * xl (sw C qs r') 0 p) mp"
  proof (rule map_cong[OF refl])
    fix p assume p: "p \<in> set mp"
    have nw: "p \<notin> range wp" using p wp_mp by auto
    show "xl (sw C qs r) 0 p * xl (sw C qs r) 0 p = xl (sw C qs r') 0 p * xl (sw C qs r') 0 p"
    proof (cases "p \<in> set ?sl")
      case True
      let ?i = "pidx ?sl p"
      have lt: "?i < length bl" using pidx_mem(1)[OF selp_props(1) True] selp_props(6)[OF ok] by simp
      have "sqs (fst (fst r)) ! ?i = sqs (fst (fst r')) ! ?i" by (simp only: vs)
      then have "fst (fst r) ! ?i * fst (fst r) ! ?i = fst (fst r') ! ?i * fst (fst r') ! ?i"
        using lt SB_D(1)[OF r] SB_D(1)[OF r'] by (simp add: sqs_def)
      then show ?thesis using True by (simp add: xl_sw[OF C le0 mp_lt[OF p]] nv_def)
    next
      case False
      then show ?thesis using nw by (simp add: xl_sw[OF C le0 mp_lt[OF p]])
    qed
  qed
  text \<open>The shares C received.\<close>
  have pd: "(\<Sum>l<Suc d. Df qs r l p * (pts ! m) ^ l) = (\<Sum>l<Suc d. Df qs r' l p * (pts ! m) ^ l)"
    if m: "m \<in> C" for m p
  proof (cases "p \<in> set ?sl \<union> range wp")
    case True
    have "(\<Sum>l<Suc d. nv r ?sl l p * (pts ! m) ^ l) = (\<Sum>l<Suc d. nv r' ?sl l p * (pts ! m) ^ l)"
    proof (cases "p \<in> set ?sl")
      case T: True
      show ?thesis by (simp only: nv_share(1)[OF r ok T] nv_share(1)[OF r' ok T] vx[OF m])
    next
      case F: False
      show ?thesis by (simp only: nv_share(2)[OF r ok F] nv_share(2)[OF r' ok F] vk[OF m])
    qed
    then show ?thesis using True
      by (simp add: Df_def left_diff_distrib sum_subtractf del: sum.lessThan_Suc Un_iff)
  next
    case False
    then show ?thesis by (simp add: Df_def del: sum.lessThan_Suc Un_iff)
  qed
  have sh: "ksh pts (sw C qs r ! i) m = ksh pts (sw C qs r' ! i) m" if i: "i < n" and m: "m \<in> C" for i m
  proof (rule ext)
    fix c
    have e: "ksh pts (sw C qs s ! i) m c
        = (\<Sum>l<Suc d. lay (qs ! i) l c * (pts ! m) ^ l) + (\<Sum>j<k. Mv C i j * (\<Sum>l<Suc d. Df qs s l (j, c) * (pts ! m) ^ l))"
      for s
    proof -
      have ld: "length (snd (sw C qs s ! i)) = d" using i by (simp add: sw_def gsw_def)
      have "ksh pts (sw C qs s ! i) m c = (\<Sum>l<Suc d. lay (sw C qs s ! i) l c * (pts ! m) ^ l)"
        by (rule ksh_lay[OF ld])
      also have "\<dots> = (\<Sum>l<Suc d. (lay (qs ! i) l c + (\<Sum>j<k. Mv C i j * Df qs s l (j, c))) * (pts ! m) ^ l)"
        unfolding sw_def by (rule sum.cong[OF refl]) (simp add: lay_gsw[OF i])
      also have "\<dots> = (\<Sum>l<Suc d. lay (qs ! i) l c * (pts ! m) ^ l)
          + (\<Sum>l<Suc d. \<Sum>j<k. Mv C i j * (Df qs s l (j, c) * (pts ! m) ^ l))"
        by (simp add: distrib_right sum.distrib sum_distrib_right mult.assoc del: sum.lessThan_Suc)
      also have "(\<Sum>l<Suc d. \<Sum>j<k. Mv C i j * (Df qs s l (j, c) * (pts ! m) ^ l))
          = (\<Sum>j<k. \<Sum>l<Suc d. Mv C i j * (Df qs s l (j, c) * (pts ! m) ^ l))" by (rule sum.swap)
      finally show ?thesis by (simp add: sum_distrib_left del: sum.lessThan_Suc)
    qed
    show "ksh pts (sw C qs r ! i) m c = ksh pts (sw C qs r' ! i) m c"
      unfolding e by (simp only: pd[OF m])
  qed
  have c2: "map (\<lambda>i. kview pts C (sw C qs r ! i)) [0..<n] = map (\<lambda>i. kview pts C (sw C qs r' ! i)) [0..<n]"
    by (rule map_cong[OF refl]) (auto simp add: kview_def fun_eq_iff sh)
  show ?thesis by (simp add: dvw_def c1 c2 c3)
qed

text \<open>The dealers' view from the view of the base session and an independent dealing: any
  base randomness with that view is put into the dealing. By \<open>dvw_sw_cong\<close> the choice does
  not matter.\<close>

definition dG0 :: "nat set \<Rightarrow> (gf3329 list \<times> (nat \<Rightarrow> ('b \<Rightarrow> gf3329) option)) \<times> (nat \<Rightarrow> ('w \<Rightarrow> gf3329) option)
    \<Rightarrow> 'ch dshr list \<Rightarrow> 'ch dshr option list \<times> (nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) list \<times> gf3329 list" where
  "dG0 C v qs = dvw C (sw C qs (SOME r. r \<in> SB \<and> cviewz C r = v))"

lemma dG0:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d" and r: "r \<in> SB" and qs: "qs \<in> SD" and ok: "dok qs"
  shows "dG0 C (cviewz C r) qs = dvw C (sw C qs r)"
proof -
  let ?r = "SOME r'. r' \<in> SB \<and> cviewz C r' = cviewz C r"
  have "?r \<in> SB \<and> cviewz C ?r = cviewz C r" by (rule someI[where x=r]) (simp add: r)
  then show ?thesis unfolding dG0_def by (intro dvw_sw_cong[OF C _ r qs ok]) simp_all
qed

subsection \<open>The session with dealers and its full state\<close>

definition dfview :: "nat set \<Rightarrow> 'ch dshr list \<times> ('b, 'w, 'kk) zext
    \<Rightarrow> ('ch dshr option list \<times> (nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) list \<times> gf3329 list) \<times> ('b, 'w, 'kk) fvwz option" where
  "dfview C t = (dvw C (fst t), if dok (fst t) then Some (fviewz C (dproj (fst t), snd t)) else None)"

definition dfres :: "nat set
    \<Rightarrow> ('ch dshr option list \<times> (nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) list \<times> gf3329 list) \<times> ('b, 'w, 'kk) fvwz option
    \<Rightarrow> ('ch dshr option list \<times> (nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) list \<times> gf3329 list) \<times> ('b, 'w, 'kk) fvwz option" where
  "dfres C v = (dres C (fst v), map_option (fresz C) (snd v))"

definition dfproj :: "'ch dshr list \<times> ('b, 'w, 'kk) zext \<Rightarrow> ('b, 'w) zrand \<times> ('b, 'w, 'kk) zext" where
  "dfproj t = (dproj (fst t), snd t)"

definition dfG :: "nat set \<Rightarrow> ('b, 'w, 'kk) fvwz \<Rightarrow> 'ch dshr list
    \<Rightarrow> ('ch dshr option list \<times> (nat \<Rightarrow> ('ch \<Rightarrow> gf3329) option) list \<times> gf3329 list) \<times> ('b, 'w, 'kk) fvwz option" where
  "dfG C fv qs = (if dok qs then (dG0 C (fst fv) qs, Some fv) else (dvw C qs, None))"

lemma fst_fviewz: "fst (fviewz C t) = cviewz C (fst t)"
  by (simp add: fviewz_def fview_def cviewz_def split_def)

lemma lossless_dmu: "lossless_spmf dmu"
  by (simp add: dmu_def dsh_def lossless_iid pair_spmf_alt_def)

text \<open>The obligation of \<open>leak_ext\<close>.\<close>

theorem dealt_ext:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
  shows "map_spmf (\<lambda>t. (dfview C t, if dok (fst t) then Some (dfproj t) else None))
           (pair_spmf dmu (flkz :: ('b, 'w, 'kk) zext spmf))
       = map_spmf (\<lambda>t. (dfG C (fviewz C (fst t)) (snd t), if dok (snd t) then Some (fst t) else None))
           (pair_spmf (fmuz :: (('b, 'w) zrand \<times> ('b, 'w, 'kk) zext) spmf) dmu)"
proof -
  let ?E = "flkz :: ('b, 'w, 'kk) zext spmf"
  define F1 where "F1 qs e = ((dvw C qs, if dok qs then Some (fviewz C (dproj qs, e)) else None),
      if dok qs then Some (dproj qs, e) else None)" for qs and e :: "('b, 'w, 'kk) zext"
  define F2 where "F2 r e qs = (dfG C (fviewz C (r, e)) qs, if dok qs then Some (r, e) else None)"
    for r qs and e :: "('b, 'w, 'kk) zext"
  have sup: "set_spmf (pair_spmf smuz dmu) = SB \<times> SD"
    unfolding smuz_uniform dmu_uniform by (simp add: fin_SB fin_SD)
  have pw: "F1 (snd (sg C t)) e = F2 (fst t) e (snd t)" if t: "t \<in> SB \<times> SD" for t e
  proof (cases "dok (snd t)")
    case True
    obtain r qs where t': "t = (r, qs)" by (cases t)
    have r: "r \<in> SB" and qs: "qs \<in> SD" using t t' by simp_all
    have ok: "dok qs" using True t' by simp
    show ?thesis
      by (simp add: F1_def F2_def sg_def t' ok selp_sw(2)[OF C r ok] dproj_sw[OF C r ok] dfG_def
          fst_fviewz dG0[OF C r qs ok])
  next
    case False
    then show ?thesis by (simp add: F1_def F2_def sg_def dfG_def)
  qed
  have f1: "(\<lambda>t. (dfview C t, if dok (fst t) then Some (dfproj t) else None)) = (\<lambda>t. F1 (fst t) (snd t))"
    by (simp add: fun_eq_iff F1_def dfview_def dfproj_def cong: if_cong)
  have f2: "(\<lambda>t :: (('b, 'w) zrand \<times> ('b, 'w, 'kk) zext) \<times> 'ch dshr list.
        (dfG C (fviewz C (fst t)) (snd t), if dok (snd t) then Some (fst t) else None))
      = (\<lambda>t. F2 (fst (fst t)) (snd (fst t)) (snd t))"
    by (simp add: fun_eq_iff F2_def cong: if_cong)
  have "map_spmf (\<lambda>t. (dfview C t, if dok (fst t) then Some (dfproj t) else None)) (pair_spmf dmu ?E)
      = map_spmf (\<lambda>t. F1 (snd (fst t)) (snd t)) (pair_spmf (pair_spmf smuz dmu) ?E)"
    unfolding f1
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc
        bind_spmf_const smuz_lossless lossless_weight_spmfD)
  also have "\<dots> = map_spmf (\<lambda>t. F1 (snd (fst t)) (snd t)) (pair_spmf (map_spmf (sg C) (pair_spmf smuz dmu)) ?E)"
    by (simp only: sg_measure[OF C])
  also have "\<dots> = map_spmf (\<lambda>t. F1 (snd (sg C (fst t))) (snd t)) (pair_spmf (pair_spmf smuz dmu) ?E)"
    by (simp add: pair_map_spmf1 spmf.map_comp o_def)
  also have "\<dots> = map_spmf (\<lambda>t. F2 (fst (fst t)) (snd t) (snd (fst t))) (pair_spmf (pair_spmf smuz dmu) ?E)"
  proof (rule map_spmf_cong[OF refl])
    fix t assume "t \<in> set_spmf (pair_spmf (pair_spmf smuz dmu) ?E)"
    then have "fst t \<in> set_spmf (pair_spmf smuz dmu)" by auto
    then have "fst t \<in> SB \<times> SD" by (simp only: sup)
    then show "F1 (snd (sg C (fst t))) (snd t) = F2 (fst (fst t)) (snd t) (snd (fst t))" by (rule pw)
  qed
  also have "\<dots> = smuz \<bind> (\<lambda>r. dmu \<bind> (\<lambda>qs. ?E \<bind> (\<lambda>e. return_spmf (F2 r e qs))))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = smuz \<bind> (\<lambda>r. ?E \<bind> (\<lambda>e. dmu \<bind> (\<lambda>qs. return_spmf (F2 r e qs))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = map_spmf (\<lambda>t. (dfG C (fviewz C (fst t)) (snd t), if dok (snd t) then Some (fst t) else None))
           (pair_spmf fmuz dmu)"
    unfolding f2 by (simp add: fmuz_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  finally show ?thesis .
qed

end

sublocale core_dealt \<subseteq> dl: leak_ext bits_keygen encaps decaps kem_key_gen n d "shamir_share (gf_points n) d" slot_list
    rho_gen rho_of "fmuz :: (('b, 'w) zrand \<times> ('b, 'w, 'kk) zext) spmf" fviewz fresz "\<lambda>_. True"
    "\<lambda>\<pi> r'. ckpz \<pi> (fst r')" "\<lambda>\<pi> r'. csshz \<pi> (fst r')" "\<lambda>\<pi> r'. copnz \<pi> (fst r')" caux
    "\<lambda>C r'. csopnz C (fst r')" ctrz "{}" \<kappa>
    "pair_spmf dmu (flkz :: ('b, 'w, 'kk) zext spmf)" dfview dfres dfproj "\<lambda>t. dok (fst t)" dmu dfG dok
proof (intro leak_ext.intro leak_ext_axioms.intro fs.ext.attempt_keygen_axioms)
  show "dfview C t = dfres C (dfview C' t)" if "C \<subseteq> C'" for C C' and t :: "'ch dshr list \<times> ('b, 'w, 'kk) zext"
    using that by (simp add: dfview_def dfres_def dvw_res[OF that] fviewz_res[OF that])
  have "lossless_spmf (flkz :: ('b, 'w, 'kk) zext spmf)"
    by (simp add: flkz_def flk_def pair_spmf_alt_def lossless_iid)
  then show "lossless_spmf (pair_spmf dmu (flkz :: ('b, 'w, 'kk) zext spmf))"
    by (simp add: pair_spmf_alt_def lossless_dmu)
  show "map_spmf (\<lambda>r'. (dfview C r', if dok (fst r') then Some (dfproj r') else None))
          (pair_spmf dmu (flkz :: ('b, 'w, 'kk) zext spmf))
      = map_spmf (\<lambda>t. (dfG C (fviewz C (fst t)) (snd t), if dok (snd t) \<and> True then Some (fst t) else None))
          (pair_spmf (fmuz :: (('b, 'w) zrand \<times> ('b, 'w, 'kk) zext) spmf) dmu)"
    if "C \<subseteq> {..<n}" "card C \<le> d" for C
    using dealt_ext[OF that] by simp
qed

context core_dealt
begin

text \<open>
  The session in which the members deal, extract, publish the squares of all main rows and
  select, with adaptive corruptions, aborted attempts, and the whole pre-opening state of
  \<open>Full_State\<close> on the selected rows, is the release game run by a simulator.
\<close>

theorem dealt_real_is_ideal: "dl.ext.real_game b \<sigma> \<A> = release_game b (dl.ext.sim \<sigma> \<A>)"
  by (rule dl.ext_real_is_ideal)

theorem dealt_secure:
  "dl.ext.real_adv \<sigma> \<A> \<le> length slot_list * cca_adv (release_reduction (dl.ext.sim \<sigma> \<A>))"
  by (rule dl.ext_secure)

text \<open>What the base session is, read off a dealing with enough rows: the bit candidates are
  the selected rows, their secrets are nonzero, and the randomness r is extracted.\<close>

theorem dealt_base_shape:
  assumes "dok qs"
  shows "dproj qs \<in> set_spmf smuz"
  using dproj_SB[OF assms] unfolding smuz_uniform by (simp add: fin_SB)

end

section \<open>An instance\<close>

text \<open>The toy core: four members, degree 1, three rows per chunk, two chunks. Four main rows
  for the two bit candidates, one row of r.\<close>

global_interpretation toy_dealt: core_dealt "return_spmf ()" "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek (v :: unit + unit \<Rightarrow> gf3329). toy_decaps (ek ()) (fst (vsplit v))" "spmf_of_set UNIV" 4 1 "[0, 1, 2 :: nat]" 2 "TYPE(bool)"
  3 "[(0, False), (1, False), (2, False), (0, True)]" "\<lambda>_ :: unit. (1 :: nat, True)"
  by (rule core_dealt.intro[OF toy_full.core_full_axioms]) (unfold_locales, auto simp add: inj_def)

end
