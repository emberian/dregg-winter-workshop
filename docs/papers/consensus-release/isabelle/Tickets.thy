theory Tickets
  imports Secrecy_GGM Modes "Threshold_MLKEM_Release.GF3329"
begin

text \<open>
  Branches and ticketed lanes of pqtr-sched (src/envelope.rs \<open>seal_branches\<close>,
  src/tickets.rs, src/master.rs), on the GGM tree of theory GGM.

  A member's tree has the lane's path, then the outcome bits, then (for a ticketed tag) the
  ticket bits, most significant first. Two facts about paths carry everything:
  \<^item> a node off a path is a node below one of the cuts beside that path (\<open>off_path\<close>);
  \<^item> the cover of an included set (the subtrees whose leaves are exactly the included tickets)
    contains no node above an excluded ticket (\<open>cover_exact\<close>).

  The secrecy theorems are instances of \<open>ggm_secrecy\<close> for one leaf per honest member: the
  shape of member i is the spine to that leaf. The stage-1 adversary is given, besides what
  \<open>ggm_secrecy\<close> gives, any function of each honest master that can be computed from the cuts
  of that spine (theorem \<open>leak_secrecy\<close>). For a branch that lost, that is the node of the
  realized outcome and the member's state after puncturing the lane. For a ticket j that is not
  in the included set, it is every other ticket's leaf node, the release for every included
  set that omits j, the state the member keeps after resolution, and the nodes of the lane's
  other outcomes. In both theorems the challenge position (the losing branch, the ticket) is
  fixed before the keys exist; theory Tickets_Adaptive lets the adversary choose the ticket
  after it has seen every table, at the cost of a sum over the ticket space.
\<close>

section \<open>Bit paths\<close>

fun diverge :: "bool list \<Rightarrow> bool list \<Rightarrow> bool" where
  "diverge (b # bs) (c # cs) = (c \<noteq> b \<or> diverge bs cs)"
| "diverge _ _ = False"

lemma diverge_append [simp]: "diverge (p @ q) (p @ r) = diverge q r"
  by (induction p) simp_all

lemma diverge_or_prefix: "length c \<le> length q \<Longrightarrow> (\<exists>r. q = c @ r) \<or> diverge q c"
proof (induction c arbitrary: q)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then obtain y ys where q: "q = y # ys" by (cases q) auto
  show ?case
  proof (cases "x = y")
    case True
    have "(\<exists>r. ys = xs @ r) \<or> diverge ys xs" using Cons.IH[of ys] Cons.prems q by simp
    then show ?thesis using q True by auto
  next
    case False
    then show ?thesis using q by auto
  qed
qed

lemma diverge_neq: "length p = length q \<Longrightarrow> p \<noteq> q \<Longrightarrow> diverge q p"
proof (induction p arbitrary: q)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then obtain y ys where q: "q = y # ys" by (cases q) auto
  then show ?case using Cons by auto
qed

lemma diverge_appI: "diverge q p \<Longrightarrow> diverge (q @ r) (p @ r')"
  by (induction q p rule: diverge.induct) auto

text \<open>The d bits of j, most significant first (\<open>tickets::position\<close>).\<close>

fun bitsof :: "nat \<Rightarrow> nat \<Rightarrow> bool list" where
  "bitsof 0 j = []"
| "bitsof (Suc d) j = (2 ^ d \<le> j) # bitsof d (if 2 ^ d \<le> j then j - 2 ^ d else j)"

lemma length_bitsof [simp]: "length (bitsof d j) = d"
  by (induction d arbitrary: j) simp_all

lemma bitsof_low: "j < 2 ^ d \<Longrightarrow> bitsof (Suc d) j = False # bitsof d j"
  by simp

lemma bitsof_high: "bitsof (Suc d) (j + 2 ^ d) = True # bitsof d j"
  by simp

lemma bitsof_inj: "j < 2 ^ d \<Longrightarrow> j' < 2 ^ d \<Longrightarrow> bitsof d j = bitsof d j' \<Longrightarrow> j = j'"
proof (induction d arbitrary: j j')
  case 0
  then show ?case by simp
next
  case (Suc d)
  have two: "(2::nat) ^ Suc d = 2 ^ d + 2 ^ d" by simp
  show ?case
  proof (cases "2 ^ d \<le> j")
    case True
    then have j': "2 ^ d \<le> j'" using Suc.prems(3) by (auto split: if_split_asm)
    have "j - 2 ^ d = j' - 2 ^ d"
      by (rule Suc.IH) (use Suc.prems True j' two in auto)
    then show ?thesis using True j' by simp
  next
    case False
    then have j': "\<not> 2 ^ d \<le> j'" using Suc.prems(3) by (auto split: if_split_asm)
    show ?thesis
      by (rule Suc.IH) (use Suc.prems False j' in auto)
  qed
qed

section \<open>Where the outputs of a shape sit\<close>

primrec outs :: "'a shape \<Rightarrow> (bool list \<times> 'a option) list" where
  "outs Cut = [([], None)]"
| "outs (Tip a) = [([], Some a)]"
| "outs (Bin l r) = map (\<lambda>(p, x). (False # p, x)) (outs l) @ map (\<lambda>(p, x). (True # p, x)) (outs r)"

definition cuts :: "'a shape \<Rightarrow> bool list list" where
  "cuts t = map fst (filter (\<lambda>px. snd px = None) (outs t))"

definition tipo :: "'a shape \<Rightarrow> (bool list \<times> 'a) list" where
  "tipo t = map (\<lambda>px. (fst px, the (snd px))) (filter (\<lambda>px. snd px \<noteq> None) (outs t))"

lemma cuts_simps [simp]:
  "cuts Cut = [[]]" "cuts (Tip a) = []"
  "cuts (Bin l r) = map (Cons False) (cuts l) @ map (Cons True) (cuts r)"
  by (simp_all add: cuts_def filter_map o_def split_def)

lemma tipo_simps [simp]:
  "tipo Cut = []" "tipo (Tip a) = [([], a)]"
  "tipo (Bin l r) = map (\<lambda>(p, a). (False # p, a)) (tipo l) @ map (\<lambda>(p, a). (True # p, a)) (tipo r)"
  by (simp_all add: tipo_def filter_map o_def split_def)

lemma tips_tipo: "tips t = map snd (tipo t)"
  by (induction t) (simp_all add: o_def split_def)

text \<open>The spine's cuts, read back in path order from the left-to-right list of outputs.\<close>

fun unspine :: "bool list \<Rightarrow> 'x list \<Rightarrow> 'x list" where
  "unspine [] zs = []"
| "unspine (b # bs) zs = (if b then hd zs # unspine bs (tl zs) else last zs # unspine bs (butlast zs))"

primrec chunks :: "nat \<Rightarrow> nat \<Rightarrow> 'x list \<Rightarrow> 'x list list" where
  "chunks 0 L xs = []"
| "chunks (Suc k) L xs = take L xs # chunks k L (drop L xs)"

lemma lefts_concat: "lefts (concat xss) = concat (map lefts xss)"
  by (induction xss) simp_all

lemma sdu_Inr_at:
  assumes "distinct (map fst ys)" "(a, v) \<in> set ys"
  shows "sdu (map Inr ys) g a = v"
  using assms
proof (induction ys)
  case Nil
  then show ?case by simp
next
  case (Cons y ys)
  show ?case
  proof (cases "y = (a, v)")
    case True
    then show ?thesis by simp
  next
    case False
    then have m: "(a, v) \<in> set ys" using Cons.prems(2) by simp
    then have "fst y \<noteq> a" using Cons.prems(1) by (auto simp add: image_iff)
    then show ?thesis using Cons.IH[OF _ m] Cons.prems(1) by simp
  qed
qed

section \<open>Ticket spaces: the shape of a resolution and the cover\<close>

text \<open>
  A ticket space of depth d. \<open>S\<close> is the included set, \<open>nm j\<close> the atom of ticket j. A block
  whose tickets are all included is a cut (its node is released); an excluded ticket is a tip
  (its seed stays in the member's tree); any other block is split.
\<close>

fun tshape :: "nat \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> 'a shape" where
  "tshape 0 nm S = (if S 0 then Cut else Tip (nm 0))"
| "tshape (Suc d) nm S = (if (\<forall>j<2 ^ Suc d. S j) then Cut
     else Bin (tshape d nm S) (tshape d (\<lambda>j. nm (j + 2 ^ d)) (\<lambda>j. S (j + 2 ^ d))))"

text \<open>\<open>tickets::cover\<close> as a recursion: the paths below the tag of the maximal blocks inside the
  included set, left to right. (The code skips a block with no included ticket at once; the
  recursion reaches the same empty list through its halves.)\<close>

fun cover :: "nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool list list" where
  "cover 0 S = (if S 0 then [[]] else [])"
| "cover (Suc d) S = (if (\<forall>j<2 ^ Suc d. S j) then [[]]
     else map (Cons False) (cover d S) @ map (Cons True) (cover d (\<lambda>j. S (j + 2 ^ d))))"

lemma cuts_tshape: "cuts (tshape d nm S) = cover d S"
proof (induction d arbitrary: nm S)
  case 0
  then show ?case by simp
next
  case (Suc d)
  show ?case
  proof (cases "\<forall>j<2 ^ Suc d. S j")
    case True
    then show ?thesis by (simp only: tshape.simps cover.simps if_P[OF True] if_True cuts_simps)
  next
    case False
    then show ?thesis by (simp only: tshape.simps cover.simps if_not_P[OF False] if_False cuts_simps Suc.IH)
  qed
qed

lemma upt_double: "[0..<2 ^ Suc d] = [0..<2 ^ d] @ map (\<lambda>j. j + 2 ^ d) [0..<2 ^ d]"
proof -
  have e: "(2::nat) ^ Suc d = 2 ^ d + 2 ^ d" by simp
  have a: "[0..<2 ^ d + 2 ^ d] = [0..<2 ^ d] @ [2 ^ d..<2 ^ d + 2 ^ d]" by (rule upt_add_eq_append) simp
  have b: "map (\<lambda>j. j + 2 ^ d) [0..<2 ^ d] = [2 ^ d..<2 ^ d + 2 ^ d]" by (simp add: map_add_upt)
  show ?thesis by (simp only: e a b)
qed

lemma tipo_tshape:
  "tipo (tshape d nm S) = map (\<lambda>j. (bitsof d j, nm j)) (filter (\<lambda>j. \<not> S j) [0..<2 ^ d])"
proof (induction d arbitrary: nm S)
  case 0
  then show ?case by simp
next
  case (Suc d)
  show ?case
  proof (cases "\<forall>j<2 ^ Suc d. S j")
    case True
    then have "filter (\<lambda>j. \<not> S j) [0..<2 ^ Suc d] = []" by (auto simp add: filter_empty_conv)
    then show ?thesis using True by simp
  next
    case False
    have lo: "map (\<lambda>j. (bitsof (Suc d) j, nm j)) (filter (\<lambda>j. \<not> S j) [0..<2 ^ d])
        = map (\<lambda>(p, a). (False # p, a)) (map (\<lambda>j. (bitsof d j, nm j)) (filter (\<lambda>j. \<not> S j) [0..<2 ^ d]))"
      by (simp only: map_map o_def split_conv) (rule map_cong[OF refl], simp)
    have hi: "map (\<lambda>j. (bitsof (Suc d) j, nm j)) (filter (\<lambda>j. \<not> S j) (map (\<lambda>j. j + 2 ^ d) [0..<2 ^ d]))
        = map (\<lambda>(p, a). (True # p, a)) (map (\<lambda>j. (bitsof d j, nm (j + 2 ^ d))) (filter (\<lambda>j. \<not> S (j + 2 ^ d)) [0..<2 ^ d]))"
      by (simp add: filter_map o_def bitsof_high del: bitsof.simps)
    show ?thesis using False
      by (simp only: tshape.simps if_False tipo_simps Suc.IH upt_double filter_append map_append lo hi)
  qed
qed

lemma tips_tshape: "tips (tshape d nm S) = map nm (filter (\<lambda>j. \<not> S j) [0..<2 ^ d])"
  by (simp add: tips_tipo tipo_tshape o_def)

lemma cover_length: "c \<in> set (cover d S) \<Longrightarrow> length c \<le> d"
  by (induction d arbitrary: S c) (auto split: if_split_asm)

text \<open>Fact 1 (\<open>cover_is_exact_minimal_and_canonical\<close> checks it for 16 tickets by enumeration):
  a ticket lies below a node of the cover if and only if it is included.\<close>

theorem cover_exact:
  "j < 2 ^ d \<Longrightarrow> (\<exists>c\<in>set (cover d S). \<exists>r. bitsof d j = c @ r) \<longleftrightarrow> S j"
proof (induction d arbitrary: S j)
  case 0
  then show ?case by simp
next
  case (Suc d)
  show ?case
  proof (cases "\<forall>j<2 ^ Suc d. S j")
    case True
    then show ?thesis using Suc.prems by simp
  next
    case False
    have cv: "cover (Suc d) S = map (Cons False) (cover d S) @ map (Cons True) (cover d (\<lambda>j. S (j + 2 ^ d)))"
      using False by (simp only: cover.simps if_False)
    show ?thesis
    proof (cases "2 ^ d \<le> j")
      case True
      have lt: "j - 2 ^ d < 2 ^ d" using Suc.prems True by simp
      have bj: "bitsof (Suc d) j = True # bitsof d (j - 2 ^ d)" using True by simp
      have "(\<exists>c\<in>set (cover (Suc d) S). \<exists>r. bitsof (Suc d) j = c @ r)
          \<longleftrightarrow> (\<exists>c\<in>set (cover d (\<lambda>j. S (j + 2 ^ d))). \<exists>r. bitsof d (j - 2 ^ d) = c @ r)"
      proof
        assume "\<exists>c\<in>set (cover (Suc d) S). \<exists>r. bitsof (Suc d) j = c @ r"
        then obtain c r where c: "c \<in> set (cover (Suc d) S)" "bitsof (Suc d) j = c @ r" by blast
        from c(1) obtain c' where c': "c = True # c' \<and> c' \<in> set (cover d (\<lambda>j. S (j + 2 ^ d)))
            \<or> c = False # c' \<and> c' \<in> set (cover d S)"
          unfolding cv by auto
        then show "\<exists>c\<in>set (cover d (\<lambda>j. S (j + 2 ^ d))). \<exists>r. bitsof d (j - 2 ^ d) = c @ r"
          using c(2) unfolding bj by (elim disjE conjE) (auto intro!: bexI[of _ c'])
      next
        assume "\<exists>c\<in>set (cover d (\<lambda>j. S (j + 2 ^ d))). \<exists>r. bitsof d (j - 2 ^ d) = c @ r"
        then obtain c r where c: "c \<in> set (cover d (\<lambda>j. S (j + 2 ^ d)))" "bitsof d (j - 2 ^ d) = c @ r" by blast
        have "True # c \<in> set (cover (Suc d) S)" using c(1) unfolding cv by simp
        moreover have "bitsof (Suc d) j = (True # c) @ r" using c(2) bj by simp
        ultimately show "\<exists>c\<in>set (cover (Suc d) S). \<exists>r. bitsof (Suc d) j = c @ r" by blast
      qed
      also have "\<dots> \<longleftrightarrow> S (j - 2 ^ d + 2 ^ d)" by (rule Suc.IH[OF lt])
      finally show ?thesis using True by simp
    next
      case False
      have lt: "j < 2 ^ d" using False by simp
      have bj: "bitsof (Suc d) j = False # bitsof d j" using lt by simp
      have "(\<exists>c\<in>set (cover (Suc d) S). \<exists>r. bitsof (Suc d) j = c @ r)
          \<longleftrightarrow> (\<exists>c\<in>set (cover d S). \<exists>r. bitsof d j = c @ r)"
      proof
        assume "\<exists>c\<in>set (cover (Suc d) S). \<exists>r. bitsof (Suc d) j = c @ r"
        then obtain c r where c: "c \<in> set (cover (Suc d) S)" "bitsof (Suc d) j = c @ r" by blast
        from c(1) obtain c' where c': "c = False # c' \<and> c' \<in> set (cover d S)
            \<or> c = True # c' \<and> c' \<in> set (cover d (\<lambda>j. S (j + 2 ^ d)))"
          unfolding cv by auto
        then show "\<exists>c\<in>set (cover d S). \<exists>r. bitsof d j = c @ r"
          using c(2) unfolding bj by (elim disjE conjE) (auto intro!: bexI[of _ c'])
      next
        assume "\<exists>c\<in>set (cover d S). \<exists>r. bitsof d j = c @ r"
        then obtain c r where c: "c \<in> set (cover d S)" "bitsof d j = c @ r" by blast
        have "False # c \<in> set (cover (Suc d) S)" using c(1) unfolding cv by simp
        moreover have "bitsof (Suc d) j = (False # c) @ r" using c(2) bj by simp
        ultimately show "\<exists>c\<in>set (cover (Suc d) S). \<exists>r. bitsof (Suc d) j = c @ r" by blast
      qed
      also have "\<dots> \<longleftrightarrow> S j" by (rule Suc.IH[OF lt])
      finally show ?thesis .
    qed
  qed
qed

corollary cover_diverge:
  assumes "j < 2 ^ d" "\<not> S j" "c \<in> set (cover d S)"
  shows "diverge (bitsof d j) c"
proof -
  have "length c \<le> length (bitsof d j)" using cover_length[OF assms(3)] by simp
  then have "(\<exists>r. bitsof d j = c @ r) \<or> diverge (bitsof d j) c" by (rule diverge_or_prefix)
  then show ?thesis using cover_exact[OF assms(1), of S] assms(2,3) by blast
qed

section \<open>Facts about the tree\<close>

context ggm
begin

definition out1 :: "'s \<Rightarrow> bool list \<times> 'a option \<Rightarrow> 's + 'a \<times> 'seed" where
  "out1 s px = (case snd px of None \<Rightarrow> Inl (node s (fst px)) | Some a \<Rightarrow> Inr (a, E a (node s (fst px))))"

lemma ev_outs: "ev t s = map (out1 s) (outs t)"
  by (induction t arbitrary: s) (simp_all add: out1_def child_def o_def split_def split: option.split)

lemma lefts_out1: "lefts (map (out1 s) xs) = map (node s \<circ> fst) (filter (\<lambda>px. snd px = None) xs)"
  by (induction xs) (auto simp add: out1_def split: option.split)

lemma lefts_ev: "lefts (ev t s) = map (node s) (cuts t)"
  by (simp add: ev_outs lefts_out1 cuts_def)

lemma sdu_out1:
  "sdu (map (out1 s) xs) g
   = sdu (map Inr (map (\<lambda>px. (the (snd px), E (the (snd px)) (node s (fst px)))) (filter (\<lambda>px. snd px \<noteq> None) xs))) g"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then show ?case by (cases "snd x") (simp_all add: out1_def)
qed

lemma sdu_ev: "sdu (ev t s) g = sdu (map Inr (map (\<lambda>(p, a). (a, E a (node s p))) (tipo t))) g"
  by (induction t arbitrary: s g) (simp_all add: child_def o_def split_def)

lemma node_append: "node s (p @ q) = node (node s p) q"
  by (induction p arbitrary: s) simp_all

lemma length_punct [simp]: "length (punct s p) = length p"
  by (induction p arbitrary: s) simp_all

lemma punct_append: "punct s (p @ q) = punct s p @ punct (node s p) q"
  by (induction p arbitrary: s) simp_all

text \<open>Fact 2. A node whose path leaves p at some depth is below the cut beside p at that
  depth, and \<open>descend_off\<close> computes it from the punctured state alone.\<close>

fun descend_off :: "bool list \<Rightarrow> 's list \<Rightarrow> bool list \<Rightarrow> 's" where
  "descend_off (b # bs) (c # cs) (x # xs) = (if x = b then descend_off bs cs xs else node c xs)"
| "descend_off _ _ _ = undefined"

theorem off_path: "diverge q p \<Longrightarrow> descend_off q (punct s q) p = node s p"
proof (induction q arbitrary: s p)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  then obtain x xs where p: "p = x # xs" by (cases p) auto
  show ?case
  proof (cases "x = b")
    case True
    then have "diverge bs xs" using Cons.prems p by simp
    then show ?thesis using Cons.IH[of xs "child s b"] p True by simp
  next
    case False
    then have x: "x = (\<not> b)" by auto
    show ?thesis unfolding p x by simp
  qed
qed

lemma node_off_path: "k < length p \<Longrightarrow> node s (take k p @ (\<not> p ! k) # r) = node (punct s p ! k) r"
proof (induction p arbitrary: s k)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  then show ?case by (cases k) simp_all
qed

lemma unspine_spine: "unspine p (lefts (ev (spine p (Tip a)) s)) = punct s p"
  by (induction p arbitrary: s) (simp_all add: child_def)

lemma length_lefts_spine: "length (lefts (ev (spine p (Tip a)) s)) = length p"
  by (induction p arbitrary: s) simp_all

lemma evF_iid:
  "evF (map sh ms) = map_spmf (\<lambda>ss. concat (map2 (\<lambda>i s. ev (sh i) s) ms ss)) (iid (length ms) node_gen)"
  by (induction ms) (simp_all add: map_spmf_conv_bind_spmf bind_spmf_assoc)

lemma reveal_gen:
  assumes "length ss = length ms" "\<And>i. i \<in> set ms \<Longrightarrow> length (p i) = L"
    and "\<And>i s. i \<in> set ms \<Longrightarrow> rc i (punct s (p i)) = lk i s"
  shows "map2 (\<lambda>i c. rc i (unspine (p i) c)) ms
           (chunks (length ms) L (lefts (concat (map2 (\<lambda>i s. ev (spine (p i) (Tip (a i))) s) ms ss))))
       = map2 lk ms ss"
  using assms
proof (induction ss ms rule: list_induct2)
  case Nil
  then show ?case by simp
next
  case (Cons s ss i ms)
  have ih: "map2 (\<lambda>i c. rc i (unspine (p i) c)) ms
           (chunks (length ms) L (lefts (concat (map2 (\<lambda>i s. ev (spine (p i) (Tip (a i))) s) ms ss))))
       = map2 lk ms ss"
    by (rule Cons.IH) (use Cons.prems in auto)
  have len: "length (lefts (ev (spine (p i) (Tip (a i))) s)) = L"
    using Cons.prems(1)[of i] by (simp add: length_lefts_spine)
  have r: "rc i (unspine (p i) (lefts (ev (spine (p i) (Tip (a i))) s))) = lk i s"
    using Cons.prems(2)[of i s] by (simp add: unspine_spine)
  show ?case using ih len r by simp
qed

text \<open>What a member publishes for a ticketed tag at the path p: for every ticket j below it the
  key \<open>kf j\<close> of the ticket's seed (\<open>TicketTable::build\<close>). And \<open>besides\<close>: any function of the
  nodes beside the path to a tag (the cuts along the lane's path p and along the outcome bits
  ob), which is where every other key and label of the member's tree comes from.\<close>

definition ttab :: "(nat \<Rightarrow> 'seed \<Rightarrow> 'q) \<Rightarrow> ('i \<Rightarrow> nat \<Rightarrow> 'a) \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> 'i list \<Rightarrow> 's list
    \<Rightarrow> (nat \<Rightarrow> 'q option) list" where
  "ttab kf tat p d ms ss
     = map2 (\<lambda>i s j. if j < 2 ^ d then Some (kf j (E (tat i j) (node s (p @ bitsof d j)))) else None) ms ss"

definition besides :: "('i \<Rightarrow> 's list \<Rightarrow> 's list \<Rightarrow> 'x) \<Rightarrow> bool list \<Rightarrow> bool list \<Rightarrow> 'i list \<Rightarrow> 's list \<Rightarrow> 'x list" where
  "besides oth p ob ms ss = map2 (\<lambda>i s. oth i (punct s p) (punct (node s p) ob)) ms ss"

text \<open>Puncturing at the end of a ticketed lane, the statement of section 5 of the sketch. The
  shape is the spine to the tag (the lane's path p, then the outcome bits o), and below the tag
  the shape of the resolution for the included set S. Its cuts are the member's kept state, the
  nodes of the lane's other outcomes and the release; its tips carry the seeds of the excluded
  tickets.

  The included set S is a fixed parameter here: it is chosen before the master is sampled.
  The theorem is about the outputs of the tree (the cut values and the tip seeds, jointly); it
  has no ciphertext in it, and it does not say that a ticket chosen among the excluded ones
  after the keys are seen costs nothing. That choice is the sum of theory Tickets_Adaptive.
  Reading one excluded ticket's seed out of the seed assignment needs injective atom names
  (\<open>resolved_seeds\<close>).\<close>

lemma resolved_cuts:
  "mset (lefts (ev (spine (p @ ob) (tshape d nm S)) s))
   = mset (punct s p) + mset (punct (node s p) ob) + mset (map (node (node s (p @ ob))) (cover d S))"
  by (simp only: spine_lefts) (simp add: punct_append lefts_ev cuts_tshape)

lemma resolved_seeds:
  assumes "inj_on nm {..<2 ^ d}" "j < 2 ^ d" "\<not> S j"
  shows "sdu (ev (tshape d nm S) (node s (p @ ob))) g (nm j) = E (nm j) (node s (p @ ob @ bitsof d j))"
proof -
  have x: "sdu (ev (tshape d nm S) x) g (nm j) = E (nm j) (node x (bitsof d j))" for x
  proof -
    let ?ys = "map (\<lambda>j. (nm j, E (nm j) (node x (bitsof d j)))) (filter (\<lambda>j. \<not> S j) [0..<2 ^ d])"
    have e: "map (\<lambda>(q, a). (a, E a (node x q))) (tipo (tshape d nm S)) = ?ys"
      by (simp add: tipo_tshape o_def)
    have inj: "inj_on nm (set (filter (\<lambda>j. \<not> S j) [0..<2 ^ d]))"
      by (rule inj_on_subset[OF assms(1)]) auto
    have d: "distinct (map fst ?ys)" using inj by (simp add: o_def distinct_map)
    have m: "(nm j, E (nm j) (node x (bitsof d j))) \<in> set ?ys" using assms(2,3) by auto
    have "sdu (ev (tshape d nm S) x) g (nm j) = sdu (map (Inr :: 'a \<times> 'seed \<Rightarrow> 's + 'a \<times> 'seed) ?ys) g (nm j)"
      by (subst sdu_ev) (simp only: e)
    also have "\<dots> = E (nm j) (node x (bitsof d j))" by (rule sdu_Inr_at[OF d m])
    finally show ?thesis .
  qed
  show ?thesis by (simp only: x) (simp add: node_append)
qed

theorem resolved_forward_secure:
  "\<bar>spmf (bind_spmf node_gen (\<lambda>s. C (lefts (ev (spine (p @ ob) (tshape d nm S)) s))
         (sdu (ev (tshape d nm S) (node s (p @ ob))) g))) True
    - spmf (bind_spmf (auxI (spine (p @ ob) (tshape d nm S))) (\<lambda>aux.
         bind_spmf (sampa (\<lambda>_. seed_gen) (map nm (filter (\<lambda>j. \<not> S j) [0..<2 ^ d])) g) (\<lambda>sd. C aux sd))) True\<bar>
   \<le> gb (spine (p @ ob) (tshape d nm S)) (\<lambda>zs. C (lefts zs) (sdu zs g))"
  using puncture_forward_secure[of C "p @ ob" "tshape d nm S" g] by (simp add: tips_tshape)

end

section \<open>A KEM whose public key carries a hash of the seed\<close>

text \<open>
  The code publishes with each key a hash of its seed (\<open>seed_hash\<close> for a tag; for ticket j
  the seed leaf, a hash of j and the seed, which the published ticket key shows through the
  root of the tree over all seed leaves). The labelled KEM has public key (pk, lf seed), with
  \<open>lf\<close> the label function of the key in question; encapsulation ignores the label.
  Its IND-CPA advantage is the KEM's, for an adversary that draws the label itself, plus two
  leaf-hiding terms: the label of a fresh seed against an independent one, given pk.
\<close>

locale labelled_kem = kem seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen
  for seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
  +
  fixes lf :: "'seed \<Rightarrow> 'l"
    and lab_gen :: "'l spmf"

sublocale labelled_kem \<subseteq> L: kem seed_gen "\<lambda>\<sigma>. ((fst (kem_keygen \<sigma>), lf \<sigma>), snd (kem_keygen \<sigma>))" coin_gen
  "\<lambda>y c. encaps_det (fst y) c" decaps kem_key_gen .

context labelled_kem
begin

definition lh_adv :: "('pk \<Rightarrow> 'l \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "lh_adv D = \<bar>spmf (bind_spmf seed_gen (\<lambda>\<sigma>. D (kem_pk \<sigma>) (lf \<sigma>))) True
     - spmf (bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf lab_gen (D (kem_pk \<sigma>)))) True\<bar>"

definition unlab :: "('pk \<times> 'l \<Rightarrow> 'kc \<Rightarrow> 'k \<Rightarrow> bool spmf) \<Rightarrow> 'pk \<Rightarrow> 'kc \<Rightarrow> 'k \<Rightarrow> bool spmf" where
  "unlab \<A> pk c k = bind_spmf lab_gen (\<lambda>u. \<A> (pk, u) c k)"

definition lh_red :: "bool \<Rightarrow> ('pk \<times> 'l \<Rightarrow> 'kc \<Rightarrow> 'k \<Rightarrow> bool spmf) \<Rightarrow> 'pk \<Rightarrow> 'l \<Rightarrow> bool spmf" where
  "lh_red b \<A> pk u = bind_spmf (encaps pk) (\<lambda>ck. bind_spmf kem_key_gen (\<lambda>k1.
     \<A> (pk, u) (fst ck) (if b then snd ck else k1)))"

lemma labelled_game: "L.cpa_game b \<A> = bind_spmf seed_gen (\<lambda>\<sigma>. lh_red b \<A> (kem_pk \<sigma>) (lf \<sigma>))"
  by (simp add: L.cpa_game_def L.kem_pk_def L.encaps_def lh_red_def kem_pk_def encaps_def split_def)

lemma unlabelled_game:
  "cpa_game b (unlab \<A>) = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf lab_gen (lh_red b \<A> (kem_pk \<sigma>)))"
proof -
  have c: "bind_spmf (encaps pk) (\<lambda>ck. bind_spmf kem_key_gen (\<lambda>k1. bind_spmf lab_gen (\<lambda>u. F ck k1 u)))
      = bind_spmf lab_gen (\<lambda>u. bind_spmf (encaps pk) (\<lambda>ck. bind_spmf kem_key_gen (\<lambda>k1. F ck k1 u)))"
    for pk and F :: "'kc \<times> 'k \<Rightarrow> 'k \<Rightarrow> 'l \<Rightarrow> bool spmf"
  proof -
    have "bind_spmf (encaps pk) (\<lambda>ck. bind_spmf kem_key_gen (\<lambda>k1. bind_spmf lab_gen (\<lambda>u. F ck k1 u)))
        = bind_spmf (encaps pk) (\<lambda>ck. bind_spmf lab_gen (\<lambda>u. bind_spmf kem_key_gen (\<lambda>k1. F ck k1 u)))"
      by (rule bind_spmf_cong[OF refl], rule bind_commute_spmf)
    also have "\<dots> = bind_spmf lab_gen (\<lambda>u. bind_spmf (encaps pk) (\<lambda>ck. bind_spmf kem_key_gen (\<lambda>k1. F ck k1 u)))"
      by (rule bind_commute_spmf)
    finally show ?thesis .
  qed
  show ?thesis
    by (simp add: cpa_game_def unlab_def lh_red_def[abs_def] split_def c)
qed

theorem labelled_cpa:
  "L.cpa_adv \<A> \<le> cpa_adv (unlab \<A>) + lh_adv (lh_red True \<A>) + lh_adv (lh_red False \<A>)"
  unfolding L.cpa_adv_def cpa_adv_def lh_adv_def labelled_game unlabelled_game by linarith

end

section \<open>The secrecy game after stage 1\<close>

context secrecy_rom
begin

text \<open>\<open>rom_body\<close> is stage 1 followed by the challenge; \<open>chal\<close> is the part after stage 1.\<close>

definition chal where
  "chal b \<A>2 sd z =
     bind_spmf (spmf_of_set UNIV) (\<lambda>K.
     bind_spmf (sel (snd z) (K, digest (header (formula, ek (pkf sd) (fst (fst z))) (fst (fst z))))) (\<lambda>\<rho>.
       if valid_msgs (fst (snd (fst z))) (fst (snd (snd (fst z)))) then
         map_spmf fst (exec_gpv (ro_at (K, digest (header (formula, ek (pkf sd) (fst (fst z))) (fst (fst z)))) \<rho>)
           (\<A>2 (snd (snd (snd (fst z)))) (enc_with (ek (pkf sd) (fst (fst z))) (fst (fst z)) K \<rho>
              (if b then fst (snd (fst z)) else fst (snd (snd (fst z)))))) (snd z))
       else return_pmf None))"

lemma rom_body_chal: "rom_body b \<A>1 \<A>2 sd = bind_spmf (exec_gpv ro (\<A>1 (pkf sd) (osd sd)) Map.empty) (chal b \<A>2 sd)"
  unfolding rom_body_def chal_def ..

lemma chal_state:
  assumes "\<A>2 (snd (snd (snd (fst z)))) = \<A>2' (snd (snd (snd (fst z))))"
  shows "chal b \<A>2 sd z = chal b \<A>2' sd z"
  by (simp only: chal_def assms)

lemma chal_false: "spmf (chal b (\<lambda>_ _. Done False) sd z) True = 0"
proof -
  have "spmf (chal b (\<lambda>_ _. Done False) sd z) True \<le> 0"
    unfolding chal_def
    by (rule spmf_bind_le_const, rule spmf_bind_le_const) (simp_all add: map_spmf_conv_bind_spmf)
  then show ?thesis using pmf_nonneg[of "chal b (\<lambda>_ _. Done False) sd z" "Some True"] by linarith
qed

end

lemma in_set_bind_spmfE:
  assumes "x \<in> set_spmf (bind_spmf p f)"
  obtains y where "y \<in> set_spmf p" "x \<in> set_spmf (f y)"
  using assms by (auto simp add: set_bind_spmf)

lemma spmf_bind_cong_at:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) y = spmf (g x) y"
  shows "spmf (p \<bind> f) y = spmf (p \<bind> g) y"
  using spmf_bind_mono[of p f y g] spmf_bind_mono[of p g y f] assms by (simp add: order_antisym)

section \<open>Secrecy against a leak computable from the punctured state\<close>

text \<open>
  One leaf per honest member: member i's shape is the spine to the path \<open>path i\<close> with the
  atom \<open>nm i\<close> at its tip. The leak game is the game of theory Secrecy_GGM with the masters
  sampled explicitly; stage 1 receives \<open>lk i s\<close> for every honest master s, in member order,
  instead of the cut values. If each \<open>lk i\<close> is computed by \<open>rc i\<close> from the punctured state,
  the game is \<open>ggm_game\<close> for the adversary that applies \<open>rc\<close> to the cut values itself, and the
  bound of \<open>ggm_secrecy\<close> applies.
\<close>

locale spine_leak =
  secrecy_ggm pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue rkeys
    header digest mask aead_enc bk_gen valid_msgs node_gen G E forest rest
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and formula :: "'a formula"
    and atoms :: "'a list"
    and opened :: "'a set"
    and rogue :: "'a set"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'pk"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and mask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f) \<Rightarrow> 'w"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and E :: "'a \<Rightarrow> 's \<Rightarrow> 'seed"
    and forest :: "'a shape list"
    and rest :: "'a list"
  +
  fixes mems :: "'mem list"
    and path :: "'mem \<Rightarrow> bool list"
    and nm :: "'mem \<Rightarrow> 'a"
    and L :: nat
  assumes forest_spines: "forest = map (\<lambda>i. spine (path i) (Tip (nm i))) mems"
    and length_path: "i \<in> set mems \<Longrightarrow> length (path i) = L"
begin

definition leak_game where
  "leak_game lk b \<A>1 \<A>2 = bind_spmf (iid (length mems) node_gen) (\<lambda>ss.
     bind_spmf (sampf (\<lambda>_. seed_gen) rest) (\<lambda>g.
       rom_body b (\<A>1 (map2 lk mems ss)) \<A>2
         (sdu (concat (map2 (\<lambda>i s. T.ev (spine (path i) (Tip (nm i))) s) mems ss)) g)))"

definition reveal where
  "reveal rc aux = map2 (\<lambda>i c. rc i (unspine (path i) c)) mems (chunks (length mems) L aux)"

lemma leak_seed: "sdu (T.ev (spine p (Tip a)) s) g = g(a := E a (T.node s p))"
  by (simp add: T.spine_seeds)

lemma leak_ggm:
  assumes rc: "\<And>i s. i \<in> set mems \<Longrightarrow> rc i (T.punct s (path i)) = lk i s"
  shows "leak_game lk b \<A>1 \<A>2 = ggm_game b (\<lambda>aux. \<A>1 (reveal rc aux)) \<A>2"
proof -
  have ev: "T.evF forest
      = map_spmf (\<lambda>ss. concat (map2 (\<lambda>i s. T.ev (spine (path i) (Tip (nm i))) s) mems ss)) (iid (length mems) node_gen)"
    unfolding forest_spines by (rule T.evF_iid)
  have r: "reveal rc (lefts (concat (map2 (\<lambda>i s. T.ev (spine (path i) (Tip (nm i))) s) mems ss))) = map2 lk mems ss"
    if "ss \<in> set_spmf (iid (length mems) node_gen)" for ss
    unfolding reveal_def by (rule T.reveal_gen) (use that set_iid_length length_path rc in auto)
  show ?thesis
    unfolding ggm_game_def ev leak_game_def ggm_dist_def bind_map_spmf o_def
    by (rule bind_spmf_cong[OF refl]) (simp add: r)
qed

theorem leak_secrecy:
  assumes rc: "\<And>i s. i \<in> set mems \<Longrightarrow> rc i (T.punct s (path i)) = lk i s"
    and ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and qb: "\<And>x sd z ct y. z \<in> set_spmf (exec_gpv ro (\<A>1 x (pkf sd) (osd sd)) Map.empty)
      \<Longrightarrow> y \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
  shows "\<bar>spmf (leak_game lk True \<A>1 \<A>2) True - spmf (leak_game lk False \<A>1 \<A>2) True\<bar>
     \<le> rom_bound q (with_aux (\<lambda>aux. \<A>1 (reveal rc aux))) \<A>2
       + T.gbF forest (ggm_dist True (\<lambda>aux. \<A>1 (reveal rc aux)) \<A>2)
       + T.gbF forest (ggm_dist False (\<lambda>aux. \<A>1 (reveal rc aux)) \<A>2)"
proof -
  have "ggm_adv (\<lambda>aux. \<A>1 (reveal rc aux)) \<A>2
      \<le> rom_bound q (with_aux (\<lambda>aux. \<A>1 (reveal rc aux))) \<A>2
       + T.gbF forest (ggm_dist True (\<lambda>aux. \<A>1 (reveal rc aux)) \<A>2)
       + T.gbF forest (ggm_dist False (\<lambda>aux. \<A>1 (reveal rc aux)) \<A>2)"
    by (rule ggm_secrecy[OF ll]) (erule (1) qb)
  moreover have "leak_game lk b \<A>1 \<A>2 = ggm_game b (\<lambda>aux. \<A>1 (reveal rc aux)) \<A>2" for b
    by (rule leak_ggm) (rule rc)
  ultimately show ?thesis unfolding ggm_adv_def by simp
qed

end

section \<open>Branch secrecy\<close>

text \<open>
  \<open>seal_branches\<close> seals one ciphertext per outcome of a lane. Every member's tag for outcome o
  sits at the path \<open>pl @ o\<close> of its tree (lane path, then the outcome bits). Take the branch of
  an outcome \<open>ol\<close> that did not happen: its policy's honest atoms are the members' tags for
  \<open>ol\<close> (\<open>bat i\<close>, with seed E at the node of \<open>pl @ ol\<close>), and each honest member's shape is the
  spine to \<open>pl @ ol\<close>. The realized outcome \<open>orl\<close> is another outcome of the same lane. The
  members release the node of the realized tag and then puncture the lane, keeping the
  siblings along \<open>pl\<close>. Both are given to stage 1 for every honest member, before it chooses
  anything; the realized node is the node of a path that leaves \<open>pl @ ol\<close>, so it is below a
  cut of the spine (\<open>off_path\<close>).

  Both outcomes are parameters of the locale: the branch that loses and the outcome that is
  realized are fixed before the keys exist, and the challenge is one pair of messages for that
  one branch. An adversary that picks the losing branch after it has seen the keys pays a sum
  over the lane's outcomes, by the argument of theory Tickets_Adaptive; that sum is not written
  for branches.
\<close>

locale branch_secrecy =
  spine_leak pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue rkeys
    header digest mask aead_enc bk_gen valid_msgs node_gen G E forest rest mems "\<lambda>i. pl @ ol" bat
    "length pl + length ol"
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and formula :: "'a formula"
    and atoms :: "'a list"
    and opened :: "'a set"
    and rogue :: "'a set"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'pk"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and mask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f) \<Rightarrow> 'w"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> nat list \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "nat list \<Rightarrow> nat list \<Rightarrow> bool"
    and node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and E :: "'a \<Rightarrow> 's \<Rightarrow> 'seed"
    and forest :: "'a shape list"
    and rest :: "'a list"
    and mems :: "'mem list"
    and pl :: "bool list"
    and ol :: "bool list"
    and bat :: "'mem \<Rightarrow> 'a"
  +
  fixes orl :: "bool list"
  assumes length_orl: "length orl = length ol"
    and orl_ne: "orl \<noteq> ol"
    and valid_len: "valid_msgs m m' \<longleftrightarrow> length m = length m'"
begin

text \<open>What stage 1 gets of member i: the node of the realized tag and the punctured lane.\<close>

definition blk :: "'mem \<Rightarrow> 's \<Rightarrow> 's \<times> 's list" where
  "blk i s = (T.node s (pl @ orl), T.punct s pl)"

definition brc :: "'mem \<Rightarrow> 's list \<Rightarrow> 's \<times> 's list" where
  "brc i c = (T.descend_off (pl @ ol) c (pl @ orl), take (length pl) c)"

lemma brc_blk: "brc i (T.punct s (pl @ ol)) = blk i s"
proof -
  have "diverge ol orl" by (rule diverge_neq) (use length_orl orl_ne in auto)
  then have "T.descend_off (pl @ ol) (T.punct s (pl @ ol)) (pl @ orl) = T.node s (pl @ orl)"
    by (intro T.off_path) simp
  then show ?thesis by (simp add: brc_def blk_def T.punct_append)
qed

text \<open>The branch plaintexts: frames of one length (theory Modes), so every pair of payloads of
  at most Lb elements is a valid challenge pair.\<close>

lemma branch_frames_valid:
  assumes "\<And>x. p0 = Some x \<Longrightarrow> length x \<le> Lb" "\<And>x. p1 = Some x \<Longrightarrow> length x \<le> Lb"
  shows "valid_msgs (frame Lb p0) (frame Lb p1)"
  using frames_equal_length[OF assms] by (simp add: valid_len)

theorem branch_secrecy:
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and qb: "\<And>x sd z ct y. z \<in> set_spmf (exec_gpv ro (\<A>1 x (pkf sd) (osd sd)) Map.empty)
      \<Longrightarrow> y \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
  shows "\<bar>spmf (leak_game blk True \<A>1 \<A>2) True - spmf (leak_game blk False \<A>1 \<A>2) True\<bar>
     \<le> rom_bound q (with_aux (\<lambda>aux. \<A>1 (reveal brc aux))) \<A>2
       + T.gbF forest (ggm_dist True (\<lambda>aux. \<A>1 (reveal brc aux)) \<A>2)
       + T.gbF forest (ggm_dist False (\<lambda>aux. \<A>1 (reveal brc aux)) \<A>2)"
  by (rule leak_secrecy[OF _ ll qb]) (simp add: brc_blk)

end

section \<open>Ticketed lanes, the challenge ticket fixed\<close>

text \<open>
  The ticket space of a tag has depth \<open>bits\<close> below the tag's path \<open>pl @ ot\<close> (lane path, then
  outcome bits). The challenge is sealed to the policy of ticket \<open>jt\<close>; each honest member's
  shape is the spine to its leaf of ticket jt, with the atom \<open>tat i jt\<close> at the tip. Public keys
  are labelled as the code publishes them: ticket j's label is \<open>lfi j\<close> of its seed (the seed
  leaf of src/tickets.rs hashes the ticket's index together with the seed), so the labelled KEM
  of this locale is the one with the label \<open>lfi jt\<close>.

  Stage 1 receives, for every honest member:
  \<^item> the leaf node of every other ticket of the tag (so every other ticket's seed, key and label);
  \<^item> for every outcome \<open>oc\<close> of the lane and every included set S, the release
    (\<open>Master::resolve_tickets\<close>: the nodes of the cover of S below the tag of \<open>oc\<close>), unless
    \<open>oc\<close> is the challenge's own outcome and jt is in S;
  \<^item> the state the member keeps after \<open>resolve_tickets\<close> (the siblings along the lane's path);
  \<^item> the nodes beside the outcome bits (every other outcome of the lane).
  The releases are given as a function of the outcome and of S, so an adversary that chooses
  both after the ciphertext, and corrupts every member after the resolution, is covered. The
  ticket jt is a parameter of the locale; theory Tickets_Adaptive lets the adversary choose it.
\<close>

locale ticket_static =
  spine_leak pt N seed_gen "\<lambda>\<sigma>. ((fst (kem_keygen \<sigma>), lfi jt \<sigma>), snd (kem_keygen \<sigma>))" coin_gen
    "\<lambda>y c. encaps_det (fst y) c" decaps kem_key_gen formula atoms opened rogue rkeys
    header digest mask aead_enc bk_gen valid_msgs node_gen G E forest rest mems
    "\<lambda>i. pl @ ot @ bitsof bits jt" "\<lambda>i. tat i jt" "length pl + length ot + bits" +
  B: labelled_kem seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen "lfi jt" lab_gen
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and formula :: "'a formula"
    and atoms :: "'a list"
    and opened :: "'a set"
    and rogue :: "'a set"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'pk \<times> 'l"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'pk \<times> 'l) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and mask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f) \<Rightarrow> 'w"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and E :: "'a \<Rightarrow> 's \<Rightarrow> 'seed"
    and forest :: "'a shape list"
    and rest :: "'a list"
    and mems :: "'mem list"
    and pl :: "bool list"
    and ot :: "bool list"
    and bits :: nat
    and jt :: nat
    and tat :: "'mem \<Rightarrow> nat \<Rightarrow> 'a"
    and lfi :: "nat \<Rightarrow> 'seed \<Rightarrow> 'l"
    and lab_gen :: "'l spmf"
begin

text \<open>A resolution the challenge survives: an outcome of the lane (as many bits as \<open>ot\<close>) and
  an included set that, if the outcome is the challenge's own, omits jt.\<close>

definition rel_ok :: "bool list \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "rel_ok oc S \<longleftrightarrow> length oc = length ot \<and> (oc = ot \<longrightarrow> \<not> S jt)"

definition tlk where
  "tlk i s = ((\<lambda>j. if j < 2 ^ bits \<and> j \<noteq> jt then Some (T.node s (pl @ ot @ bitsof bits j)) else None),
     (\<lambda>oc S. if rel_ok oc S then Some (map (\<lambda>c. T.node s (pl @ oc @ c)) (cover bits S)) else None),
     T.punct s pl, T.punct (T.node s pl) ot)"

definition trc where
  "trc i c = ((\<lambda>j. if j < 2 ^ bits \<and> j \<noteq> jt
       then Some (T.descend_off (pl @ ot @ bitsof bits jt) c (pl @ ot @ bitsof bits j)) else None),
     (\<lambda>oc S. if rel_ok oc S
       then Some (map (\<lambda>c'. T.descend_off (pl @ ot @ bitsof bits jt) c (pl @ oc @ c')) (cover bits S)) else None),
     take (length pl) c, take (length ot) (drop (length pl) c))"

lemma trc_tlk:
  assumes jt_lt: "jt < 2 ^ bits"
  shows "trc i (T.punct s (pl @ ot @ bitsof bits jt)) = tlk i s"
proof -
  let ?q = "pl @ ot @ bitsof bits jt"
  have a: "T.descend_off ?q (T.punct s ?q) (pl @ ot @ bitsof bits j) = T.node s (pl @ ot @ bitsof bits j)"
    if "j < 2 ^ bits" "j \<noteq> jt" for j
  proof (rule T.off_path)
    have "bitsof bits j \<noteq> bitsof bits jt" using bitsof_inj[OF that(1) jt_lt] that(2) by blast
    then have "diverge (bitsof bits jt) (bitsof bits j)" by (intro diverge_neq) simp_all
    then show "diverge ?q (pl @ ot @ bitsof bits j)" by simp
  qed
  have b: "T.descend_off ?q (T.punct s ?q) (pl @ oc @ c) = T.node s (pl @ oc @ c)"
    if "rel_ok oc S" "c \<in> set (cover bits S)" for oc S c
  proof (rule T.off_path)
    have "diverge (ot @ bitsof bits jt) (oc @ c)"
    proof (cases "oc = ot")
      case True
      then have "\<not> S jt" using that(1) by (simp add: rel_ok_def)
      then show ?thesis using True cover_diverge[OF jt_lt _ that(2)] by simp
    next
      case False
      have "diverge ot oc" by (rule diverge_neq) (use that(1) False in \<open>auto simp add: rel_ok_def\<close>)
      then show ?thesis by (rule diverge_appI)
    qed
    then show "diverge ?q (pl @ oc @ c)" by simp
  qed
  have J: "(\<lambda>j. if j < 2 ^ bits \<and> j \<noteq> jt then Some (T.descend_off ?q (T.punct s ?q) (pl @ ot @ bitsof bits j)) else None)
      = (\<lambda>j. if j < 2 ^ bits \<and> j \<noteq> jt then Some (T.node s (pl @ ot @ bitsof bits j)) else None)"
    by (rule ext) (simp add: a)
  have R: "(\<lambda>oc S. if rel_ok oc S then Some (map (\<lambda>c'. T.descend_off ?q (T.punct s ?q) (pl @ oc @ c')) (cover bits S)) else None)
      = (\<lambda>oc S. if rel_ok oc S then Some (map (\<lambda>c. T.node s (pl @ oc @ c)) (cover bits S)) else None)"
    by (intro ext) (auto simp add: b)
  show ?thesis unfolding trc_def tlk_def J R by (simp add: T.punct_append)
qed

text \<open>The bound: that of \<open>ggm_secrecy\<close> for the adversary that computes the leak from the cuts.
  Its IND-CPA terms are for the KEM labelled with \<open>lfi jt\<close>.\<close>

definition tk_bound where
  "tk_bound q \<A>1 \<A>2 = rom_bound q (with_aux (\<lambda>aux. \<A>1 (reveal trc aux))) \<A>2
       + T.gbF forest (ggm_dist True (\<lambda>aux. \<A>1 (reveal trc aux)) \<A>2)
       + T.gbF forest (ggm_dist False (\<lambda>aux. \<A>1 (reveal trc aux)) \<A>2)"

theorem ticket_static_secrecy:
  assumes jt_lt: "jt < 2 ^ bits"
    and ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and qb: "\<And>x sd z ct y. z \<in> set_spmf (exec_gpv ro (\<A>1 x (pkf sd) (osd sd)) Map.empty)
      \<Longrightarrow> y \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
  shows "\<bar>spmf (leak_game tlk True \<A>1 \<A>2) True - spmf (leak_game tlk False \<A>1 \<A>2) True\<bar> \<le> tk_bound q \<A>1 \<A>2"
  unfolding tk_bound_def by (rule leak_secrecy[OF _ ll qb]) (simp add: trc_tlk[OF jt_lt])

text \<open>The IND-CPA terms of \<open>rom_bound\<close> are for the labelled KEM. Each is at most an IND-CPA
  advantage against the KEM itself plus two leaf-hiding terms. \<open>rom_bound\<close> has four such terms
  for an honest leaf (two challenge bits, each with the guess and with the test of the
  derivation point, \<open>step_adv\<close> of theory Secrecy), so substituting gives eight hiding terms
  for a leaf, not two.\<close>

corollary ticket_cpa_term:
  "K.cpa_adv \<A> \<le> B.cpa_adv (B.unlab \<A>) + B.lh_adv (B.lh_red True \<A>) + B.lh_adv (B.lh_red False \<A>)"
  by (rule B.labelled_cpa)

subsection \<open>The adaptive game on the runs whose challenge ticket is jt\<close>

text \<open>
  The adaptive adversary has three stages (theory Tickets_Adaptive states the game).
  \<^item> Stage 1 receives every honest member's public table of the tag (the labelled key of every
    ticket, in member order) and \<open>besides\<close>, the rest of what the member publishes from the
    same master, as any function \<open>oth\<close> of the nodes beside the path to the tag. It names the
    challenge ticket, a context (with the corrupted members' keys), two messages and a state.
  \<^item> Stage 2 receives the ciphertext and names the resolution: an outcome of the lane and an
    included set.
  \<^item> Stage 3 receives, for every honest member, its release for that resolution and the state
    it keeps afterwards.
  A run whose resolution includes the challenge ticket (\<open>rel_ok\<close> fails) counts as a loss.

  \<open>adj_game\<close> is that game on the runs whose challenge ticket is jt (the others count as a
  loss). The reduction runs the adversary inside the leak game: the table of every other
  ticket, \<open>besides\<close> and every release come from the leak.
\<close>

definition lpk :: "nat \<Rightarrow> 'seed \<Rightarrow> 'pk \<times> 'l" where "lpk j \<sigma> = (fst (kem_keygen \<sigma>), lfi j \<sigma>)"

definition tbl :: "'s list \<Rightarrow> (nat \<Rightarrow> ('pk \<times> 'l) option) list" where
  "tbl ss = T.ttab lpk tat (pl @ ot) bits mems ss"

definition tblx where
  "tblx x P = map2 (\<lambda>i xi j. if j = jt then Some (P (tat i jt)) else map_option (\<lambda>nd. lpk j (E (tat i j) nd)) (fst xi j))
     mems x"

definition oth_of where
  "oth_of oth x = map2 (\<lambda>i xi. oth i (fst (snd (snd xi))) (snd (snd (snd xi)))) mems x"

definition rel_of where
  "rel_of x oc S = map (\<lambda>xi. (fst (snd xi) oc S, fst (snd (snd xi)))) x"

definition A1of where
  "A1of oth \<A>1 x P os = bind_gpv (\<A>1 (tblx x P) (oth_of oth x)) (\<lambda>r.
     Done (fst (snd r), fst (snd (snd r)), fst (snd (snd (snd r))), (fst r, snd (snd (snd (snd r))), x)))"

definition A2of where
  "A2of \<A>2 \<A>3 st ct = (case st of (j, s, x) \<Rightarrow> if j \<noteq> jt then Done False
     else bind_gpv (\<A>2 s ct) (\<lambda>r. if rel_ok (fst r) (fst (snd r))
       then \<A>3 (snd (snd r)) (rel_of x (fst r) (fst (snd r))) else Done False))"

definition reshape where
  "reshape ss z = ((fst (snd (fst z)), fst (snd (snd (fst z))), fst (snd (snd (snd (fst z)))),
     (fst (fst z), snd (snd (snd (snd (fst z)))), map2 tlk mems ss)), snd z)"

definition sdt where
  "sdt ss g = sdu (concat (map2 (\<lambda>i s. T.ev (spine (pl @ ot @ bitsof bits jt) (Tip (tat i jt))) s) mems ss)) g"

definition adj_cont where
  "adj_cont b \<A>2 \<A>3 ss z = bind_spmf (sampf (\<lambda>_. seed_gen) rest) (\<lambda>g.
     chal b (A2of \<A>2 \<A>3) (sdt ss g) (reshape ss z))"

definition adj_game where
  "adj_game b oth \<A>1 \<A>2 \<A>3 = bind_spmf (iid (length mems) node_gen) (\<lambda>ss.
     bind_spmf (exec_gpv ro (\<A>1 (tbl ss) (T.besides oth pl ot mems ss)) Map.empty) (\<lambda>z.
       if fst (fst z) = jt then adj_cont b \<A>2 \<A>3 ss z else return_spmf False))"

text \<open>What the continuation hands to stages 2 and 3 is the real thing: the release of every
  honest member for the named resolution, and its punctured lane.\<close>

lemma rel_real:
  assumes "length ss = length mems"
  shows "rel_of (map2 tlk mems ss) oc S
     = map (\<lambda>s. (if rel_ok oc S then Some (map (\<lambda>c. T.node s (pl @ oc @ c)) (cover bits S)) else None, T.punct s pl)) ss"
  by (rule nth_equalityI) (use assms in \<open>simp_all add: rel_of_def tlk_def\<close>)

lemma oth_real:
  assumes "length ss = length mems"
  shows "oth_of oth (map2 tlk mems ss) = T.besides oth pl ot mems ss"
  by (rule nth_equalityI) (use assms in \<open>simp_all add: oth_of_def T.besides_def tlk_def\<close>)

lemma sdu_spines:
  assumes "length ss = length ms" "distinct (map a ms)" "k < length ms"
  shows "sdu (concat (map2 (\<lambda>i s. T.ev (spine p (Tip (a i))) s) ms ss)) g (a (ms ! k)) = E (a (ms ! k)) (T.node (ss ! k) p)"
  using assms
proof (induction ss ms arbitrary: k rule: list_induct2)
  case Nil
  then show ?case by simp
next
  case (Cons s ss i ms)
  show ?case
  proof (cases k)
    case 0
    then show ?thesis by (simp add: leak_seed)
  next
    case (Suc k')
    then have k': "k' < length ms" using Cons.prems by simp
    have mem: "a (ms ! k') \<in> a ` set ms" using k' by simp
    have ne: "a (ms ! k') \<noteq> a i" using Cons.prems(1) mem by auto
    have "sdu (concat (map2 (\<lambda>i s. T.ev (spine p (Tip (a i))) s) ms ss)) g (a (ms ! k')) = E (a (ms ! k')) (T.node (ss ! k') p)"
      by (rule Cons.IH) (use Cons.prems k' in simp_all)
    then show ?thesis using Suc ne by (simp add: leak_seed)
  qed
qed

lemma tblx_tbl:
  assumes jt_lt: "jt < 2 ^ bits"
    and len: "length ss = length mems" and dist: "distinct (map (\<lambda>i. tat i jt) mems)"
  shows "tblx (map2 tlk mems ss) (pkf (sdt ss g)) = tbl ss"
proof (rule nth_equalityI)
  show "length (tblx (map2 tlk mems ss) (pkf (sdt ss g))) = length (tbl ss)"
    using len by (simp add: tblx_def tbl_def T.ttab_def)
next
  fix k assume "k < length (tblx (map2 tlk mems ss) (pkf (sdt ss g)))"
  then have k: "k < length mems" using len by (simp add: tblx_def)
  have sd: "sdt ss g (tat (mems ! k) jt) = E (tat (mems ! k) jt) (T.node (ss ! k) (pl @ ot @ bitsof bits jt))"
    unfolding sdt_def using sdu_spines[OF len dist k, of "pl @ ot @ bitsof bits jt" g] by simp
  have pk: "pkf (sdt ss g) (tat (mems ! k) jt) = lpk jt (sdt ss g (tat (mems ! k) jt))"
    by (simp add: pkf_def K.kem_pk_def lpk_def)
  show "tblx (map2 tlk mems ss) (pkf (sdt ss g)) ! k = tbl ss ! k"
    using k len jt_lt by (auto simp add: tblx_def tbl_def T.ttab_def tlk_def pk sd fun_eq_iff)
qed

lemma exec_A1of:
  "exec_gpv ro (A1of oth \<A>1 x P os) s = map_spmf (\<lambda>z. ((fst (snd (fst z)), fst (snd (snd (fst z))), fst (snd (snd (snd (fst z)))),
     (fst (fst z), snd (snd (snd (snd (fst z)))), x)), snd z)) (exec_gpv ro (\<A>1 (tblx x P) (oth_of oth x)) s)"
  by (simp add: A1of_def exec_gpv_bind map_spmf_conv_bind_spmf split_def)

text \<open>Only the mass of True is preserved (the two games lose mass in different places on a
  run that names another ticket), which is what an advantage needs.\<close>

theorem adj_leak:
  assumes jt_lt: "jt < 2 ^ bits" and dist: "distinct (map (\<lambda>i. tat i jt) mems)"
  shows "spmf (adj_game b oth \<A>1 \<A>2 \<A>3) True = spmf (leak_game tlk b (A1of oth \<A>1) (A2of \<A>2 \<A>3)) True"
proof -
  have lg: "leak_game tlk b (A1of oth \<A>1) (A2of \<A>2 \<A>3) = bind_spmf (iid (length mems) node_gen) (\<lambda>ss.
      bind_spmf (exec_gpv ro (\<A>1 (tbl ss) (T.besides oth pl ot mems ss)) Map.empty) (\<lambda>z. adj_cont b \<A>2 \<A>3 ss z))"
  proof (unfold leak_game_def, rule bind_spmf_cong[OF refl])
    fix ss assume ss: "ss \<in> set_spmf (iid (length mems) node_gen)"
    then have len: "length ss = length mems" by (rule set_iid_length)
    have "bind_spmf (sampf (\<lambda>_. seed_gen) rest) (\<lambda>g. rom_body b (A1of oth \<A>1 (map2 tlk mems ss)) (A2of \<A>2 \<A>3) (sdt ss g))
        = bind_spmf (sampf (\<lambda>_. seed_gen) rest) (\<lambda>g. bind_spmf (exec_gpv ro (\<A>1 (tbl ss) (T.besides oth pl ot mems ss)) Map.empty) (\<lambda>z.
            chal b (A2of \<A>2 \<A>3) (sdt ss g) (reshape ss z)))"
      by (rule bind_spmf_cong[OF refl])
         (simp add: rom_body_chal exec_A1of tblx_tbl[OF jt_lt len dist] oth_real[OF len] bind_map_spmf o_def reshape_def)
    also have "\<dots> = bind_spmf (exec_gpv ro (\<A>1 (tbl ss) (T.besides oth pl ot mems ss)) Map.empty) (\<lambda>z. adj_cont b \<A>2 \<A>3 ss z)"
      unfolding adj_cont_def by (rule bind_commute_spmf)
    finally show "bind_spmf (sampf (\<lambda>_. seed_gen) rest) (\<lambda>g. rom_body b (A1of oth \<A>1 (map2 tlk mems ss)) (A2of \<A>2 \<A>3)
          (sdu (concat (map2 (\<lambda>i s. T.ev (spine (pl @ ot @ bitsof bits jt) (Tip (tat i jt))) s) mems ss)) g))
        = bind_spmf (exec_gpv ro (\<A>1 (tbl ss) (T.besides oth pl ot mems ss)) Map.empty) (\<lambda>z. adj_cont b \<A>2 \<A>3 ss z)"
      unfolding sdt_def .
  qed
  have off: "spmf (adj_cont b \<A>2 \<A>3 ss z) True = 0" if "fst (fst z) \<noteq> jt" for ss z
  proof -
    have st: "snd (snd (snd (fst (reshape ss z)))) = (fst (fst z), snd (snd (snd (snd (fst z)))), map2 tlk mems ss)"
      by (simp add: reshape_def)
    have a2: "A2of \<A>2 \<A>3 (snd (snd (snd (fst (reshape ss z))))) = (\<lambda>_ _. Done False) (snd (snd (snd (fst (reshape ss z)))))"
      unfolding st by (rule ext) (simp add: A2of_def that)
    have "chal b (A2of \<A>2 \<A>3) sd (reshape ss z) = chal b (\<lambda>_ _. Done False) sd (reshape ss z)" for sd
      by (rule chal_state[where \<A>2' = "\<lambda>_ _. Done False"]) (rule a2)
    then have c: "spmf (chal b (A2of \<A>2 \<A>3) sd (reshape ss z)) True = 0" for sd by (simp add: chal_false)
    have "spmf (adj_cont b \<A>2 \<A>3 ss z) True \<le> 0"
      unfolding adj_cont_def by (rule spmf_bind_le_const) (simp_all add: c)
    then show ?thesis using pmf_nonneg[of "adj_cont b \<A>2 \<A>3 ss z" "Some True"] by linarith
  qed
  show ?thesis
    unfolding lg adj_game_def
    by (rule spmf_bind_cong_at, rule spmf_bind_cong_at) (simp add: off)
qed

subsection \<open>The premises of the static theorem, from premises on the three stages\<close>

text \<open>The derived second stage is lossless if stages 2 and 3 are.\<close>

lemma A2of_lossless:
  assumes "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)" "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
  shows "lossless_gpv \<I>_full (A2of \<A>2 \<A>3 st ct)"
  by (auto simp add: A2of_def assms split: prod.split)

text \<open>The query budget of the three stages: in every run the oracle's table holds at most q
  points when each stage ends. (The table only grows; the unions with the table after stage 1
  keep the form of the premise of \<open>rom_secrecy\<close>.)\<close>

definition abud where
  "abud q \<A>1 \<A>2 \<A>3 \<longleftrightarrow> (\<forall>tb u z. z \<in> set_spmf (exec_gpv ro (\<A>1 tb u) Map.empty) \<longrightarrow>
     finite (dom (snd z)) \<and> card (dom (snd z)) \<le> q \<and>
     (\<forall>ct y. y \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (snd (fst z))))) ct) (snd z)) \<longrightarrow>
        finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q \<and>
        (\<forall>r w. w \<in> set_spmf (exec_gpv ro (\<A>3 (snd (snd (fst y))) r) (snd y)) \<longrightarrow>
           finite (dom (snd z) \<union> dom (snd w)) \<and> card (dom (snd z) \<union> dom (snd w)) \<le> q)))"

lemma derived_budget:
  assumes bud: "abud q \<A>1 \<A>2 \<A>3"
    and z: "z \<in> set_spmf (exec_gpv ro (A1of oth \<A>1 x P os) Map.empty)"
    and y: "y \<in> set_spmf (exec_gpv ro (A2of \<A>2 \<A>3 (snd (snd (snd (fst z)))) ct) (snd z))"
  shows "finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
proof -
  from z obtain z' where z': "z' \<in> set_spmf (exec_gpv ro (\<A>1 (tblx x P) (oth_of oth x)) Map.empty)"
    and zs: "snd z = snd z'"
    and st: "snd (snd (snd (fst z))) = (fst (fst z'), snd (snd (snd (snd (fst z')))), x)"
    by (auto simp add: exec_A1of)
  from bud z' have b1: "finite (dom (snd z')) \<and> card (dom (snd z')) \<le> q"
    unfolding abud_def by blast
  have b2: "finite (dom (snd z') \<union> dom (snd y2)) \<and> card (dom (snd z') \<union> dom (snd y2)) \<le> q"
    if "y2 \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (snd (fst z'))))) ct) (snd z'))" for y2
    using bud z' that unfolding abud_def by blast
  have b3: "finite (dom (snd z') \<union> dom (snd w)) \<and> card (dom (snd z') \<union> dom (snd w)) \<le> q"
    if "y2 \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (snd (fst z'))))) ct) (snd z'))"
      "w \<in> set_spmf (exec_gpv ro (\<A>3 (snd (snd (fst y2))) r) (snd y2))" for y2 r w
    using bud z' that unfolding abud_def by blast
  show ?thesis
  proof (cases "fst (fst z') = jt")
    case False
    then have "y = (False, snd z')" using y unfolding st zs by (simp add: A2of_def)
    then show ?thesis using b1 zs by simp
  next
    case True
    let ?k = "\<lambda>r. if rel_ok (fst r) (fst (snd r)) then \<A>3 (snd (snd r)) (rel_of x (fst r) (fst (snd r))) else Done False"
    have A2: "A2of \<A>2 \<A>3 (snd (snd (snd (fst z)))) ct = bind_gpv (\<A>2 (snd (snd (snd (snd (fst z'))))) ct) ?k"
      unfolding st using True by (simp add: A2of_def)
    have E: "exec_gpv ro (A2of \<A>2 \<A>3 (snd (snd (snd (fst z)))) ct) (snd z)
        = bind_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (snd (fst z'))))) ct) (snd z')) (\<lambda>y2. exec_gpv ro (?k (fst y2)) (snd y2))"
      unfolding A2 zs by (simp add: exec_gpv_bind split_def)
    have "y \<in> set_spmf (bind_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (snd (fst z'))))) ct) (snd z'))
        (\<lambda>y2. exec_gpv ro (?k (fst y2)) (snd y2)))"
      using y unfolding E .
    then obtain y2 where y2: "y2 \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (snd (fst z'))))) ct) (snd z'))"
      and yy: "y \<in> set_spmf (exec_gpv ro (?k (fst y2)) (snd y2))"
      by (rule in_set_bind_spmfE)
    show ?thesis
    proof (cases "rel_ok (fst (fst y2)) (fst (snd (fst y2)))")
      case True
      then have "y \<in> set_spmf (exec_gpv ro (\<A>3 (snd (snd (fst y2))) (rel_of x (fst (fst y2)) (fst (snd (fst y2))))) (snd y2))"
        using yy by simp
      then have "finite (dom (snd z') \<union> dom (snd y)) \<and> card (dom (snd z') \<union> dom (snd y)) \<le> q"
        by (rule b3[OF y2])
      then show ?thesis using zs by simp
    next
      case False
      then have "y = (False, snd y2)" using yy by simp
      then show ?thesis using b2[OF y2] zs by simp
    qed
  qed
qed

text \<open>The static theorem for the three-stage adversary, on the runs that name jt.\<close>

theorem adj_static:
  assumes jt_lt: "jt < 2 ^ bits" and dist: "distinct (map (\<lambda>i. tat i jt) mems)"
    and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)" and l3: "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
    and bud: "abud q \<A>1 \<A>2 \<A>3"
  shows "\<bar>spmf (adj_game True oth \<A>1 \<A>2 \<A>3) True - spmf (adj_game False oth \<A>1 \<A>2 \<A>3) True\<bar>
     \<le> tk_bound q (A1of oth \<A>1) (A2of \<A>2 \<A>3)"
  unfolding adj_leak[OF jt_lt dist]
  by (rule ticket_static_secrecy[OF jt_lt A2of_lossless[OF l2 l3]], erule (1) derived_budget[OF bud])

end


section \<open>Instances\<close>

lemma tk_pt_inj: "inj_on (\<lambda>i. abs_gf (int i + 1)) {..<3328}"
  using gf_points(1)[of 3328] by (simp add: gf_points_def distinct_map lessThan_atLeast0)

lemma tk_pt_nz: "i < 3328 \<Longrightarrow> abs_gf (int i + 1) \<noteq> 0"
  using gf_points(2)[of 3328] by (force simp add: gf_points_def)

interpretation tk_sharing: formula_sharing "\<lambda>i. abs_gf (int i + 1)" 3328
  by unfold_locales (rule tk_pt_inj, rule tk_pt_nz)

interpretation ex_leak: spine_leak "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 1 [Atom ()]" "[()]" "{}" "{}" "\<lambda>(_ :: unit) (_ :: unit). ()"
  "\<lambda>(_ :: unit formula \<times> (unit \<Rightarrow> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x"
  "\<lambda>_ _ (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "return_spmf ()" "\<lambda>_. ((), ())" "\<lambda>(_ :: unit) (_ :: unit). ()"
  "[spine [True, False] (Tip ())]" "[]"
  "[()]" "\<lambda>_ :: unit. [True, False]" "\<lambda>_ :: unit. ()" 2
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate)

text \<open>A lane with path [True] and one-bit outcomes: the branch of outcome [False] lost to
  outcome [True].\<close>

interpretation ex_branch: branch_secrecy "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 1 [Atom ()]" "[()]" "{}" "{}" "\<lambda>(_ :: unit) (_ :: unit). ()"
  "\<lambda>(_ :: unit formula \<times> (unit \<Rightarrow> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x"
  "\<lambda>_ _ (m :: nat list). m" "return_spmf ()" "\<lambda>m m'. length m = length m'"
  "return_spmf ()" "\<lambda>_. ((), ())" "\<lambda>(_ :: unit) (_ :: unit). ()"
  "[spine [True, False] (Tip ())]" "[]"
  "[()]" "[True]" "[False]" "\<lambda>_ :: unit. ()" "[True]"
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate)

text \<open>A tag with an empty lane path, a one-bit outcome [True] and two tickets; the challenge is
  ticket 0. The labelled key is (key, seed leaf of the ticket).\<close>

interpretation ex_ticket: ticket_static "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 1 [Atom ()]" "[()]" "{}" "{}" "\<lambda>(_ :: unit) (_ :: unit). ((), ())"
  "\<lambda>(_ :: unit formula \<times> (unit \<Rightarrow> unit \<times> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x"
  "\<lambda>_ _ (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "return_spmf ()" "\<lambda>_. ((), ())" "\<lambda>(_ :: unit) (_ :: unit). ()"
  "[spine [True, False] (Tip ())]" "[]"
  "[()]" "[]" "[True]" 1 0 "\<lambda>(_ :: unit) (_ :: nat). ()" "\<lambda>(_ :: nat) (_ :: unit). ()" "return_spmf ()"
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate)

end
