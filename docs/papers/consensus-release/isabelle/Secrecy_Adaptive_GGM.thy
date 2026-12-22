theory Secrecy_Adaptive_GGM
  imports Secrecy_Adaptive Tickets
begin

text \<open>
  Secrecy against late corruption with the seeds the code uses (pqtr-sched, src/master.rs).

  A member holds one master, the root of a binary tree; the seed of an atom is the expansion E
  of the tree node at the atom's path. What a member holds at any time is a list of tree
  nodes: the root at first, and after \<open>Master::puncture_prefix\<close> the nodes beside each erased
  path (\<open>punct\<close> of theory GGM). Corrupting a member returns the nodes it then holds.

  The game lets the adversary ask for any single node of any member's tree, as well as for the
  seed of any atom. A node counts as opening every atom of that tree whose path is not
  separated from the node's: the atoms below it, and an atom at or above it. So a corruption is
  one node query for each node the member holds, the oracle refuses exactly when the atoms the
  member can still derive, with what is already open, would satisfy the formula, and an atom
  whose path the member erased earlier is not opened by corrupting it. Atoms outside every
  tree (\<open>own a = None\<close>) have independent fresh seeds.

  Stage 0 is given the seeds of the opened set and the masters of the trees all of whose atoms
  are in the opened set (members corrupted before the keys exist).

  The punctured view of an atom of tree i is the nodes beside its path, with every other
  master. Every other seed, the initial leak and every node whose path is separated from the
  atom's are computed from it (\<open>off_path\<close> of theory Tickets). The advantage against the view
  is bounded by \<open>puncture_forward_secure\<close> for the spine to the atom's path: one advantage
  against the tree generator per bit of the path and one against the seed expansion.
\<close>

datatype 'a gq = QSeed 'a | QNode nat "bool list"

text \<open>The cuts beside a spine in the order of \<open>punct\<close> (root first), from their order in the
  tree (left to right).\<close>

primrec unsp :: "bool list \<Rightarrow> 's list \<Rightarrow> 's list" where
  "unsp [] xs = []"
| "unsp (b # bs) xs = (if b then hd xs # unsp bs (tl xs) else last xs # unsp bs (butlast xs))"

context ggm
begin

lemma unsp_spine: "unsp p (lefts (ev (spine p (Tip a)) s)) = punct s p"
  by (induction p arbitrary: s) (simp_all add: child_def)

end

locale secrecy_adaptive_ggm =
  secrecy_rom pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue rkeys
    header digest "\<lambda>(_ :: 'k) (_ :: 'd) (_ :: nat list) (x :: 'm \<Rightarrow> 'f). x" aead_enc bk_gen valid_msgs +
  T: ggm node_gen G seed_gen E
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
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> ('m::finite \<Rightarrow> 'f)) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and E :: "'a \<Rightarrow> 's \<Rightarrow> 'seed"
  +
  fixes M :: nat
    and own :: "'a \<Rightarrow> nat option"
    and path :: "'a \<Rightarrow> bool list"
    and rest :: "'a list"
  assumes own_lt: "own a = Some i \<Longrightarrow> i < M"
    and apart: "own a = Some i \<Longrightarrow> own a' = Some i \<Longrightarrow> a' \<noteq> a \<Longrightarrow> diverge (path a) (path a')"
    and rest_iff: "a \<in> set atoms \<Longrightarrow> own a = None \<Longrightarrow> a \<in> set rest"
    and lossless_node_gen: "lossless_spmf node_gen"
begin

text \<open>M trees. Atom a belongs to tree \<open>own a\<close> at \<open>path a\<close>; two atoms of one tree have
  separated paths (in the code every tag has a path of the same length, and the tickets of a
  tag hang below it at one depth). The key state is the masters and the fresh seeds.\<close>

abbreviation MS :: "(nat \<Rightarrow> 's) spmf" where "MS \<equiv> sampf (\<lambda>_. node_gen) [0..<M]"
abbreviation FS0 :: "('a \<Rightarrow> 'seed) spmf" where "FS0 \<equiv> sampf (\<lambda>_. seed_gen) rest"

definition gkst :: "((nat \<Rightarrow> 's) \<times> ('a \<Rightarrow> 'seed)) spmf" where
  "gkst = bind_spmf MS (\<lambda>ms. bind_spmf FS0 (\<lambda>fs. return_spmf (ms, fs)))"

definition gsd :: "(nat \<Rightarrow> 's) \<times> ('a \<Rightarrow> 'seed) \<Rightarrow> 'a \<Rightarrow> 'seed" where
  "gsd k a = (case own a of None \<Rightarrow> snd k a | Some i \<Rightarrow> E a (T.node (fst k i) (path a)))"

definition cor :: "nat set" where "cor = {i. \<forall>a. own a = Some i \<longrightarrow> a \<in> opened}"

definition glk :: "(nat \<Rightarrow> 's) \<times> ('a \<Rightarrow> 'seed) \<Rightarrow> ('a \<Rightarrow> 'seed option) \<times> (nat \<Rightarrow> 's option)" where
  "glk k = (osd (gsd k), (\<lambda>i. if i \<in> cor then Some (fst k i) else None))"

definition gcov :: "'a gq \<Rightarrow> 'a set" where
  "gcov q = (case q of QSeed a \<Rightarrow> {a} | QNode i p \<Rightarrow> {a. own a = Some i \<and> \<not> diverge (path a) p})"

definition grv :: "(nat \<Rightarrow> 's) \<times> ('a \<Rightarrow> 'seed) \<Rightarrow> 'a gq \<Rightarrow> 'seed + 's" where
  "grv k q = (case q of QSeed a \<Rightarrow> Inl (gsd k a) | QNode i p \<Rightarrow> Inr (T.node (fst k i) p))"

text \<open>The punctured view of atom a: the nodes beside its path, every other master, the fresh
  seeds (without its own, if it is a fresh one).\<close>

definition gpv :: "'a \<Rightarrow> (nat \<Rightarrow> 's) \<times> ('a \<Rightarrow> 'seed) \<Rightarrow> 's list \<times> (nat \<Rightarrow> 's) \<times> ('a \<Rightarrow> 'seed)" where
  "gpv a k = (case own a of None \<Rightarrow> ([], fst k, (snd k)(a := undefined))
     | Some i \<Rightarrow> (T.punct (fst k i) (path a), (fst k)(i := undefined), snd k))"

text \<open>Node p of tree j, from the punctured view of a.\<close>

definition gnd :: "'a \<Rightarrow> 's list \<times> (nat \<Rightarrow> 's) \<times> ('a \<Rightarrow> 'seed) \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> 's" where
  "gnd a v j p = (if own a = Some j then T.descend_off (path a) (fst v) p else T.node (fst (snd v) j) p)"

definition gsdp :: "'a \<Rightarrow> 's list \<times> (nat \<Rightarrow> 's) \<times> ('a \<Rightarrow> 'seed) \<Rightarrow> 'a \<Rightarrow> 'seed" where
  "gsdp a v a' = (case own a' of None \<Rightarrow> snd (snd v) a' | Some j \<Rightarrow> E a' (gnd a v j (path a')))"

definition glkp where
  "glkp a v = (osd (gsdp a v), (\<lambda>i. if i \<in> cor then Some (fst (snd v) i) else None))"

definition grvp :: "'a \<Rightarrow> 's list \<times> (nat \<Rightarrow> 's) \<times> ('a \<Rightarrow> 'seed) \<Rightarrow> 'a gq \<Rightarrow> 'seed + 's" where
  "grvp a v q = (case q of QSeed a' \<Rightarrow> Inl (gsdp a v a') | QNode j p \<Rightarrow> Inr (gnd a v j p))"

definition gpvi :: "'a \<Rightarrow> ('s list \<times> (nat \<Rightarrow> 's) \<times> ('a \<Rightarrow> 'seed)) spmf" where
  "gpvi a = (case own a of
       None \<Rightarrow> bind_spmf MS (\<lambda>ms. bind_spmf FS0 (\<lambda>fs. return_spmf ([], ms, fs(a := undefined))))
     | Some i \<Rightarrow> bind_spmf (T.auxI (spine (path a) (Tip a))) (\<lambda>aux. bind_spmf MS (\<lambda>ms. bind_spmf FS0 (\<lambda>fs.
         return_spmf (unsp (path a) aux, ms(i := undefined), fs)))))"

lemma gnd_node:
  assumes "own a = Some j \<Longrightarrow> diverge (path a) p"
  shows "gnd a (gpv a k) j p = T.node (fst k j) p"
proof (cases "own a")
  case None
  then show ?thesis by (simp add: gnd_def gpv_def)
next
  case (Some i)
  show ?thesis
  proof (cases "i = j")
    case True
    then show ?thesis using Some assms by (simp add: gnd_def gpv_def T.off_path)
  next
    case False
    then show ?thesis using Some by (simp add: gnd_def gpv_def)
  qed
qed

lemma gsdp_sd:
  assumes "a' \<noteq> a"
  shows "gsdp a (gpv a k) a' = gsd k a'"
proof (cases "own a'")
  case None
  then show ?thesis using assms by (simp add: gsdp_def gsd_def gpv_def split: option.split)
next
  case (Some j)
  have "gnd a (gpv a k) j (path a') = T.node (fst k j) (path a')"
    by (rule gnd_node) (erule apart[OF _ Some assms])
  then show ?thesis using Some by (simp add: gsdp_def gsd_def)
qed

lemma not_cor: "a \<notin> opened \<Longrightarrow> own a = Some i \<Longrightarrow> i \<notin> cor"
  by (auto simp add: cor_def)

lemma g_pv_lk:
  assumes ao: "a \<notin> opened"
  shows "glk k = glkp a (gpv a k)"
proof -
  have ne: "a' \<noteq> a" if "a' \<in> opened" for a' using that ao by auto
  have os: "osd (gsdp a (gpv a k)) = osd (gsd k)"
    by (auto simp add: osd_def fun_eq_iff gsdp_sd ne)
  have ms: "fst (snd (gpv a k)) i = fst k i" if "i \<in> cor" for i
    using that not_cor[OF ao] by (auto simp add: gpv_def split: option.split)
  show ?thesis by (simp add: glk_def glkp_def os ms cong: if_cong)
qed

lemma g_pv_rv:
  assumes "a \<notin> gcov q"
  shows "grv k q = grvp a (gpv a k) q"
proof (cases q)
  case (QSeed a')
  then show ?thesis using assms by (simp add: grv_def grvp_def gcov_def gsdp_sd)
next
  case (QNode j p)
  have "gnd a (gpv a k) j p = T.node (fst k j) p"
    by (rule gnd_node) (use assms QNode in \<open>simp add: gcov_def\<close>)
  then show ?thesis using QNode by (simp add: grv_def grvp_def)
qed

sublocale A: secrecy_adaptive pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue rkeys
    header digest aead_enc bk_gen valid_msgs gkst gsd glk gcov grv gpv gpvi gsdp glkp grvp
proof unfold_locales
  show "gsd k a' = gsdp a (gpv a k) a'" if "a \<notin> opened" "a' \<noteq> a" for a a' k
    using gsdp_sd[OF that(2)] by simp
  show "glk k = glkp a (gpv a k)" if "a \<notin> opened" for a k using that by (rule g_pv_lk)
  show "grv k q = grvp a (gpv a k) q" if "a \<notin> opened" "a \<notin> gcov q" for a q k
    using that(2) by (rule g_pv_rv)
qed

text \<open>The tree's term for atom a and a test D of its punctured view: nothing for a fresh seed;
  for a seed from tree i, the bound of the spine to the atom's path.\<close>

definition gterm :: "'a \<Rightarrow> ('s list \<times> (nat \<Rightarrow> 's) \<times> ('a \<Rightarrow> 'seed) \<Rightarrow> 'seed \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "gterm a D = (case own a of None \<Rightarrow> 0
     | Some i \<Rightarrow> T.gb (spine (path a) (Tip a)) (\<lambda>zs. bind_spmf MS (\<lambda>ms. bind_spmf FS0 (\<lambda>fs.
         D (unsp (path a) (lefts zs), ms(i := undefined), fs) (sdu zs (\<lambda>_. undefined) a)))))"

lemma punc_tree:
  assumes aa: "a \<in> set atoms"
  shows "A.punc_adv a D \<le> gterm a D"
proof (cases "own a")
  case None
  have ar: "a \<in> set rest" by (rule rest_iff[OF aa None])
  have "bind_spmf gkst (\<lambda>k. D (gpv a k) (gsd k a))
      = bind_spmf MS (\<lambda>ms. bind_spmf FS0 (\<lambda>fs. D ([], ms, fs(a := undefined)) (fs a)))"
    by (simp add: gkst_def gpv_def gsd_def None bind_spmf_assoc)
  also have "\<dots> = bind_spmf MS (\<lambda>ms. bind_spmf seed_gen (\<lambda>y. bind_spmf FS0 (\<lambda>fs. D ([], ms, fs(a := undefined)) y)))"
  proof (rule bind_spmf_cong[OF refl])
    fix ms
    show "bind_spmf FS0 (\<lambda>fs. D ([], ms, fs(a := undefined)) (fs a))
        = bind_spmf seed_gen (\<lambda>y. bind_spmf FS0 (\<lambda>fs. D ([], ms, fs(a := undefined)) y))"
      using sampf_update_bind[where f="\<lambda>_. seed_gen" and j=a and xs=rest and G="\<lambda>fs. D ([], ms, fs(a := undefined)) (fs a)"] ar
      by (simp add: lossless_seed_gen)
  qed
  also have "\<dots> = bind_spmf MS (\<lambda>ms. bind_spmf FS0 (\<lambda>fs. bind_spmf seed_gen (\<lambda>y. D ([], ms, fs(a := undefined)) y)))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (gpvi a) (\<lambda>v. bind_spmf seed_gen (\<lambda>\<sigma>. D v \<sigma>))"
    by (simp add: gpvi_def None bind_spmf_assoc)
  finally have "A.punc_adv a D = 0" by (simp add: A.punc_adv_def)
  then show ?thesis by (simp add: gterm_def None)
next
  case (Some i)
  let ?p = "path a"
  define C where "C aux sd = bind_spmf MS (\<lambda>ms. bind_spmf FS0 (\<lambda>fs. D (unsp ?p aux, ms(i := undefined), fs) (sd a)))"
    for aux :: "'s list" and sd :: "'a \<Rightarrow> 'seed"
  have "bind_spmf gkst (\<lambda>k. D (gpv a k) (gsd k a))
      = bind_spmf MS (\<lambda>ms. bind_spmf FS0 (\<lambda>fs. D (T.punct (ms i) ?p, ms(i := undefined), fs) (E a (T.node (ms i) ?p))))"
    by (simp add: gkst_def gpv_def gsd_def Some bind_spmf_assoc)
  also have "\<dots> = bind_spmf node_gen (\<lambda>s. bind_spmf MS (\<lambda>ms. bind_spmf FS0 (\<lambda>fs.
        D (T.punct s ?p, ms(i := undefined), fs) (E a (T.node s ?p)))))"
    using sampf_update_bind[where f="\<lambda>_. node_gen" and j=i and xs="[0..<M]"
        and G="\<lambda>ms. bind_spmf FS0 (\<lambda>fs. D (T.punct (ms i) ?p, ms(i := undefined), fs) (E a (T.node (ms i) ?p)))"] own_lt[OF Some]
    by (simp add: lossless_node_gen)
  also have "\<dots> = bind_spmf node_gen (\<lambda>s. C (lefts (T.ev (spine ?p (Tip a)) s)) (sdu (T.ev (Tip a) (T.node s ?p)) (\<lambda>_. undefined)))"
    by (simp add: C_def T.unsp_spine)
  finally have real: "bind_spmf gkst (\<lambda>k. D (gpv a k) (gsd k a))
      = bind_spmf node_gen (\<lambda>s. C (lefts (T.ev (spine ?p (Tip a)) s)) (sdu (T.ev (Tip a) (T.node s ?p)) (\<lambda>_. undefined)))" .
  have "bind_spmf (gpvi a) (\<lambda>v. bind_spmf seed_gen (\<lambda>\<sigma>. D v \<sigma>))
      = bind_spmf (T.auxI (spine ?p (Tip a))) (\<lambda>aux. bind_spmf MS (\<lambda>ms. bind_spmf FS0 (\<lambda>fs. bind_spmf seed_gen (\<lambda>\<sigma>.
          D (unsp ?p aux, ms(i := undefined), fs) \<sigma>))))"
    by (simp add: gpvi_def Some bind_spmf_assoc)
  also have "\<dots> = bind_spmf (T.auxI (spine ?p (Tip a))) (\<lambda>aux. bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf MS (\<lambda>ms. bind_spmf FS0 (\<lambda>fs.
          D (unsp ?p aux, ms(i := undefined), fs) \<sigma>))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_rot3)
  also have "\<dots> = bind_spmf (T.auxI (spine ?p (Tip a))) (\<lambda>aux. bind_spmf (sampa (\<lambda>_. seed_gen) (tips (Tip a)) (\<lambda>_. undefined)) (\<lambda>sd. C aux sd))"
    by (simp add: C_def bind_spmf_assoc)
  finally have ideal: "bind_spmf (gpvi a) (\<lambda>v. bind_spmf seed_gen (\<lambda>\<sigma>. D v \<sigma>))
      = bind_spmf (T.auxI (spine ?p (Tip a))) (\<lambda>aux. bind_spmf (sampa (\<lambda>_. seed_gen) (tips (Tip a)) (\<lambda>_. undefined)) (\<lambda>sd. C aux sd))" .
  have "A.punc_adv a D \<le> T.gb (spine ?p (Tip a)) (\<lambda>zs. C (lefts zs) (sdu zs (\<lambda>_. undefined)))"
    unfolding A.punc_adv_def real ideal by (rule T.puncture_forward_secure)
  then show ?thesis by (simp add: gterm_def Some C_def)
qed

text \<open>The term of leaf i with seeds from the trees.\<close>

definition gleaf where
  "gleaf q \<delta> i \<A>0 \<A>1 = (if hon (ls ! i) then
     K.cpa_adv (A.cpa_redA (ls ! i) True \<A>0 \<A>1) + K.cpa_adv (A.cpa_redA (ls ! i) False \<A>0 \<A>1) + 2 * (real q * \<delta>)
     + gterm (atom_at formula (ls ! i)) (A.DL (ls ! i) True \<A>0 \<A>1)
     + gterm (atom_at formula (ls ! i)) (A.DL (ls ! i) False \<A>0 \<A>1) else 0)"

text \<open>
  Secrecy against late corruption with tree-derived seeds and corruption of members' states.
  The bound of \<open>adaptive_secrecy\<close>, with the advantage against each leaf's punctured view
  replaced by the tree's bound for the path of the leaf's atom: for each leaf outside the
  initial opened set, two IND-CPA advantages, twice (qp0 + qp1)\<open>\<delta>\<close>, and for each challenge bit
  one advantage against the tree generator per bit of the atom's path and one against the
  seed expansion. The position is fixed per reduction, so no guess of the punctured position
  is paid for.
\<close>

theorem adaptive_secrecy_ggm:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_der (\<A>0 P os) qd0"
    and d1: "\<And>st ct. interaction_bounded_by' is_der (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_pad (\<A>0 P os) qp0"
    and p1: "\<And>st ct. interaction_bounded_by' is_pad (\<A>1 st ct) qp1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "A.adaptive_adv \<A>0 \<A>1
     \<le> (\<Sum>i<length ls. gleaf (qp0 + qp1) \<delta> i \<A>0 \<A>1)
       + 2 * (real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f))
       + aead_adv (A.aead_redA1 \<A>0) (A.aead_redA2 \<A>1)"
proof -
  have "A.aleafc (qp0 + qp1) \<delta> i \<A>0 \<A>1 \<le> gleaf (qp0 + qp1) \<delta> i \<A>0 \<A>1" if "i < length ls" for i
  proof -
    have aa: "atom_at formula (ls ! i) \<in> set atoms" using that by (intro atoms_cover) simp
    show ?thesis using punc_tree[OF aa, of "A.DL (ls ! i) True \<A>0 \<A>1"] punc_tree[OF aa, of "A.DL (ls ! i) False \<A>0 \<A>1"]
      by (simp add: A.aleafc_def gleaf_def)
  qed
  then have "(\<Sum>i<length ls. A.aleafc (qp0 + qp1) \<delta> i \<A>0 \<A>1) \<le> (\<Sum>i<length ls. gleaf (qp0 + qp1) \<delta> i \<A>0 \<A>1)"
    by (intro sum_mono) simp
  moreover have "A.adaptive_adv \<A>0 \<A>1
     \<le> (\<Sum>i<length ls. A.aleafc (qp0 + qp1) \<delta> i \<A>0 \<A>1)
       + 2 * (real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f))
       + aead_adv (A.aead_redA1 \<A>0) (A.aead_redA2 \<A>1)"
    by (rule A.adaptive_secrecy) (rule ll d0 d1 p0 p1 \<delta>)+
  ultimately show ?thesis by linarith
qed

end

section \<open>Keys that carry a hash of the seed\<close>

text \<open>
  The code publishes with every key a hash of its seed. The KEM of the theorems above is
  abstract, so they hold for the KEM whose public key is the pair of the encapsulation key and
  \<open>lf\<close> of the seed, for any function \<open>lf\<close> (the labelled KEM of theory Tickets): rogue keys,
  the header and the adversary's view then all carry the labels. By \<open>labelled_cpa\<close> each
  IND-CPA advantage of that KEM is the plain KEM's, for an adversary that draws the label
  itself, plus two advantages in telling the label of a fresh seed from an independent label
  given the encapsulation key. Nothing here bounds those two; with \<open>lf\<close> a random oracle the
  adversary can also query, that needs the game to carry the hash oracle, which this theory
  does not do.
\<close>

locale secrecy_adaptive_lab =
  LA: secrecy_adaptive_ggm pt N seed_gen "\<lambda>\<sigma>. ((fst (kem_keygen \<sigma>), lf \<sigma>), snd (kem_keygen \<sigma>))" coin_gen
    "\<lambda>y c. encaps_det (fst y) c" decaps kem_key_gen formula atoms opened rogue rkeys header digest aead_enc bk_gen valid_msgs
    node_gen G E M own path rest
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and lf :: "'seed \<Rightarrow> 'l"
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
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> ('m::finite \<Rightarrow> 'f)) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and E :: "'a \<Rightarrow> 's \<Rightarrow> 'seed"
    and M :: nat
    and own :: "'a \<Rightarrow> nat option"
    and path :: "'a \<Rightarrow> bool list"
    and rest :: "'a list"
  +
  fixes lab_gen :: "'l spmf"
begin

sublocale LK: labelled_kem seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen lf lab_gen .

text \<open>The plain-KEM cost of one reduction against the labelled KEM.\<close>

definition lcost where
  "lcost R = LK.cpa_adv (LK.unlab R) + LK.lh_adv (LK.lh_red True R) + LK.lh_adv (LK.lh_red False R)"

definition lleaf where
  "lleaf q \<delta> i \<A>0 \<A>1 = (if LA.hon (leaf_paths formula ! i) then
     lcost (LA.A.cpa_redA (leaf_paths formula ! i) True \<A>0 \<A>1) + lcost (LA.A.cpa_redA (leaf_paths formula ! i) False \<A>0 \<A>1)
     + 2 * (real q * \<delta>)
     + LA.gterm (atom_at formula (leaf_paths formula ! i)) (LA.A.DL (leaf_paths formula ! i) True \<A>0 \<A>1)
     + LA.gterm (atom_at formula (leaf_paths formula ! i)) (LA.A.DL (leaf_paths formula ! i) False \<A>0 \<A>1) else 0)"

theorem adaptive_secrecy_labelled:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_der (\<A>0 P os) qd0"
    and d1: "\<And>st ct. interaction_bounded_by' is_der (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_pad (\<A>0 P os) qp0"
    and p1: "\<And>st ct. interaction_bounded_by' is_pad (\<A>1 st ct) qp1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "LA.A.adaptive_adv \<A>0 \<A>1
     \<le> (\<Sum>i<length (leaf_paths formula). lleaf (qp0 + qp1) \<delta> i \<A>0 \<A>1)
       + 2 * (real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f))
       + LA.aead_adv (LA.A.aead_redA1 \<A>0) (LA.A.aead_redA2 \<A>1)"
proof -
  have "LA.gleaf (qp0 + qp1) \<delta> i \<A>0 \<A>1 \<le> lleaf (qp0 + qp1) \<delta> i \<A>0 \<A>1" for i
    using LK.labelled_cpa[of "LA.A.cpa_redA (leaf_paths formula ! i) True \<A>0 \<A>1"]
      LK.labelled_cpa[of "LA.A.cpa_redA (leaf_paths formula ! i) False \<A>0 \<A>1"]
    by (simp add: LA.gleaf_def lleaf_def lcost_def)
  then have "(\<Sum>i<length (leaf_paths formula). LA.gleaf (qp0 + qp1) \<delta> i \<A>0 \<A>1)
      \<le> (\<Sum>i<length (leaf_paths formula). lleaf (qp0 + qp1) \<delta> i \<A>0 \<A>1)"
    by (intro sum_mono)
  moreover have "LA.A.adaptive_adv \<A>0 \<A>1
     \<le> (\<Sum>i<length (leaf_paths formula). LA.gleaf (qp0 + qp1) \<delta> i \<A>0 \<A>1)
       + 2 * (real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f))
       + LA.aead_adv (LA.A.aead_redA1 \<A>0) (LA.A.aead_redA2 \<A>1)"
    by (rule LA.adaptive_secrecy_ggm) (rule ll d0 d1 p0 p1 \<delta>)+
  ultimately show ?thesis by linarith
qed

end

end
