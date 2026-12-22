theory Tickets_Late_Named
  imports Secrecy_Adaptive_Hash_Policy Tickets_Late
begin

text \<open>
  A ticketed lane under late corruption with the challenge ticket named by the adversary
  (pqtr-sched src/tickets.rs, src/master.rs).

  Theory Tickets_Late fixes the ticket before the keys exist. Here the key material holds every
  ticket of the tag: honest member i (0, ..., M - 1) has one master, and its seed for ticket j
  is the expansion of the node at \<open>pl @ ot @ bitsof bits j\<close> of its tree; the members in \<open>cmems\<close>
  are corrupted from the start and register keys of their own for every ticket. The policy of
  ticket j has the atom \<open>tat i j\<close> where \<open>pol\<close> has member i. Stage 0 of the adversary gets the
  labelled key (encapsulation key and seed leaf) of every ticket of every honest member,
  queries the seed hash, the derivation and pad oracles and the nodes that cover no key, and
  names the ticket with the context and the messages. The challenge is sealed to that ticket's
  policy. Stage 1 then asks for any node of any honest member's tree; a node is refused only if
  the members whose ticket-j key it covers, with those corrupted so far, satisfy \<open>pol\<close>.

  This is locale \<open>secrecy_adaptive_hash_pol\<close> (theory Secrecy_Adaptive_Hash_Policy) for the
  family of the tickets' policies, which have one shape, over the tree key material of locale
  \<open>secrecy_adaptive_ggm\<close>. The runs are partitioned by the ticket named (\<open>hp_split\<close>), and the
  term of ticket j is bounded by \<open>adaptive_hash_secrecy_ggm\<close> for that ticket's policy.
\<close>

lemma sat_map_vimage: "sat A (map_formula f F) = sat {x. f x \<in> A} F"
proof (induction F)
  case (Atom a)
  show ?case by simp
next
  case (Gate k fs)
  have "filter (\<lambda>i. sat A (map (map_formula f) fs ! i)) [0..<length fs]
      = filter (\<lambda>i. sat {x. f x \<in> A} (fs ! i)) [0..<length fs]"
    by (rule filter_cong[OF refl]) (simp add: Gate.IH)
  then show ?case by (simp add: sat_Gate)
qed

lemma diverge_same [simp]: "\<not> diverge p p"
  by (induction p) simp_all

locale ticket_late_named =
  FS: formula_sharing pt N + T: ggm node_gen G "pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))" E
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and d_gen :: "'dd::finite spmf"
    and E :: "'a \<Rightarrow> 's \<Rightarrow> 'dd \<times> 'z::finite"
  +
  fixes ekf :: "'dd \<Rightarrow> 'ek"
    and skf :: "'dd \<times> 'z \<Rightarrow> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'ek \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and pol :: "nat formula"
    and M :: nat
    and cmems :: "nat list"
    and tat :: "nat \<Rightarrow> nat \<Rightarrow> 'a"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'ek \<times> 'l::finite"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'ek \<times> 'l) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> ('m::finite \<Rightarrow> 'f)) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and pl :: "bool list"
    and ot :: "bool list"
    and bits :: nat
    and tix :: "nat \<Rightarrow> 'tw::finite"
  assumes wf_pol: "FS.wf pol"
    and unauth: "\<not> sat (set cmems) pol"
    and pol_members: "l \<in> set (leaf_paths pol) \<Longrightarrow> atom_at pol l \<in> set [0..<M] \<union> set cmems"
    and tat_inj2: "inj (\<lambda>x. tat (fst x) (snd x))"
    and ll_node: "lossless_spmf node_gen"
    and ll_d: "lossless_spmf d_gen"
    and ll_coin: "lossless_spmf coin_gen"
    and ll_key: "lossless_spmf kem_key_gen"
    and ll_bk: "lossless_spmf bk_gen"
begin

text \<open>The policy of ticket j (of ticket 0 for an index outside the tag: such an index is a
  loss in the game), every atom, the corrupted members' atoms.\<close>

definition fmc :: "nat \<Rightarrow> 'a formula" where
  "fmc j = map_formula (\<lambda>i. tat i (if j < 2 ^ bits then j else 0)) pol"

definition rst :: "'a list" where
  "rst = concat (map (\<lambda>j. map (\<lambda>i. tat i j) cmems) [0..<2 ^ bits])"

definition ats :: "'a list" where
  "ats = concat (map (\<lambda>j. map (\<lambda>i. tat i j) [0..<M]) [0..<2 ^ bits]) @ rst"

definition opn :: "'a set" where "opn = set rst"

text \<open>The member and the ticket of an atom; the tree an atom lives in, its path, its tweak.\<close>

definition tinv :: "'a \<Rightarrow> nat \<times> nat" where
  "tinv a = the_inv (\<lambda>x. tat (fst x) (snd x)) a"

definition own :: "'a \<Rightarrow> nat option" where
  "own a = (if (\<exists>i j. i < M \<and> j < 2 ^ bits \<and> a = tat i j) then Some (fst (tinv a)) else None)"

definition apath :: "'a \<Rightarrow> bool list" where
  "apath a = pl @ ot @ bitsof bits (snd (tinv a))"

definition twa :: "'a \<Rightarrow> 'tw" where
  "twa a = tix (snd (tinv a))"

lemma tinv_tat [simp]: "tinv (tat i j) = (i, j)"
  using the_inv_f_f[OF tat_inj2, of "(i, j)"] by (simp add: tinv_def)

lemma tat_eq [simp]: "tat i j = tat i' j' \<longleftrightarrow> i = i' \<and> j = j'"
  using injD[OF tat_inj2, of "(i, j)" "(i', j')"] by auto

lemma set_rst: "set rst = {tat i j | i j. i \<in> set cmems \<and> j < 2 ^ bits}"
  by (auto simp add: rst_def)

lemma set_ats: "set ats = {tat i j | i j. (i < M \<or> i \<in> set cmems) \<and> j < 2 ^ bits}"
  by (auto simp add: ats_def set_rst)

lemma ll_seed: "lossless_spmf (pair_spmf d_gen (spmf_of_set (UNIV :: 'z set)))"
  by (simp add: pair_spmf_alt_def ll_d)

lemma own_tat: "i < M \<Longrightarrow> j < 2 ^ bits \<Longrightarrow> own (tat i j) = Some i"
  by (auto simp add: own_def)

lemma own_eq: "own a = Some i \<Longrightarrow> \<exists>j. j < 2 ^ bits \<and> a = tat i j \<and> i < M"
  by (auto simp add: own_def split: if_split_asm)

lemma ln_own_lt: "own a = Some i \<Longrightarrow> i < M"
  using own_eq by blast

lemma div_bits:
  assumes "j < 2 ^ bits" "j' < 2 ^ bits"
  shows "diverge (bitsof bits j) (bitsof bits j') \<longleftrightarrow> j \<noteq> j'"
proof (cases "j = j'")
  case True
  then show ?thesis by simp
next
  case False
  then have "bitsof bits j' \<noteq> bitsof bits j" using bitsof_inj[OF assms(2) assms(1)] by blast
  then have "diverge (bitsof bits j) (bitsof bits j')" by (intro diverge_neq) simp_all
  then show ?thesis using False by simp
qed

lemma ln_apart:
  assumes "own a = Some i" "own a' = Some i" "a' \<noteq> a"
  shows "diverge (apath a) (apath a')"
proof -
  from own_eq[OF assms(1)] obtain j where j: "j < 2 ^ bits" "a = tat i j" by blast
  from own_eq[OF assms(2)] obtain j' where j': "j' < 2 ^ bits" "a' = tat i j'" by blast
  have "j' \<noteq> j" using assms(3) j(2) j'(2) by auto
  then show ?thesis unfolding j(2) j'(2) apath_def by (auto simp add: div_bits[OF j(1) j'(1)])
qed

lemma ln_rest: "a \<in> set ats \<Longrightarrow> own a = None \<Longrightarrow> a \<in> set rst"
  by (auto simp add: set_ats set_rst own_def split: if_split_asm)

lemma ln_wf: "FS.wf (fmc j)"
  by (simp add: fmc_def FS.wf_map_formula wf_pol)

lemma sat_ticket: "j < 2 ^ bits \<Longrightarrow> sat A (fmc j) = sat {i. tat i j \<in> A} pol"
  by (simp add: fmc_def sat_map_vimage)

lemma ln_unsat: "\<not> sat opn (fmc j)"
proof -
  define jj where "jj = (if j < 2 ^ bits then j else 0)"
  have jj: "jj < 2 ^ bits" by (simp add: jj_def)
  have "{i. tat i jj \<in> opn} = set cmems" using jj by (auto simp add: opn_def set_rst)
  then show ?thesis unfolding fmc_def jj_def[symmetric] by (simp add: sat_map_vimage unauth)
qed

lemma ln_cover: "l \<in> set (leaf_paths (fmc j)) \<Longrightarrow> atom_at (fmc j) l \<in> set ats"
proof -
  assume "l \<in> set (leaf_paths (fmc j))"
  then have l: "l \<in> set (leaf_paths pol)" by (simp add: fmc_def leaf_paths_map_formula)
  then have "atom_at (fmc j) l = tat (atom_at pol l) (if j < 2 ^ bits then j else 0)"
    by (simp add: fmc_def atom_at_map_formula)
  then show ?thesis using pol_members[OF l] by (auto simp add: set_ats)
qed

end

text \<open>The tree key material with the policy of ticket 0, and with the policy of every ticket.\<close>

sublocale ticket_late_named \<subseteq> L0: secrecy_adaptive_hash_ggm pt N d_gen ekf skf coin_gen encaps_det decaps kem_key_gen
    "fmc 0" ats opn opn rkeys header digest aead_enc bk_gen valid_msgs node_gen G E
    M own apath rst twa
  by unfold_locales
    (intro ln_wf ln_unsat ln_cover ln_own_lt ln_apart ln_rest | assumption
      | simp add: ll_seed ll_coin ll_key ll_bk ll_node)+

sublocale ticket_late_named \<subseteq> LJ: secrecy_adaptive_hash_ggm pt N d_gen ekf skf coin_gen encaps_det decaps kem_key_gen
    "fmc j" ats opn opn rkeys header digest aead_enc bk_gen valid_msgs node_gen G E
    M own apath rst twa
  for j
  by unfold_locales
    (intro ln_wf ln_unsat ln_cover ln_own_lt ln_apart ln_rest | assumption
      | simp add: ll_seed ll_coin ll_key ll_bk ll_node)+

text \<open>The family of the tickets' policies over that material.\<close>

sublocale ticket_late_named \<subseteq> PL: secrecy_adaptive_hash_pol pt N d_gen ekf skf coin_gen encaps_det decaps kem_key_gen
    fmc ats opn opn rkeys header digest aead_enc bk_gen valid_msgs
    L0.GG.gkst L0.GG.gsd L0.GG.glk L0.GG.gcov L0.GG.grv L0.GG.gpv L0.GG.gpvi L0.GG.gsdp L0.GG.glkp L0.GG.grvp twa
    "2 ^ bits"
  by (rule secrecy_adaptive_hash_pol.intro, rule L0.H.secrecy_adaptive_hash_axioms, unfold_locales)
    (intro ln_wf ln_unsat ln_cover | assumption | simp add: fmc_def leaf_paths_map_formula rcoef_map_formula)+

context ticket_late_named
begin

section \<open>What a node query covers, and when it is refused\<close>

lemma cov_node: "L0.GG.gcov (QNode i p) = {tat i j | j. i < M \<and> j < 2 ^ bits \<and> \<not> diverge (pl @ ot @ bitsof bits j) p}"
proof -
  have g: "L0.GG.gcov (QNode i p) = {a. own a = Some i \<and> \<not> diverge (apath a) p}"
    by (simp add: L0.GG.gcov_def)
  show ?thesis unfolding g by (auto dest!: own_eq simp add: own_tat apath_def)
qed

text \<open>The master of an honest member covers its key of every ticket.\<close>

lemma cov_master: "i < M \<Longrightarrow> L0.GG.gcov (QNode i []) = {tat i j | j. j < 2 ^ bits}"
  by (auto simp add: cov_node)

text \<open>The leaf node of a ticket covers that ticket's key only.\<close>

lemma cov_ticket:
  assumes "i < M" "j < 2 ^ bits"
  shows "L0.GG.gcov (QNode i (pl @ ot @ bitsof bits j)) = {tat i j}"
  using assms by (auto simp add: cov_node div_bits)

text \<open>The nodes beside the lane's path and beside the outcome bits (the state a member keeps
  after it has punctured the lane, and the lane's other outcomes) cover nothing.\<close>

lemma cov_lane:
  assumes "k < length pl"
  shows "L0.GG.gcov (QNode i (take k pl @ [\<not> pl ! k])) = {}"
  using diverge_flip[OF assms] by (auto simp add: cov_node)

lemma cov_outcome:
  assumes "k < length ot"
  shows "L0.GG.gcov (QNode i (pl @ take k ot @ [\<not> ot ! k])) = {}"
  using diverge_flip[OF assms] by (auto simp add: cov_node)

text \<open>A release covers the keys of the tickets it includes, and of no other.\<close>

lemma cov_release:
  assumes "length oc = length ot" "c \<in> set (cover bits S)"
  shows "L0.GG.gcov (QNode i (pl @ oc @ c)) \<subseteq> {tat i j | j. j < 2 ^ bits \<and> oc = ot \<and> S j}"
proof -
  have "diverge (pl @ ot @ bitsof bits j) (pl @ oc @ c)" if j: "j < 2 ^ bits" and n: "\<not> (oc = ot \<and> S j)" for j
  proof (cases "oc = ot")
    case True
    then have "\<not> S j" using n by simp
    then show ?thesis using True cover_diverge[OF j _ assms(2)] by simp
  next
    case False
    have "diverge ot oc" by (rule diverge_neq) (use assms(1) False in auto)
    then have "diverge (ot @ bitsof bits j) (oc @ c)" by (rule diverge_appI)
    then show ?thesis by simp
  qed
  then show ?thesis unfolding cov_node by auto
qed

text \<open>The refusal rule in terms of members: a set of atoms satisfies the policy of ticket j iff
  the members whose ticket-j atoms it holds satisfy \<open>pol\<close>. The corrupted members' atoms and a
  node's cover, for the challenge ticket: the corrupted members and the node's member.\<close>

lemma refusal_members:
  assumes "j < 2 ^ bits"
  shows "sat (A \<union> L0.GG.gcov (QNode i p)) (fmc j)
     = sat ({i'. tat i' j \<in> A} \<union> (if i < M \<and> \<not> diverge (pl @ ot @ bitsof bits j) p then {i} else {})) pol"
proof -
  have "{i'. tat i' j \<in> A \<union> L0.GG.gcov (QNode i p)}
      = {i'. tat i' j \<in> A} \<union> (if i < M \<and> \<not> diverge (pl @ ot @ bitsof bits j) p then {i} else {})"
    using assms by (auto simp add: cov_node)
  then show ?thesis by (simp add: sat_ticket[OF assms])
qed

section \<open>The theorem\<close>

text \<open>
  \<open>PL.hpgame\<close> is the game: a body key, coins, the masters and a uniformly random hash
  function are drawn; stage 0 gets the labelled key of every atom (every ticket of every
  member) and the corrupted members' seeds, queries the hash, the derivation and pad oracles
  and the nodes that cover no atom outside the corrupted members' atoms, and names the ticket
  j, the context and two messages; the challenge is sealed to the policy of ticket j; stage 1
  queries the same oracles and any node, refused only if the atoms opened so far with those
  the node covers satisfy the policy of ticket j. A ticket outside the tag is a loss.

  The bound for ticket j is that of \<open>adaptive_hash_secrecy_ggm\<close> for the policy of ticket j over
  the key material of every ticket.
\<close>

definition lbound where
  "lbound j qp qd qh \<delta> \<A>0 \<A>1 =
     (\<Sum>i<length (leaf_paths (fmc j)). LJ.hgleaf j qp \<delta> i \<A>0 \<A>1)
     + 2 * (real qd / real CARD('m \<Rightarrow> 'f))
     + LJ.GG.aead_adv (LJ.H.P.aead_redA1 j (LJ.H.W0 \<A>0)) (LJ.H.P.aead_redA2 j (LJ.H.W1 \<A>1))
     + (\<Sum>i<length LJ.H.hs. LJ.hgterm j qh i \<A>0 \<A>1)"

lemmas late_named_split = PL.hp_split

theorem ticket_late_named_secrecy:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes l0: "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_hder (\<A>0 P os) qd0"
    and d1: "\<And>st ct. interaction_bounded_by' is_hder (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_hpad (\<A>0 P os) qp0"
    and p1: "\<And>st ct. interaction_bounded_by' is_hpad (\<A>1 st ct) qp1"
    and h0: "\<And>P os. interaction_bounded_by' is_hsh (\<A>0 P os) qh0"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "PL.hpadv \<A>0 \<A>1
     \<le> (\<Sum>j<2 ^ bits. lbound j (qp0 + qp1) (qd0 + qd1) (qh0 + qh1) \<delta> (PL.R0 j \<A>0) (PL.R1 \<A>1))"
proof -
  have "PL.hpadv \<A>0 \<A>1 = \<bar>\<Sum>j<2 ^ bits. (spmf (LJ.H.hgame j True (PL.R0 j \<A>0) (PL.R1 \<A>1)) True
      - spmf (LJ.H.hgame j False (PL.R0 j \<A>0) (PL.R1 \<A>1)) True)\<bar>"
    by (simp add: PL.hpadv_def PL.hp_split sum_subtractf)
  also have "\<dots> \<le> (\<Sum>j<2 ^ bits. \<bar>spmf (LJ.H.hgame j True (PL.R0 j \<A>0) (PL.R1 \<A>1)) True
      - spmf (LJ.H.hgame j False (PL.R0 j \<A>0) (PL.R1 \<A>1)) True\<bar>)"
    by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>j<2 ^ bits. lbound j (qp0 + qp1) (qd0 + qd1) (qh0 + qh1) \<delta> (PL.R0 j \<A>0) (PL.R1 \<A>1))"
  proof (rule sum_mono)
    fix j
    have "LJ.H.hadv j (PL.R0 j \<A>0) (PL.R1 \<A>1)
        \<le> lbound j (qp0 + qp1) (qd0 + qd1) (qh0 + qh1) \<delta> (PL.R0 j \<A>0) (PL.R1 \<A>1)"
      unfolding lbound_def
    proof (rule LJ.adaptive_hash_secrecy_ggm)
      show "lossless_gpv \<I>_full (PL.R0 j \<A>0 P os)" for P os by (simp add: PL.R0_def l0)
      show "lossless_gpv \<I>_full (PL.R1 \<A>1 st ct)" for st ct
        by (rule PL.R1_cases[where P="lossless_gpv \<I>_full"]) (simp_all add: l1)
      show "interaction_bounded_by' is_hder (PL.R0 j \<A>0 P os) qd0" for P os
        unfolding PL.R0_def by (rule interaction_bounded_by_map_gpv_id) (rule d0)
      show "interaction_bounded_by' is_hder (PL.R1 \<A>1 st ct) qd1" for st ct
        by (rule PL.R1_cases[where P="\<lambda>g. interaction_bounded_by' is_hder g qd1"]) (simp_all add: d1)
      show "interaction_bounded_by' is_hpad (PL.R0 j \<A>0 P os) qp0" for P os
        unfolding PL.R0_def by (rule interaction_bounded_by_map_gpv_id) (rule p0)
      show "interaction_bounded_by' is_hpad (PL.R1 \<A>1 st ct) qp1" for st ct
        by (rule PL.R1_cases[where P="\<lambda>g. interaction_bounded_by' is_hpad g qp1"]) (simp_all add: p1)
      show "interaction_bounded_by' is_hsh (PL.R0 j \<A>0 P os) qh0" for P os
        unfolding PL.R0_def by (rule interaction_bounded_by_map_gpv_id) (rule h0)
      show "interaction_bounded_by' is_hsh (PL.R1 \<A>1 st ct) qh1" for st ct
        by (rule PL.R1_cases[where P="\<lambda>g. interaction_bounded_by' is_hsh g qh1"]) (simp_all add: h1)
      show "spmf kem_key_gen k \<le> \<delta>" for k by (rule \<delta>)
    qed
    then show "\<bar>spmf (LJ.H.hgame j True (PL.R0 j \<A>0) (PL.R1 \<A>1)) True
        - spmf (LJ.H.hgame j False (PL.R0 j \<A>0) (PL.R1 \<A>1)) True\<bar>
        \<le> lbound j (qp0 + qp1) (qd0 + qd1) (qh0 + qh1) \<delta> (PL.R0 j \<A>0) (PL.R1 \<A>1)"
      by (simp add: LJ.H.hadv_def)
  qed
  finally show ?thesis .
qed

text \<open>The terms of \<open>lbound\<close> that are advantages against the trees: \<open>LJ.GG.gterm a\<close> is one
  advantage against the tree's generator per bit of the path to the atom a and one against the
  seed expansion (theory Secrecy_Adaptive_GGM).\<close>

end

end
