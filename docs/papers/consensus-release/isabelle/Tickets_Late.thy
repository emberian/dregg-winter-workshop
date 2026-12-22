theory Tickets_Late
  imports Secrecy_Adaptive_Hash_GGM Tickets_Adaptive
begin

text \<open>
  A ticketed lane under late corruption (pqtr-sched src/tickets.rs, src/master.rs), for one
  ticket jt of one tag, fixed before the keys exist.

  The honest members are 0, ..., M - 1, each with one master; the members in \<open>cmems\<close> are
  corrupted from the start and register keys of their own. The policy of ticket jt has the atom
  \<open>tat i jt\<close> where \<open>pol\<close> has member i; member i's seed for it is the expansion of the node at
  the ticket's path \<open>pl @ ot @ bitsof bits jt\<close> of its tree (lane path, outcome bits, ticket
  bits), and its public key carries the seed leaf, the hash of the ticket index and the seed.

  This is an instance of locale \<open>secrecy_adaptive_hash_ggm\<close>: one tree per honest member with
  one atom in it. In that game the adversary, before and after the challenge ciphertext, asks
  for any node of any honest member's tree, and queries the seed hash, the derivation oracle
  and the pad oracle. A node query is answered if the atoms it covers, with those opened so
  far, do not satisfy the policy. The lemmas below say what each thing the code shows is, as
  such a query:
  \<^item> every other ticket's leaf node (hence its seed, key and seed leaf: the table), the nodes
    beside the lane's path and beside the outcome bits (everything else the member publishes
    or keeps), and the release for any resolution that spares the ticket cover no atom, so
    they are answered at any time, before the ciphertext too;
  \<^item> the master of a member that has punctured nothing below the lane (a member corrupted
    before the lane is resolved) covers exactly that member's atom, so it is answered as long
    as the members corrupted so far, with this one, do not satisfy the policy;
  \<^item> after the member has punctured the lane it holds the nodes beside the lane's path, which
    cover nothing: corrupting it then is free.
  Theorem \<open>ticket_late_secrecy\<close> is \<open>adaptive_hash_secrecy_ggm\<close> for this instance.

  The ticket is a parameter. An adversary that names the ticket after it has seen the tables
  is covered by theory Tickets_Hash only with the corrupted members fixed in advance; the sum
  over tickets of the present statement is not written.
\<close>

lemma diverge_nil [simp]: "\<not> diverge q []"
  by (cases q) simp_all

lemma diverge_flip: "k < length p \<Longrightarrow> diverge (p @ r) (take k p @ [\<not> p ! k])"
proof (induction p arbitrary: k)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  show ?case
  proof (cases k)
    case 0
    then show ?thesis by simp
  next
    case (Suc k')
    then show ?thesis using Cons.IH[of k'] Cons.prems by simp
  qed
qed

locale ticket_late =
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
    and jt :: nat
    and tix :: "nat \<Rightarrow> 'tw::finite"
  assumes wf_pol: "FS.wf pol"
    and unauth: "\<not> sat (set cmems) pol"
    and pol_members: "l \<in> set (leaf_paths pol) \<Longrightarrow> atom_at pol l \<in> set [0..<M] \<union> set cmems"
    and tat_inj: "inj (\<lambda>i. tat i jt)"
    and jt_lt: "jt < 2 ^ bits"
    and ll_node: "lossless_spmf node_gen"
    and ll_d: "lossless_spmf d_gen"
    and ll_coin: "lossless_spmf coin_gen"
    and ll_key: "lossless_spmf kem_key_gen"
    and ll_bk: "lossless_spmf bk_gen"
begin

definition fm :: "'a formula" where "fm = map_formula (\<lambda>i. tat i jt) pol"
definition ats :: "'a list" where "ats = map (\<lambda>i. tat i jt) [0..<M] @ map (\<lambda>i. tat i jt) cmems"
definition opn :: "'a set" where "opn = (\<lambda>i. tat i jt) ` set cmems"
definition tpath :: "bool list" where "tpath = pl @ ot @ bitsof bits jt"

text \<open>The tree an atom lives in: member i's for its ticket-jt atom.\<close>

definition own :: "'a \<Rightarrow> nat option" where
  "own a = (if a \<in> (\<lambda>i. tat i jt) ` set [0..<M] then Some (the_inv (\<lambda>i. tat i jt) a) else None)"

lemma ll_seed: "lossless_spmf (pair_spmf d_gen (spmf_of_set (UNIV :: 'z set)))"
  by (simp add: pair_spmf_alt_def ll_d)

lemma own_tat: "i < M \<Longrightarrow> own (tat i jt) = Some i"
  by (simp add: own_def the_inv_f_f[OF tat_inj] inj_image_mem_iff[OF tat_inj])

lemma own_eq: "own a = Some i \<Longrightarrow> a = tat i jt \<and> i < M"
  by (auto simp add: own_def the_inv_f_f[OF tat_inj] split: if_split_asm)

lemma lt_own_lt: "own a = Some i \<Longrightarrow> i < M"
  using own_eq by blast

lemma lt_apart: "own a = Some i \<Longrightarrow> own a' = Some i \<Longrightarrow> a' \<noteq> a \<Longrightarrow> diverge tpath tpath"
  using own_eq by blast

lemma lt_rest: "a \<in> set ats \<Longrightarrow> own a = None \<Longrightarrow> a \<in> set (map (\<lambda>i. tat i jt) cmems)"
  by (auto simp add: ats_def own_def split: if_split_asm)

lemma lt_wf: "FS.wf fm"
  by (simp add: fm_def FS.wf_map_formula wf_pol)

lemma lt_unsat: "\<not> sat opn fm"
  by (simp add: fm_def opn_def sat_map_formula[OF tat_inj] unauth)

lemma lt_cover: "l \<in> set (leaf_paths fm) \<Longrightarrow> atom_at fm l \<in> set ats"
proof -
  assume "l \<in> set (leaf_paths fm)"
  then have l: "l \<in> set (leaf_paths pol)" by (simp add: fm_def leaf_paths_map_formula)
  then have "atom_at fm l = tat (atom_at pol l) jt" by (simp add: fm_def atom_at_map_formula)
  then show ?thesis using pol_members[OF l] by (auto simp add: ats_def)
qed

end

sublocale ticket_late \<subseteq> LT: secrecy_adaptive_hash_ggm pt N d_gen ekf skf coin_gen encaps_det decaps kem_key_gen
    fm ats opn opn rkeys header digest aead_enc bk_gen valid_msgs node_gen G E
    M own "\<lambda>_. tpath" "map (\<lambda>i. tat i jt) cmems" "\<lambda>_. tix jt"
  by unfold_locales
    (intro lt_wf lt_unsat lt_cover lt_own_lt lt_apart lt_rest | assumption
      | simp add: ll_seed ll_coin ll_key ll_bk ll_node)+

context ticket_late
begin

section \<open>What a node query covers\<close>

lemma cov_node: "LT.GG.gcov (QNode i p) = (if i < M \<and> \<not> diverge tpath p then {tat i jt} else {})"
proof -
  have g: "LT.GG.gcov (QNode i p) = {a. own a = Some i \<and> \<not> diverge tpath p}"
    by (simp add: LT.GG.gcov_def)
  show ?thesis unfolding g by (auto dest!: own_eq simp add: own_tat)
qed

text \<open>The answer to a node query is the node.\<close>

lemma node_answer: "LT.GG.grv ks (QNode i p) = Inr (T.node (fst ks i) p)"
  by (simp add: LT.GG.grv_def)

text \<open>The seed of member i's ticket-jt key is the expansion of the node at the ticket's path.\<close>

lemma ticket_seed: "i < M \<Longrightarrow> LT.GG.gsd ks (tat i jt) = E (tat i jt) (T.node (fst ks i) tpath)"
  by (simp add: LT.GG.gsd_def own_tat)

text \<open>A member that has punctured nothing below the lane: its master covers its atom.\<close>

lemma cov_master: "i < M \<Longrightarrow> LT.GG.gcov (QNode i []) = {tat i jt}"
  by (simp add: cov_node)

text \<open>Another ticket's leaf node covers nothing: the tables are free.\<close>

lemma cov_other_ticket:
  assumes "j' < 2 ^ bits" "j' \<noteq> jt"
  shows "LT.GG.gcov (QNode i (pl @ ot @ bitsof bits j')) = {}"
proof -
  have "bitsof bits j' \<noteq> bitsof bits jt" using bitsof_inj[OF assms(1) jt_lt] assms(2) by blast
  then have "diverge (bitsof bits jt) (bitsof bits j')" by (intro diverge_neq) simp_all
  then have d: "diverge tpath (pl @ ot @ bitsof bits j')" by (simp add: tpath_def)
  show ?thesis by (simp add: cov_node d)
qed

text \<open>The release for a resolution that spares the ticket (another outcome of the lane, or an
  included set without jt) covers nothing.\<close>

lemma cov_release:
  assumes "length oc = length ot" "oc = ot \<longrightarrow> \<not> S jt" "c \<in> set (cover bits S)"
  shows "LT.GG.gcov (QNode i (pl @ oc @ c)) = {}"
proof -
  have "diverge (ot @ bitsof bits jt) (oc @ c)"
  proof (cases "oc = ot")
    case True
    then have "\<not> S jt" using assms(2) by simp
    then show ?thesis using True cover_diverge[OF jt_lt _ assms(3)] by simp
  next
    case False
    have "diverge ot oc" by (rule diverge_neq) (use assms(1) False in auto)
    then show ?thesis by (rule diverge_appI)
  qed
  then have d: "diverge tpath (pl @ oc @ c)" by (simp add: tpath_def)
  show ?thesis by (simp add: cov_node d)
qed

text \<open>The state a member keeps after it has punctured the lane, and the nodes of the lane's
  other outcomes: the nodes beside the lane's path and beside the outcome bits. They cover
  nothing, so a member corrupted after the resolution gives the adversary nothing it could not
  ask for at the start.\<close>

lemma kept_state: "k < length pl \<Longrightarrow> T.punct s pl ! k = T.node s (take k pl @ [\<not> pl ! k])"
  using T.node_off_path[of k pl s "[]"] by simp

lemma cov_lane:
  assumes "k < length pl"
  shows "LT.GG.gcov (QNode i (take k pl @ [\<not> pl ! k])) = {}"
proof -
  have d: "diverge tpath (take k pl @ [\<not> pl ! k])"
    unfolding tpath_def by (rule diverge_flip[OF assms])
  show ?thesis by (simp add: cov_node d)
qed

lemma cov_outcome:
  assumes "k < length ot"
  shows "LT.GG.gcov (QNode i (pl @ take k ot @ [\<not> ot ! k])) = {}"
proof -
  have "diverge (ot @ bitsof bits jt) (take k ot @ [\<not> ot ! k])" by (rule diverge_flip[OF assms])
  then have d: "diverge tpath (pl @ take k ot @ [\<not> ot ! k])" by (simp add: tpath_def)
  show ?thesis by (simp add: cov_node d)
qed

text \<open>The refusal rule in terms of members: a set of atoms of ticket jt satisfies the ticket's
  policy iff the members satisfy \<open>pol\<close>.\<close>

lemma policy_members: "sat ((\<lambda>i. tat i jt) ` A) fm = sat A pol"
  by (simp add: fm_def sat_map_formula[OF tat_inj])

section \<open>The theorem\<close>

text \<open>
  \<open>LT.H.hgame\<close> is the game: masters for the honest members, a uniformly random hash function,
  the labelled keys of the policy's atoms; stage 0 with the hash oracle, the derivation and pad
  oracles and node queries that cover nothing new; the challenge; stage 1 with the same oracles
  and node queries answered while the policy stays unsatisfied. The bound: per leaf of an
  honest member two IND-CPA advantages against the KEM whose public key is the encapsulation
  key alone, 2(qp0 + qp1)\<delta>, and the tree's terms for the path to the ticket; the derivation
  term; the body term; and per honest atom the hash term 2(atoms + qh0 + qh1)/|Z| with its
  tree terms.
\<close>

lemmas ticket_late_secrecy = LT.adaptive_hash_secrecy_ggm

end

section \<open>Instance\<close>

text \<open>Member 0 honest, member 1 corrupted, a two-of-two policy; a lane with an empty path, the
  one-bit outcome [True], two tickets, the challenge ticket 0.\<close>

interpretation ex_ticket_late: ticket_late "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>(_ :: nat \<times> nat) (_ :: unit). ((), False)"
  "\<lambda>_. ()" "\<lambda>_. ()" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 2 [Atom 0, Atom 1]" 1 "[1]" Pair
  "\<lambda>(_ :: unit) (_ :: nat \<times> nat). ((), ())"
  "\<lambda>(_ :: (nat \<times> nat) formula \<times> (nat \<times> nat \<Rightarrow> unit \<times> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>(_ :: unit) (_ :: unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "[]" "[True]" 1 0 "\<lambda>j :: nat. even j"
  by unfold_locales
    (auto simp add: sat_Gate leaf_paths_Gate inj_on_def numeral_2_eq_2 less_Suc_eq tk_pt_inj tk_pt_nz)

end
