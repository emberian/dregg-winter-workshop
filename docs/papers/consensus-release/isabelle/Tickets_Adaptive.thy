theory Tickets_Adaptive
  imports Tickets
begin

text \<open>
  Ticketed lanes with the challenge ticket chosen by the adversary (pqtr-sched src/tickets.rs,
  src/master.rs \<open>resolve_tickets\<close>, src/lanes.rs).

  One policy \<open>pol\<close> over members is used on every ticket of a tag: the policy of ticket j has
  the atom \<open>tat i j\<close> where \<open>pol\<close> has member i. The members in \<open>mems\<close> are honest, each with one
  master; those in \<open>cmems\<close> are corrupted before the keys exist and register keys of their own
  (they are the opened and the rogue atoms of every ticket's policy). For every ticket j this
  gives an instance of locale \<open>ticket_static\<close>.

  The game. Every honest member's master is drawn. Stage 1 sees every honest member's table for
  the tag (key and seed leaf of every ticket) and anything else that member publishes from the
  same master (\<open>oth\<close>, any function of the nodes beside the path to the tag), and names the
  challenge ticket, the context, two messages. The challenge is sealed to that ticket's policy.
  Stage 2 sees the ciphertext and names the resolution of the lane: an outcome and an included
  set. Stage 3 receives every honest member's release for it and the state the member keeps,
  which is what corrupting every member after the resolution yields. A run whose resolution
  includes the challenge ticket, or names a ticket outside the space, is a loss. All three
  stages query the key-derivation oracle.

  The theorem: the advantage is at most the sum over the tickets of the tag of the static bound
  at that ticket, for the adversary that the static game at that ticket runs. There is no
  guess: the events "the adversary named ticket j" partition the runs that count.
\<close>

section \<open>Splitting a game by a finite index\<close>

lemma spmf_bind_sum:
  assumes "\<And>x. spmf (f x) y = (\<Sum>j<M. spmf (g j x) y)"
  shows "spmf (bind_spmf p f) y = (\<Sum>j<(M::nat). spmf (bind_spmf p (g j)) y)"
proof -
  have i: "integrable (measure_spmf p) (\<lambda>x. spmf (g j x) y)" for j
    by (rule measure_spmf.integrable_const_bound[where B=1]) (simp_all add: pmf_le_1)
  have "spmf (bind_spmf p f) y = (\<integral>x. (\<Sum>j<M. spmf (g j x) y) \<partial>measure_spmf p)"
    by (simp only: spmf_bind assms)
  also have "\<dots> = (\<Sum>j<M. \<integral>x. spmf (g j x) y \<partial>measure_spmf p)"
    by (rule Bochner_Integration.integral_sum) (rule i)
  finally show ?thesis by (simp only: spmf_bind)
qed

lemma spmf_bind_split_index:
  "spmf (bind_spmf p (\<lambda>z. if idx z < M then F (idx z) z else return_spmf False)) True
   = (\<Sum>j<(M::nat). spmf (bind_spmf p (\<lambda>z. if idx z = j then F j z else return_spmf False)) True)"
proof (rule spmf_bind_sum)
  fix z
  show "spmf (if idx z < M then F (idx z) z else return_spmf False) True
      = (\<Sum>j<M. spmf (if idx z = j then F j z else return_spmf False) True)"
  proof (cases "idx z < M")
    case True
    have "(\<Sum>j<M. spmf (if idx z = j then F j z else return_spmf False) True)
        = (\<Sum>j\<in>{..<M}. if j = idx z then spmf (F (idx z) z) True else 0)"
      by (rule sum.cong) auto
    also have "\<dots> = spmf (F (idx z) z) True" using True by (simp add: sum.delta)
    finally show ?thesis using True by simp
  next
    case False
    have "(\<Sum>j<M. spmf (if idx z = j then F j z else return_spmf False) True) = (\<Sum>j\<in>{..<M}. 0)"
      by (rule sum.cong) (use False in auto)
    then show ?thesis using False by simp
  qed
qed

section \<open>One policy on every ticket\<close>

lemma leaf_paths_map_formula: "leaf_paths (map_formula f F) = leaf_paths F"
proof (induction F)
  case (Atom a)
  show ?case by simp
next
  case (Gate k fs)
  have e: "leaf_paths (map_formula f (fs ! i)) = leaf_paths (fs ! i)" if "i < length fs" for i
    by (rule Gate.IH) (simp add: that)
  have "concat (map (\<lambda>i. map (Cons i) (map leaf_paths (map (map_formula f) fs) ! i)) [0..<length fs])
      = concat (map (\<lambda>i. map (Cons i) (map leaf_paths fs ! i)) [0..<length fs])"
    by (rule arg_cong[where f=concat], rule map_cong[OF refl]) (simp add: e)
  then show ?case by (simp only: formula.map leaf_paths.simps(2) length_map)
qed

lemma rcoef_map_formula:
  "rcoef (map_formula f F) = (rcoef F :: (nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f::finite) list) spmf)"
proof (induction F)
  case (Atom a)
  show ?case by simp
next
  case (Gate k fs)
  have "map (\<lambda>x. rcoef (map_formula f x) :: (nat list \<Rightarrow> ('m \<Rightarrow> 'f) list) spmf) fs = map rcoef fs"
    by (rule map_cong[OF refl]) (rule Gate.IH)
  then show ?case by (simp only: formula.map rcoef.simps list.map_comp o_def)
qed

lemma atom_at_map_formula: "l \<in> set (leaf_paths F) \<Longrightarrow> atom_at (map_formula f F) l = f (atom_at F l)"
proof (induction F arbitrary: l)
  case (Atom a)
  show ?case by simp
next
  case (Gate k fs)
  from Gate.prems obtain i q where iq: "l = i # q" "i < length fs" "q \<in> set (leaf_paths (fs ! i))"
    unfolding leaf_paths_Gate by blast
  have "atom_at (map_formula f (fs ! i)) q = f (atom_at (fs ! i) q)"
    by (rule Gate.IH) (use iq in simp_all)
  then show ?case using iq by simp
qed

lemma sat_map_formula: "inj f \<Longrightarrow> sat (f ` A) (map_formula f F) = sat A F"
proof (induction F)
  case (Atom a)
  then show ?case by (simp add: inj_image_mem_iff)
next
  case (Gate k fs)
  have "filter (\<lambda>i. sat (f ` A) (map (map_formula f) fs ! i)) [0..<length fs]
      = filter (\<lambda>i. sat A (fs ! i)) [0..<length fs]"
    by (rule filter_cong[OF refl]) (simp add: Gate.IH[OF _ Gate.prems])
  then show ?case by (simp add: sat_Gate)
qed

lemma (in formula_sharing) wf_map_formula: "wf (map_formula f F) = wf F"
proof (induction F)
  case (Atom a)
  show ?case by simp
next
  case (Gate k fs)
  have "list_all (\<lambda>b. b) (map wf (map (map_formula f) fs)) = list_all (\<lambda>b. b) (map wf fs)"
    by (simp add: list_all_iff Gate.IH)
  then show ?case by simp
qed

locale ticket_adaptive =
  FS: formula_sharing pt N + T: ggm node_gen G seed_gen E
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and seed_gen :: "'seed spmf"
    and E :: "'a \<Rightarrow> 's \<Rightarrow> 'seed"
  +
  fixes kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and pol :: "'mem formula"
    and mems :: "'mem list"
    and cmems :: "'mem list"
    and tat :: "'mem \<Rightarrow> nat \<Rightarrow> 'a"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'pk \<times> 'l"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'pk \<times> 'l) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and mask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f) \<Rightarrow> 'w"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and pl :: "bool list"
    and ot :: "bool list"
    and bits :: nat
    and lfi :: "nat \<Rightarrow> 'seed \<Rightarrow> 'l"
    and lab_gen :: "'l spmf"
    and oth :: "'mem \<Rightarrow> 's list \<Rightarrow> 's list \<Rightarrow> 'x"
  assumes wf_pol: "FS.wf pol"
    and unauth: "\<not> sat (set cmems) pol"
    and pol_members: "l \<in> set (leaf_paths pol) \<Longrightarrow> atom_at pol l \<in> set mems \<union> set cmems"
    and tat_inj: "inj (\<lambda>i. tat i j)"
    and distinct_mems: "distinct mems"
    and ll_seed: "lossless_spmf seed_gen"
    and ll_coin: "lossless_spmf coin_gen"
    and ll_key: "lossless_spmf kem_key_gen"
    and ll_bk: "lossless_spmf bk_gen"
begin

text \<open>The policy, the atoms, the corrupted atoms and the honest members' shapes of ticket j.\<close>

definition fm :: "nat \<Rightarrow> 'a formula" where "fm j = map_formula (\<lambda>i. tat i j) pol"
definition ats :: "nat \<Rightarrow> 'a list" where "ats j = map (\<lambda>i. tat i j) mems @ map (\<lambda>i. tat i j) cmems"
definition opn :: "nat \<Rightarrow> 'a set" where "opn j = (\<lambda>i. tat i j) ` set cmems"
definition frs :: "nat \<Rightarrow> 'a shape list" where
  "frs j = map (\<lambda>i. spine (pl @ ot @ bitsof bits j) (Tip (tat i j))) mems"
definition rst :: "nat \<Rightarrow> 'a list" where "rst j = map (\<lambda>i. tat i j) cmems"

lemma tips_frs: "tipsF (frs j) = map (\<lambda>i. tat i j) mems"
  unfolding frs_def by (induction mems) simp_all

end

sublocale ticket_adaptive \<subseteq> S: ticket_static pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen
    "fm j" "ats j" "opn j" "opn j" rkeys header digest mask aead_enc bk_gen valid_msgs node_gen G E
    "frs j" "rst j" mems pl ot bits j tat lfi lab_gen
  for j
proof unfold_locales
  show "FS.wf (fm j)" by (simp add: fm_def FS.wf_map_formula wf_pol)
  show "\<not> sat (opn j) (fm j)" by (simp add: fm_def opn_def sat_map_formula[OF tat_inj] unauth)
  show "atom_at (fm j) l \<in> set (ats j)" if "l \<in> set (leaf_paths (fm j))" for l
  proof -
    have l: "l \<in> set (leaf_paths pol)" using that by (simp add: fm_def leaf_paths_map_formula)
    then have "atom_at (fm j) l = tat (atom_at pol l) j" by (simp add: fm_def atom_at_map_formula)
    then show ?thesis using pol_members[OF l] by (auto simp add: ats_def)
  qed
  show "ats j = tipsF (frs j) @ rst j" by (simp add: tips_frs ats_def rst_def)
  show "frs j = map (\<lambda>i. spine (pl @ ot @ bitsof bits j) (Tip (tat i j))) mems" by (simp add: frs_def)
qed (simp_all add: ll_seed ll_coin ll_key ll_bk)

context ticket_adaptive
begin

section \<open>The oracles of the per-ticket instances agree\<close>

text \<open>An oracle answer holds coefficients for every gate of the policy, coins for every leaf
  and a body key. The policies of two tickets differ only in their atoms, so the oracle of
  every instance is the same function, and one adversary can be run against any of them.\<close>

lemma rho_agree: "S.rho_gen j = S.rho_gen 0"
  unfolding S.rho_gen_def by (simp add: fm_def leaf_paths_map_formula rcoef_map_formula)

lemma ro_agree: "S.ro j = S.ro 0"
  by (intro ext) (simp only: S.ro_def rho_agree[of j])

section \<open>The game\<close>

definition tables :: "'s list \<Rightarrow> (nat \<Rightarrow> ('pk \<times> 'l) option) list" where
  "tables ss = T.ttab (\<lambda>j \<sigma>. (fst (kem_keygen \<sigma>), lfi j \<sigma>)) tat (pl @ ot) bits mems ss"

definition atk_game where
  "atk_game b \<A>1 \<A>2 \<A>3 = bind_spmf (iid (length mems) node_gen) (\<lambda>ss.
     bind_spmf (exec_gpv (S.ro 0) (\<A>1 (tables ss) (T.besides oth pl ot mems ss)) Map.empty) (\<lambda>z.
       if fst (fst z) < 2 ^ bits then S.adj_cont (fst (fst z)) b \<A>2 \<A>3 ss z else return_spmf False))"

definition atk_adv where
  "atk_adv \<A>1 \<A>2 \<A>3 = \<bar>spmf (atk_game True \<A>1 \<A>2 \<A>3) True - spmf (atk_game False \<A>1 \<A>2 \<A>3) True\<bar>"

text \<open>The continuation for ticket j, spelled out: the seeds of the corrupted atoms are drawn
  (they are never used: those atoms carry the adversary's keys), the challenge of theory
  Secrecy_ROM is run for the policy of ticket j on the honest members' ticket-j seeds, and
  stage 2 followed by stage 3 plays its second stage. Stage 3 is handed \<open>S.rel_of\<close> of the
  honest members' leaks, which is their real release and kept state (\<open>S.rel_real\<close>).\<close>

lemma atk_cont:
  "S.adj_cont j b \<A>2 \<A>3 ss z = bind_spmf (sampf (\<lambda>_. seed_gen) (rst j)) (\<lambda>g.
     S.chal j b (S.A2of j \<A>2 \<A>3) (S.sdt j ss g) (S.reshape j ss z))"
  by (rule S.adj_cont_def)

lemma stage3_view:
  assumes "length ss = length mems"
  shows "S.rel_of (map2 (S.tlk j) mems ss) oc R
     = map (\<lambda>s. (if S.rel_ok j oc R then Some (map (\<lambda>c. T.node s (pl @ oc @ c)) (cover bits R)) else None,
          T.punct s pl)) ss"
  by (rule S.rel_real[OF assms])

text \<open>The query budget of the three stages (\<open>S.abud\<close>), stated once for the common oracle.\<close>

definition abudget where
  "abudget q \<A>1 \<A>2 \<A>3 \<longleftrightarrow> (\<forall>tb u z. z \<in> set_spmf (exec_gpv (S.ro 0) (\<A>1 tb u) Map.empty) \<longrightarrow>
     finite (dom (snd z)) \<and> card (dom (snd z)) \<le> q \<and>
     (\<forall>ct y. y \<in> set_spmf (exec_gpv (S.ro 0) (\<A>2 (snd (snd (snd (snd (fst z))))) ct) (snd z)) \<longrightarrow>
        finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q \<and>
        (\<forall>r w. w \<in> set_spmf (exec_gpv (S.ro 0) (\<A>3 (snd (snd (fst y))) r) (snd y)) \<longrightarrow>
           finite (dom (snd z) \<union> dom (snd w)) \<and> card (dom (snd z) \<union> dom (snd w)) \<le> q)))"

lemma abud_agree: "S.abud j q \<A>1 \<A>2 \<A>3 = abudget q \<A>1 \<A>2 \<A>3"
  by (simp add: S.abud_def abudget_def ro_agree[of j])

section \<open>The sum over the tickets\<close>

lemma atk_split:
  "spmf (atk_game b \<A>1 \<A>2 \<A>3) True = (\<Sum>j<2 ^ bits. spmf (S.adj_game j b oth \<A>1 \<A>2 \<A>3) True)"
proof -
  let ?Q = "\<lambda>ss. exec_gpv (S.ro 0) (\<A>1 (tables ss) (T.besides oth pl ot mems ss)) Map.empty"
  have g: "S.adj_game j b oth \<A>1 \<A>2 \<A>3 = bind_spmf (iid (length mems) node_gen) (\<lambda>ss.
     bind_spmf (?Q ss) (\<lambda>z. if fst (fst z) = j then S.adj_cont j b \<A>2 \<A>3 ss z else return_spmf False))" for j
    by (simp add: S.adj_game_def S.tbl_def S.lpk_def[abs_def] tables_def ro_agree[of j])
  show ?thesis unfolding atk_game_def g
  proof (rule spmf_bind_sum)
    fix ss
    show "spmf (bind_spmf (?Q ss) (\<lambda>z. if fst (fst z) < 2 ^ bits then S.adj_cont (fst (fst z)) b \<A>2 \<A>3 ss z
            else return_spmf False)) True
        = (\<Sum>j<2 ^ bits. spmf (bind_spmf (?Q ss) (\<lambda>z. if fst (fst z) = j then S.adj_cont j b \<A>2 \<A>3 ss z
            else return_spmf False)) True)"
      by (rule spmf_bind_split_index[where idx="\<lambda>z. fst (fst z)" and F="\<lambda>j z. S.adj_cont j b \<A>2 \<A>3 ss z"])
  qed
qed

lemma distinct_atoms: "distinct (map (\<lambda>i. tat i j) mems)"
  by (simp add: distinct_map distinct_mems inj_on_subset[OF tat_inj])

text \<open>
  Ticket secrecy with the ticket chosen after the tables are seen. Stages 2 and 3 are lossless
  and the three stages together ask at most q oracle points. The right-hand side has, for every
  ticket j of the tag, the bound of \<open>ticket_static_secrecy\<close> at j (\<open>S.tk_bound j\<close>): the
  random-oracle bound of theory Secrecy_ROM for the KEM labelled with ticket j's seed leaf, and
  per honest member one generator advantage for each node of the path to its ticket j and one
  expansion advantage at the leaf. The adversaries in it are the reductions \<open>S.A1of j\<close> and
  \<open>S.A2of j\<close>, which run the three stages once.
\<close>

theorem ticket_adaptive_secrecy:
  assumes l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and l3: "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
    and bud: "abudget q \<A>1 \<A>2 \<A>3"
  shows "atk_adv \<A>1 \<A>2 \<A>3 \<le> (\<Sum>j<2 ^ bits. S.tk_bound j q (S.A1of j oth \<A>1) (S.A2of j \<A>2 \<A>3))"
proof -
  have "atk_adv \<A>1 \<A>2 \<A>3
      = \<bar>\<Sum>j<2 ^ bits. (spmf (S.adj_game j True oth \<A>1 \<A>2 \<A>3) True - spmf (S.adj_game j False oth \<A>1 \<A>2 \<A>3) True)\<bar>"
    by (simp add: atk_adv_def atk_split sum_subtractf)
  also have "\<dots> \<le> (\<Sum>j<2 ^ bits. \<bar>spmf (S.adj_game j True oth \<A>1 \<A>2 \<A>3) True - spmf (S.adj_game j False oth \<A>1 \<A>2 \<A>3) True\<bar>)"
    by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>j<2 ^ bits. S.tk_bound j q (S.A1of j oth \<A>1) (S.A2of j \<A>2 \<A>3))"
  proof (rule sum_mono)
    fix j assume "j \<in> {..<(2::nat) ^ bits}"
    then have j: "j < 2 ^ bits" by simp
    show "\<bar>spmf (S.adj_game j True oth \<A>1 \<A>2 \<A>3) True - spmf (S.adj_game j False oth \<A>1 \<A>2 \<A>3) True\<bar>
        \<le> S.tk_bound j q (S.A1of j oth \<A>1) (S.A2of j \<A>2 \<A>3)"
      by (rule S.adj_static[OF j distinct_atoms l2 l3]) (simp add: abud_agree bud)
  qed
  finally show ?thesis .
qed

end

section \<open>Instance\<close>

text \<open>Two members under a two-of-two policy, the second corrupted; a lane with an empty path,
  the one-bit outcome [True] and two tickets. The atom of member i's ticket j is (i, j).\<close>

interpretation ex_adaptive: ticket_adaptive "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>(_ :: bool \<times> nat) (_ :: unit). ()"
  "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 2 [Atom False, Atom True]" "[False]" "[True]" Pair
  "\<lambda>(_ :: unit) (_ :: bool \<times> nat). ((), ())"
  "\<lambda>(_ :: (bool \<times> nat) formula \<times> (bool \<times> nat \<Rightarrow> unit \<times> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x"
  "\<lambda>_ _ (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "[]" "[True]" 1 "\<lambda>(_ :: nat) (_ :: unit). ()" "return_spmf ()"
  "\<lambda>(_ :: bool) (_ :: unit list) (_ :: unit list). ()"
  by unfold_locales
    (auto simp add: sat_Gate leaf_paths_Gate inj_on_def numeral_2_eq_2 less_Suc_eq tk_pt_inj tk_pt_nz)

end
