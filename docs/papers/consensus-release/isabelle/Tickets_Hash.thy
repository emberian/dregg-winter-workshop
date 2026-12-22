theory Tickets_Hash
  imports Hash_Inline
begin

text \<open>
  The ticket theorems of theories Tickets, Tickets_Adaptive and Tickets_Multi with the seed leaf
  hashed by a random oracle (pqtr-sched src/tickets.rs: the seed leaf of ticket j is a hash of
  j and the seed).

  A seed is a pair (d, z) and the encapsulation key is a function of d (theory Leaf_Hiding).
  The label of ticket j's key is \<open>F (tix j, seed)\<close> for a uniformly random function F that every
  stage of the adversary queries. The games are those of the three theories for the label
  function F, run on the stages with their hash queries answered by F (\<open>hin F\<close>), with F drawn
  first: \<open>hadj\<close> (the runs that name ticket j), \<open>hatk_game\<close> (the adversary names the ticket),
  \<open>hmatk_game\<close> (several challenges).

  The theorems (\<open>hticket_static\<close>, \<open>hticket_adaptive_secrecy\<close>, \<open>hticket_multi_secrecy\<close>) end in
  the bound \<open>hbound\<close>: the random-oracle bound of theory Secrecy_ROM for the KEM whose public key
  is the encapsulation key alone, a closed hiding term, and the tree's terms. The earlier
  theorems are used for each fixed F: they hold for every label function, and what they
  preserve (an equality of probabilities, an equality of games) averages over F. The hash is
  removed once per ticket, in the static game, by theorem \<open>leaf_ggm_secrecy\<close>.

  One assumption is new: the header reads the key function only at the atoms of the roster
  (\<open>hdr_roster\<close>; in the code the header hashes the roster members' key hashes and no other
  key).
\<close>

locale ticket_hash =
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
    and pol :: "'mem formula"
    and mems :: "'mem list"
    and cmems :: "'mem list"
    and tat :: "'mem \<Rightarrow> nat \<Rightarrow> 'a"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'ek \<times> 'l::finite"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'ek \<times> 'l) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and mask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f) \<Rightarrow> 'w"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and pl :: "bool list"
    and ot :: "bool list"
    and bits :: nat
    and tix :: "nat \<Rightarrow> 'tw::finite"
    and oth :: "'mem \<Rightarrow> 's list \<Rightarrow> 's list \<Rightarrow> 'x"
  assumes wf_pol: "FS.wf pol"
    and unauth: "\<not> sat (set cmems) pol"
    and pol_members: "l \<in> set (leaf_paths pol) \<Longrightarrow> atom_at pol l \<in> set mems \<union> set cmems"
    and tat_inj: "inj (\<lambda>i. tat i j)"
    and distinct_mems: "distinct mems"
    and ll_node: "lossless_spmf node_gen"
    and ll_d: "lossless_spmf d_gen"
    and ll_coin: "lossless_spmf coin_gen"
    and ll_key: "lossless_spmf kem_key_gen"
    and ll_bk: "lossless_spmf bk_gen"
    and hdr_roster: "(\<And>i. i \<in> set mems \<union> set cmems \<Longrightarrow> Pf (tat i j) = Pf' (tat i j))
        \<Longrightarrow> header (fmla, Pf) ctx = header (fmla, Pf') ctx"

lemma (in ticket_hash) ll_seed: "lossless_spmf (pair_spmf d_gen (spmf_of_set (UNIV :: 'z set)))"
  by (simp add: pair_spmf_alt_def ll_d)

text \<open>The key generation of ML-KEM from the seed (d, z): the encapsulation key from d alone.\<close>

definition (in ticket_hash) kg :: "'dd \<times> 'z \<Rightarrow> 'ek \<times> 'sk" where
  "kg \<sigma> = (ekf (fst \<sigma>), skf \<sigma>)"

sublocale ticket_hash \<subseteq> TA: ticket_adaptive pt N node_gen G "pair_spmf d_gen (spmf_of_set UNIV)" E
    kg coin_gen encaps_det decaps kem_key_gen pol mems cmems tat rkeys header
    digest mask aead_enc bk_gen valid_msgs pl ot bits "\<lambda>j \<sigma>. F (tix j, \<sigma>)" "spmf_of_set UNIV" oth
  for F :: "'tw \<times> 'dd \<times> 'z \<Rightarrow> 'l"
  by unfold_locales (use pol_members in \<open>auto simp add: wf_pol unauth tat_inj distinct_mems ll_seed ll_coin ll_key ll_bk\<close>)

sublocale ticket_hash \<subseteq> LG: secrecy_leaf_ggm pt N d_gen ekf skf coin_gen encaps_det decaps kem_key_gen
    "TA.fm j" "TA.ats j" "TA.opn j" "TA.opn j" rkeys header digest mask aead_enc bk_gen valid_msgs
    "\<lambda>_. tix j" node_gen G E "TA.frs j" "TA.rst j"
  for j
  by (unfold_locales; (simp add: TA.S.atoms_forest ll_seed ll_coin ll_key ll_bk)?)


lemma (in ggm) lossless_auxI: "lossless_spmf node_gen \<Longrightarrow> lossless_spmf (auxI t)"
  by (induction t) simp_all

lemma (in ggm) lossless_auxIF: "lossless_spmf node_gen \<Longrightarrow> lossless_spmf (auxIF ts)"
  by (induction ts) (simp_all add: lossless_auxI)

lemma zip_map_same: "zip xs (map g xs) = map (\<lambda>x. (x, g x)) xs"
  by (induction xs) simp_all

context ticket_hash
begin

section \<open>One run, read two ways\<close>

text \<open>
  For a fixed hash function F and a ticket j there are two formal readings of the same run.
  \<^item> Theory Tickets: the key of an atom is the pair (ek, F (tix j, seed)), generated by a KEM
    whose public key carries that label; the adversary is a program for the derivation oracle
    alone (here: \<open>hin F\<close> of a program that also queries the hash).
  \<^item> Theory Leaf_Hiding: the KEM's public key is ek alone, the labels travel in the context,
    and the adversary queries the hash oracle \<open>hor F\<close> beside the derivation oracle.
  They agree on every listed atom. Off the list the first reading still hashes whatever the
  seed assignment holds there; the header does not read those keys (\<open>hdr_roster\<close>), and
  \<open>msk\<close> hides them from the adversary.
\<close>

definition msk :: "nat \<Rightarrow> ('a \<Rightarrow> 'ek \<times> 'l) \<Rightarrow> 'a \<Rightarrow> 'ek \<times> 'l" where
  "msk j Pf = (\<lambda>a. if a \<in> set (TA.ats j) then Pf a else undefined)"

lemma hdr_ats:
  assumes "\<And>a. a \<in> set (TA.ats j) \<Longrightarrow> Pf a = Pf' a"
  shows "header (fmla, Pf) ctx = header (fmla, Pf') ctx"
  by (rule hdr_roster[where j = j]) (rule assms, auto simp add: TA.ats_def)

lemma lab_pkf:
  assumes "a \<in> set (TA.ats j)"
  shows "TA.S.pkf F j sd a = (LG.P.pkf sd a, LG.lab j sd F a)"
  unfolding TA.S.pkf_def TA.S.K.kem_pk_def LG.P.pkf_def LG.P.K.kem_pk_def
  using assms by (simp add: LG.lab_def LG.hpt_def kg_def)

lemma fst_pkf: "fst (TA.S.pkf F j sd a) = LG.P.pkf sd a"
  unfolding TA.S.pkf_def TA.S.K.kem_pk_def LG.P.pkf_def LG.P.K.kem_pk_def by (simp add: kg_def)

lemma msk_pkf: "msk j (\<lambda>a. (LG.P.pkf sd a, LG.lab j sd F a)) = msk j (TA.S.pkf F j sd)"
  by (rule ext) (simp add: msk_def lab_pkf)

lemma bridge_hdr:
  "header (TA.fm j, TA.S.ek j (TA.S.pkf F j sd) ctx) ctx = LG.lhdr j (LG.P.pkf sd) (ctx, LG.lab j sd F)"
  unfolding LG.lhdr_def fst_conv snd_conv by (rule hdr_ats[where j = j]) (simp add: TA.S.ek_def lab_pkf)

lemma bridge_enc:
  "TA.S.enc_with j (TA.S.ek j (TA.S.pkf F j sd) ctx) ctx K \<rho> m
   = LG.P.enc_with j (LG.P.ek j (LG.P.pkf sd) (ctx, LG.lab j sd F)) (ctx, LG.lab j sd F) K \<rho> m"
proof -
  obtain cf cn bk where \<rho>: "\<rho> = (cf, cn, bk)" by (cases \<rho>)
  have h: "header (TA.fm j, \<lambda>a. if a \<in> TA.opn j then rkeys ctx a
        else (LG.P.ek j (LG.P.pkf sd) (ctx, LG.lab j sd F) a, LG.lab j sd F a)) ctx
     = header (TA.fm j, TA.S.ek j (TA.S.pkf F j sd) ctx) ctx"
    unfolding bridge_hdr LG.lhdr_def LG.ek_in_hdr fst_conv snd_conv by (rule refl)
  have e: "fst (TA.S.ek j (TA.S.pkf F j sd) ctx a) = LG.P.ek j (LG.P.pkf sd) (ctx, LG.lab j sd F) a" for a
    by (simp add: TA.S.ek_def LG.P.ek_def fst_pkf)
  show ?thesis unfolding \<rho> TA.S.enc_with_explicit LG.P.enc_with_explicit by (simp add: h e Let_def cong: if_cong)
qed

lemma bridge_run:
  "map_spmf fst (LG.lrun j False b (\<lambda>Pf. X (msk j Pf)) Y (LG.P.pkf sd) (LG.P.osd j sd) (LG.lab j sd F) F)
   = TA.S.rom_body F j b (\<lambda>Pf os. hin F (X (msk j Pf) os)) (\<lambda>st ct. hin F (Y st ct)) sd"
proof -
  let ?E = "exec_gpv (por (hor F) (LG.P.ro j)) (X (msk j (TA.S.pkf F j sd)) (LG.P.osd j sd)) ({}, Map.empty)"
  have s1: "exec_gpv (LG.P.ro j) (hin F (X (msk j (TA.S.pkf F j sd)) (LG.P.osd j sd))) Map.empty
      = map_spmf (\<lambda>r. (fst r, snd (snd r))) ?E"
    by (rule exec_hin)
  have s2: "map_spmf fst (exec_gpv orc (hin F H) (snd (snd z))) = map_spmf fst (exec_gpv (por (hor F) orc) H (snd z))"
    for orc H and z :: "'q \<times> ('tw \<times> 'dd \<times> 'z) set \<times> 't"
    using exec_hin[of orc F H "snd (snd z)" "fst (snd z)"] by (simp add: spmf.map_comp o_def)
  show ?thesis
    unfolding LG.lrun_def LG.grun_def LG.gtail_def TA.S.rom_body_def s1 msk_pkf
    by (simp add: map_bind_spmf bind_map_spmf o_def spmf.map_comp bridge_hdr bridge_enc s2 map_spmf_if cong: if_cong)
qed

lemma bridge_ggm:
  "bind_spmf (spmf_of_set UNIV) (\<lambda>F. TA.S.ggm_game F j b (\<lambda>aux Pf os. hin F (X aux (msk j Pf) os)) (\<lambda>st ct. hin F (Y st ct)))
   = LG.lggm_game j b (\<lambda>aux Pf. X aux (msk j Pf)) Y"
proof -
  let ?R = "\<lambda>zs g F. TA.S.rom_body F j b (\<lambda>Pf os. hin F (X (lefts zs) (msk j Pf) os)) (\<lambda>st ct. hin F (Y st ct)) (sdu zs g)"
  let ?sg = "sampf (\<lambda>_. pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))) (TA.rst j)"
  have "LG.lggm_game j b (\<lambda>aux Pf. X aux (msk j Pf)) Y
      = bind_spmf (T.evF (TA.frs j)) (\<lambda>zs. bind_spmf ?sg (\<lambda>g. bind_spmf (spmf_of_set UNIV) (\<lambda>F. ?R zs g F)))"
    by (simp add: LG.lggm_game_def LG.lggm_dist_def LG.lbody_def map_bind_spmf o_def bridge_run)
  also have "\<dots> = bind_spmf (T.evF (TA.frs j)) (\<lambda>zs. bind_spmf (spmf_of_set UNIV) (\<lambda>F. bind_spmf ?sg (\<lambda>g. ?R zs g F)))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>F. bind_spmf (T.evF (TA.frs j)) (\<lambda>zs. bind_spmf ?sg (\<lambda>g. ?R zs g F)))"
    by (rule bind_commute_spmf)
  finally show ?thesis by (simp add: TA.S.ggm_game_def TA.S.ggm_dist_def)
qed

section \<open>The reduction for ticket j, with the hash as an oracle\<close>

text \<open>The reduction of theory Tickets builds every honest member's table from the leak. The
  label of another ticket's key is the hash of that ticket's index and seed; here the reduction
  asks the hash oracle for it, one query per member and ticket.\<close>

definition hrow where
  "hrow i f = mapG (\<lambda>j'. case f j' of None \<Rightarrow> Done None
       | Some nd \<Rightarrow> Pause (Inl (tix j', E (tat i j') nd)) (\<lambda>r. Done (Some (ekf (fst (E (tat i j') nd)), projl r))))
     [0..<2 ^ bits]"

definition htbl where
  "htbl j x P rr = map2 (\<lambda>ix row j'. if j' = j then Some (P (tat (fst ix) j))
       else if j' < 2 ^ bits then row ! j' else None) (zip mems x) rr"

definition hA1 where
  "hA1 j \<A>1 x P os = bind_gpv (mapG (\<lambda>ix. hrow (fst ix) (fst (snd ix))) (zip mems x)) (\<lambda>rr.
     bind_gpv (\<A>1 (htbl j x P rr) (TA.S.oth_of oth x)) (\<lambda>r.
       Done (fst (snd r), fst (snd (snd r)), fst (snd (snd (snd r))), (fst r, snd (snd (snd (snd r))), x))))"

definition hA2 where
  "hA2 j \<A>2 \<A>3 st ct = (case st of (j', s, x) \<Rightarrow> if j' \<noteq> j then Done False
     else bind_gpv (\<A>2 s ct) (\<lambda>r. if TA.S.rel_ok j (fst r) (fst (snd r))
       then \<A>3 (snd (snd r)) (TA.S.rel_of x (fst r) (fst (snd r))) else Done False))"

text \<open>The two stages that play the game of theory Leaf_Hiding_GGM for ticket j.\<close>

definition hR where
  "hR j \<A>1 aux P os = hA1 j \<A>1 (TA.S.reveal j (TA.S.trc j) aux) P os"

definition hX where
  "hX j \<A>1 = (\<lambda>aux Pf. hR j \<A>1 aux (msk j Pf))"

definition rws where
  "rws F x = map (\<lambda>ix. map (\<lambda>j'. map_option (\<lambda>nd. TA.S.lpk F j' (E (tat (fst ix) j') nd)) (fst (snd ix) j')) [0..<2 ^ bits])
     (zip mems x)"

definition wfx where
  "wfx x \<longleftrightarrow> (\<forall>xi\<in>set x. \<forall>j'. fst xi j' \<noteq> None \<longrightarrow> j' < (2::nat) ^ bits)"

lemma hin_hrow:
  "hin F (hrow i f) = Done (map (\<lambda>j'. map_option (\<lambda>nd. TA.S.lpk F j' (E (tat i j') nd)) (f j')) [0..<2 ^ bits])"
  unfolding hrow_def by (rule hin_mapG) (simp add: TA.S.lpk_def kg_def split: option.split)

lemma htbl_tblx:
  assumes "wfx x"
  shows "htbl j x P (rws F x) = TA.S.tblx j F x P"
proof -
  let ?g = "\<lambda>ix. map (\<lambda>j'. map_option (\<lambda>nd. TA.S.lpk F j' (E (tat (fst ix) j') nd)) (fst (snd ix) j')) [0..<2 ^ bits]"
  have L: "htbl j x P (rws F x) = map (\<lambda>ix j'. if j' = j then Some (P (tat (fst ix) j))
      else if j' < 2 ^ bits then ?g ix ! j' else None) (zip mems x)"
    by (simp add: htbl_def rws_def zip_map_same o_def split_def cong: if_cong)
  have R: "TA.S.tblx j F x P = map (\<lambda>ix j'. if j' = j then Some (P (tat (fst ix) j))
      else map_option (\<lambda>nd. TA.S.lpk F j' (E (tat (fst ix) j') nd)) (fst (snd ix) j')) (zip mems x)"
    by (simp add: TA.S.tblx_def split_def)
  show ?thesis unfolding L R
  proof (rule map_cong[OF refl], rule ext)
    fix ix j'
    assume ix: "ix \<in> set (zip mems x)"
    have "snd ix \<in> set x" by (rule set_zip_rightD[of "fst ix"]) (use ix in simp)
    then have w: "fst (snd ix) j' \<noteq> None \<Longrightarrow> j' < 2 ^ bits" using assms by (auto simp add: wfx_def)
    show "(if j' = j then Some (P (tat (fst ix) j)) else if j' < 2 ^ bits then ?g ix ! j' else None)
        = (if j' = j then Some (P (tat (fst ix) j))
           else map_option (\<lambda>nd. TA.S.lpk F j' (E (tat (fst ix) j') nd)) (fst (snd ix) j'))"
      using w by (cases "fst (snd ix) j'") auto
  qed
qed

lemma hin_hA1:
  assumes "wfx x"
  shows "hin F (hA1 j \<A>1 x P os) = TA.S.A1of j F oth (\<lambda>tb u. hin F (\<A>1 tb u)) x P os"
proof -
  have rw: "hin F (mapG (\<lambda>ix. hrow (fst ix) (fst (snd ix))) (zip mems x)) = Done (rws F x)"
    unfolding rws_def by (rule hin_mapG) (rule hin_hrow)
  show ?thesis unfolding hA1_def TA.S.A1of_def by (simp add: hin_bind rw htbl_tblx[OF assms])
qed

lemma hin_hA2:
  "hin F (hA2 j \<A>2 \<A>3 st ct) = TA.S.A2of j (\<lambda>s c. hin F (\<A>2 s c)) (\<lambda>s r. hin F (\<A>3 s r)) st ct"
  by (simp add: hA2_def TA.S.A2of_def hin_bind split_def if_distrib[where f = "hin F"] cong: if_cong)

lemma wfx_reveal: "wfx (TA.S.reveal j (TA.S.trc j) aux)"
  by (auto simp add: wfx_def TA.S.reveal_def TA.S.trc_def split: if_split_asm)

lemma tblx_msk: "TA.S.tblx j F x (msk j Pf) = TA.S.tblx j F x Pf"
  unfolding TA.S.tblx_def
proof (rule map_cong[OF refl])
  fix ix assume ix: "ix \<in> set (zip mems x)"
  have "fst ix \<in> set mems" by (rule set_zip_leftD[of _ "snd ix"]) (use ix in simp)
  then have m: "msk j Pf (tat (fst ix) j) = Pf (tat (fst ix) j)" by (simp add: msk_def TA.ats_def)
  show "(case ix of (i, xi) \<Rightarrow> \<lambda>j'. if j' = j then Some (msk j Pf (tat i j))
          else map_option (\<lambda>nd. TA.S.lpk F j' (E (tat i j') nd)) (fst xi j'))
      = (case ix of (i, xi) \<Rightarrow> \<lambda>j'. if j' = j then Some (Pf (tat i j))
          else map_option (\<lambda>nd. TA.S.lpk F j' (E (tat i j') nd)) (fst xi j'))"
    using m by (cases ix) (simp cong: if_cong)
qed

lemma A1of_msk: "TA.S.A1of j F oth \<A> x (msk j Pf) os = TA.S.A1of j F oth \<A> x Pf os"
  by (simp add: TA.S.A1of_def tblx_msk)

section \<open>The game on the runs that name ticket j\<close>

text \<open>The hash is a uniformly random function; each stage's hash queries are answered by it.
  The tables carry, for ticket j' of a member, the key and \<open>F (tix j', seed)\<close>.\<close>

definition hadj where
  "hadj j b \<A>1 \<A>2 \<A>3 = bind_spmf (spmf_of_set UNIV) (\<lambda>F.
     TA.S.adj_game j F b oth (\<lambda>tb u. hin F (\<A>1 tb u)) (\<lambda>st ct. hin F (\<A>2 st ct)) (\<lambda>st r. hin F (\<A>3 st r)))"

lemma hadj_leaf:
  assumes j: "j < 2 ^ bits"
  shows "spmf (hadj j b \<A>1 \<A>2 \<A>3) True = spmf (LG.lggm_game j b (hX j \<A>1) (hA2 j \<A>2 \<A>3)) True"
proof -
  have "spmf (hadj j b \<A>1 \<A>2 \<A>3) True
      = spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>F. TA.S.ggm_game F j b
          (\<lambda>aux Pf os. hin F (hR j \<A>1 aux (msk j Pf) os)) (\<lambda>st ct. hin F (hA2 j \<A>2 \<A>3 st ct)))) True"
    unfolding hadj_def
  proof (rule spmf_bind_cong_True)
    fix F :: "'tw \<times> 'dd \<times> 'z \<Rightarrow> 'l"
    let ?A1 = "\<lambda>tb u. hin F (\<A>1 tb u)" and ?A2 = "\<lambda>st ct. hin F (\<A>2 st ct)" and ?A3 = "\<lambda>st r. hin F (\<A>3 st r)"
    have a: "(\<lambda>aux. TA.S.A1of j F oth ?A1 (TA.S.reveal j (TA.S.trc j) aux))
        = (\<lambda>aux Pf os. hin F (hR j \<A>1 aux (msk j Pf) os))"
      by (intro ext) (simp add: hR_def hin_hA1[OF wfx_reveal] A1of_msk)
    have c: "TA.S.A2of j ?A2 ?A3 = (\<lambda>st ct. hin F (hA2 j \<A>2 \<A>3 st ct))"
      by (intro ext) (simp add: hin_hA2)
    have "spmf (TA.S.adj_game j F b oth ?A1 ?A2 ?A3) True
        = spmf (TA.S.leak_game F j (TA.S.tlk j) b (TA.S.A1of j F oth ?A1) (TA.S.A2of j ?A2 ?A3)) True"
      by (rule TA.S.adj_leak[OF j TA.distinct_atoms])
    also have "TA.S.leak_game F j (TA.S.tlk j) b (TA.S.A1of j F oth ?A1) (TA.S.A2of j ?A2 ?A3)
        = TA.S.ggm_game F j b (\<lambda>aux. TA.S.A1of j F oth ?A1 (TA.S.reveal j (TA.S.trc j) aux)) (TA.S.A2of j ?A2 ?A3)"
      by (rule TA.S.leak_ggm) (rule TA.S.trc_tlk[OF j])
    finally show "spmf (TA.S.adj_game j F b oth ?A1 ?A2 ?A3) True
        = spmf (TA.S.ggm_game F j b (\<lambda>aux Pf os. hin F (hR j \<A>1 aux (msk j Pf) os)) (\<lambda>st ct. hin F (hA2 j \<A>2 \<A>3 st ct))) True"
      unfolding a c .
  qed
  also have "\<dots> = spmf (LG.lggm_game j b (hX j \<A>1) (hA2 j \<A>2 \<A>3)) True"
    by (simp add: bridge_ggm hX_def)
  finally show ?thesis .
qed

section \<open>Query counts\<close>

text \<open>\<open>hq_le c H\<close>: H leaves at most c more points in the hash log, beside the derivation oracle
  before or after the challenge. A program with at most c hash queries qualifies
  (\<open>hq_le_bounded\<close>).\<close>

definition hq_le where
  "hq_le c H \<longleftrightarrow> hcnt (LG.P.ro 0) c H \<and> (\<forall>x \<rho>. hcnt (LG.P.ro_at 0 x \<rho>) c H)"

lemma hq_le_bounded: "interaction_bounded_by' isl H c \<Longrightarrow> hq_le c H"
  by (simp add: hq_le_def hcnt_bounded)

lemma hq_le_Done: "hq_le c (Done x)"
  by (simp add: hq_le_def)

lemma hq_le_mono: "hq_le c H \<Longrightarrow> c \<le> d \<Longrightarrow> hq_le d H"
  unfolding hq_le_def by (blast intro: hcnt_mono)

lemma ro_at_agree: "LG.P.ro_at j = LG.P.ro_at 0"
  by (intro ext) (simp add: LG.P.ro_at_def TA.ro_agree[of j])

lemma hq_leD1: "hq_le c H \<Longrightarrow> hcnt (LG.P.ro j) c H"
  by (simp add: hq_le_def TA.ro_agree[of j])

lemma hq_leD2: "hq_le c H \<Longrightarrow> hcnt (LG.P.ro_at j x \<rho>) c H"
  unfolding hq_le_def ro_at_agree[of j] by blast

text \<open>The derivation budget of theory Tickets_Adaptive, for every hash function.\<close>

definition hbud where
  "hbud q \<A>1 \<A>2 \<A>3 \<longleftrightarrow> (\<forall>F. TA.abudget q (\<lambda>tb u. hin F (\<A>1 tb u)) (\<lambda>st ct. hin F (\<A>2 st ct)) (\<lambda>st r. hin F (\<A>3 st r)))"

lemma lrun_hcnt:
  assumes c1: "\<And>Pf os. hcnt (LG.P.ro j) c1 (X' Pf os)"
    and c2: "\<And>st ct x \<rho>. hcnt (LG.P.ro_at j x \<rho>) c2 (Y st ct)"
    and r: "r \<in> set_spmf (LG.lrun j True b X' Y Pe os u F)"
  shows "finite (snd r) \<and> card (snd r) \<le> c1 + c2"
proof -
  from r obtain z where z: "z \<in> set_spmf (exec_gpv (por (hor F) (LG.P.ro j)) (X' (\<lambda>a. (Pe a, u a)) os) ({}, Map.empty))"
    and t: "r \<in> set_spmf (LG.gtail j True b Y Pe u (hor F) z)"
    unfolding LG.lrun_def LG.grun_def by (auto simp add: set_bind_spmf)
  have 1: "card (fst (snd z)) \<le> c1" using hcntD[OF c1 z] by simp
  have c2': "card (fst (snd y)) \<le> c1 + c2"
    if "y \<in> set_spmf (exec_gpv (por (hor F) (LG.P.ro_at j x \<rho>)) (Y st ct) (snd z))" for x \<rho> st ct y
  proof -
    have "y \<in> set_spmf (exec_gpv (por (hor F) (LG.P.ro_at j x \<rho>)) (Y st ct) (fst (snd z), snd (snd z)))"
      using that by simp
    from hcntD[OF c2 this] show ?thesis using 1 by simp
  qed
  have "card (snd r) \<le> c1 + c2"
    using t 1 unfolding LG.gtail_def
    by (auto simp add: set_bind_spmf split: if_split_asm dest!: c2')
  then show ?thesis by simp
qed

lemma hrow_hcnt: "hcnt orc (2 ^ bits) (hrow i f)"
proof -
  have "hcnt orc (length [0..<2 ^ bits] * 1) (hrow i f)"
    unfolding hrow_def
  proof (rule hcnt_mapG)
    fix j'
    show "hcnt orc 1 (case f j' of None \<Rightarrow> Done None
        | Some nd \<Rightarrow> Pause (Inl (tix j', E (tat i j') nd)) (\<lambda>r. Done (Some (ekf (fst (E (tat i j') nd)), projl r))))"
      by (cases "f j'") (simp_all add: hcnt_hash[where c = 0, simplified])
  qed
  then show ?thesis by simp
qed

lemma hA1_hcnt:
  assumes "\<And>tb u. hcnt orc h1 (\<A>1 tb u)"
  shows "hcnt orc (length mems * 2 ^ bits + h1) (hA1 j \<A>1 x P os)"
proof -
  have "hcnt orc (length (zip mems x) * 2 ^ bits) (mapG (\<lambda>ix. hrow (fst ix) (fst (snd ix))) (zip mems x))"
    by (rule hcnt_mapG) (rule hrow_hcnt)
  then have m: "hcnt orc (length mems * 2 ^ bits) (mapG (\<lambda>ix. hrow (fst ix) (fst (snd ix))) (zip mems x))"
    by (rule hcnt_mono) simp
  have "hcnt orc (length mems * 2 ^ bits + (h1 + 0)) (hA1 j \<A>1 x P os)"
    unfolding hA1_def by (rule hcnt_bind[OF m], rule hcnt_bind[OF assms]) simp
  then show ?thesis by simp
qed

lemma hA2_hcnt:
  assumes "\<And>st ct. hcnt orc h2 (\<A>2 st ct)" "\<And>st r. hcnt orc h3 (\<A>3 st r)"
  shows "hcnt orc (h2 + h3) (hA2 j \<A>2 \<A>3 st ct)"
proof -
  obtain j' s x where st: "st = (j', s, x)" by (cases st) auto
  show ?thesis
  proof (cases "j' = j")
    case False
    then show ?thesis by (simp add: st hA2_def)
  next
    case True
    have "hcnt orc (h2 + h3) (bind_gpv (\<A>2 s ct) (\<lambda>r. if TA.S.rel_ok j (fst r) (fst (snd r))
        then \<A>3 (snd (snd r)) (TA.S.rel_of x (fst r) (fst (snd r))) else Done False))"
      by (rule hcnt_bind[OF assms(1)]) (simp add: assms(2))
    then show ?thesis using True by (simp add: st hA2_def)
  qed
qed

lemma hqb:
  assumes bud: "hbud q \<A>1 \<A>2 \<A>3"
    and z: "z \<in> set_spmf (exec_gpv (por (hor F) (LG.P.ro j)) (LG.with_aux j (hX j \<A>1) Pf os) ({}, Map.empty))"
    and y: "y \<in> set_spmf (exec_gpv (por (hor F) (LG.P.ro j)) (hA2 j \<A>2 \<A>3 (snd (snd (snd (fst z)))) ct) (snd z))"
  shows "finite (dom (snd (snd z)) \<union> dom (snd (snd y))) \<and> card (dom (snd (snd z)) \<union> dom (snd (snd y))) \<le> q"
proof -
  let ?A1 = "\<lambda>tb u. hin F (\<A>1 tb u)" and ?A2 = "\<lambda>st ct. hin F (\<A>2 st ct)" and ?A3 = "\<lambda>st r. hin F (\<A>3 st r)"
  have ab: "TA.S.abud j q ?A1 ?A2 ?A3" using bud by (simp add: hbud_def TA.abud_agree)
  have hw: "hin F (LG.with_aux j (hX j \<A>1) Pf os)
      = bind_gpv (lift_spmf (T.auxIF (TA.frs j))) (\<lambda>aux. TA.S.A1of j F oth ?A1 (TA.S.reveal j (TA.S.trc j) aux) Pf os)"
    by (simp add: LG.with_aux_def hX_def hR_def hin_bind hin_hA1[OF wfx_reveal] A1of_msk)
  have "(fst z, snd (snd z)) \<in> set_spmf (exec_gpv (LG.P.ro j) (hin F (LG.with_aux j (hX j \<A>1) Pf os)) Map.empty)"
    unfolding exec_hin[where s = "{}"] using z by (auto intro!: image_eqI[where x = z])
  then obtain aux where z': "(fst z, snd (snd z)) \<in> set_spmf (exec_gpv (LG.P.ro j)
      (TA.S.A1of j F oth ?A1 (TA.S.reveal j (TA.S.trc j) aux) Pf os) Map.empty)"
    unfolding hw by (auto simp add: exec_gpv_bind_lift_spmf set_bind_spmf)
  have "(fst y, snd (snd y)) \<in> set_spmf (exec_gpv (LG.P.ro j) (hin F (hA2 j \<A>2 \<A>3 (snd (snd (snd (fst z)))) ct)) (snd (snd z)))"
    unfolding exec_hin[where s = "fst (snd z)"] using y by (auto intro!: image_eqI[where x = y])
  then have y': "(fst y, snd (snd y)) \<in> set_spmf (exec_gpv (LG.P.ro j)
      (TA.S.A2of j ?A2 ?A3 (snd (snd (snd (fst (fst z, snd (snd z)))))) ct) (snd (fst z, snd (snd z))))"
    by (simp add: hin_hA2)
  from TA.S.derived_budget[OF ab z' y'] show ?thesis by simp
qed

section \<open>The static theorem\<close>

text \<open>The bound for ticket j. \<open>LG.P.rom_bound j\<close> is the bound of \<open>rom_secrecy\<close> for the policy of
  ticket j and the KEM whose public key is the encapsulation key alone. The second term is the
  hiding of the seed leaves: for each challenge bit and each honest member, the chance that the
  hash is asked at that member's seed of ticket j, or that the seed's point collides with
  another listed one. The last two are the forest terms of theory GGM.\<close>

definition hbound where
  "hbound j q qH \<A>1 \<A>2 \<A>3 = LG.P.rom_bound j q (LG.W1 j (LG.with_aux j (hX j \<A>1))) (LG.W2 (hA2 j \<A>2 \<A>3))
     + 2 * (real (length mems) * (real (length mems + length cmems + (length mems * 2 ^ bits + qH)) / real CARD('z)))
     + T.gbF (TA.frs j) (LG.lggm_dist j True (hX j \<A>1) (hA2 j \<A>2 \<A>3))
     + T.gbF (TA.frs j) (LG.lggm_dist j False (hX j \<A>1) (hA2 j \<A>2 \<A>3))"

lemma length_hs: "length (LG.hs j) \<le> length mems"
proof -
  have "filter (\<lambda>a. a \<notin> TA.opn j) (map (\<lambda>i. tat i j) cmems) = []"
    by (auto simp add: filter_empty_conv TA.opn_def)
  then have "length (filter (\<lambda>a. a \<notin> TA.opn j) (TA.ats j)) \<le> length mems"
    using length_filter_le[of "\<lambda>a. a \<notin> TA.opn j" "map (\<lambda>i. tat i j) mems"] by (simp add: TA.ats_def)
  moreover have "length (LG.hs j) \<le> length (filter (\<lambda>a. a \<notin> TA.opn j) (TA.ats j))"
    unfolding LG.hs_def by (rule length_remdups_leq)
  ultimately show ?thesis by linarith
qed

theorem hticket_static:
  assumes j: "j < 2 ^ bits"
    and l1: "\<And>tb u. lossless_gpv \<I>_full (\<A>1 tb u)"
    and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and l3: "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
    and h1: "\<And>tb u. hq_le h1 (\<A>1 tb u)" and h2: "\<And>st ct. hq_le h2 (\<A>2 st ct)" and h3: "\<And>st r. hq_le h3 (\<A>3 st r)"
    and bud: "hbud q \<A>1 \<A>2 \<A>3"
  shows "\<bar>spmf (hadj j True \<A>1 \<A>2 \<A>3) True - spmf (hadj j False \<A>1 \<A>2 \<A>3) True\<bar>
     \<le> hbound j q (h1 + h2 + h3) \<A>1 \<A>2 \<A>3"
proof -
  let ?qH = "length mems * 2 ^ bits + (h1 + h2 + h3)"
  have ro0: "LG.P.ro j = LG.P.ro 0" by (rule TA.ro_agree)
  have L: "LG.lggm_adv j (hX j \<A>1) (hA2 j \<A>2 \<A>3)
      \<le> LG.P.rom_bound j q (LG.W1 j (LG.with_aux j (hX j \<A>1))) (LG.W2 (hA2 j \<A>2 \<A>3))
        + 2 * (real (length (LG.hs j)) * (real (length (TA.ats j) + ?qH) / real CARD('z)))
        + T.gbF (TA.frs j) (LG.lggm_dist j True (hX j \<A>1) (hA2 j \<A>2 \<A>3))
        + T.gbF (TA.frs j) (LG.lggm_dist j False (hX j \<A>1) (hA2 j \<A>2 \<A>3))"
  proof (rule LG.leaf_ggm_secrecy)
    show "lossless_gpv \<I>_full (LG.with_aux j (hX j \<A>1) P os)" for P os
      by (auto simp add: LG.with_aux_def hX_def hR_def hA1_def hrow_def l1 T.lossless_auxIF[OF ll_node]
          intro!: lossless_mapG split: option.split)
    show "lossless_gpv \<I>_full (hA2 j \<A>2 \<A>3 st ct)" for st ct
      by (auto simp add: hA2_def l2 l3 split: prod.split)
    show "finite (snd r) \<and> card (snd r) \<le> ?qH"
      if "r \<in> set_spmf (LG.lrun j True b (LG.with_aux j (hX j \<A>1)) (hA2 j \<A>2 \<A>3) Pe os u F)" for b Pe os u F r
    proof -
      have a: "hcnt (LG.P.ro j) (0 + (length mems * 2 ^ bits + h1)) (LG.with_aux j (hX j \<A>1) Pf os')" for Pf os'
        unfolding LG.with_aux_def hX_def hR_def
        by (rule hcnt_bind[OF hcnt_lift], rule hA1_hcnt, rule hq_leD1, rule h1)
      have c: "hcnt (LG.P.ro_at j x \<rho>) (h2 + h3) (hA2 j \<A>2 \<A>3 st ct)" for st ct x \<rho>
        by (rule hA2_hcnt) (rule hq_leD2, rule h2, rule hq_leD2, rule h3)
      have "finite (snd r) \<and> card (snd r) \<le> (0 + (length mems * 2 ^ bits + h1)) + (h2 + h3)"
        by (rule lrun_hcnt[OF a c that])
      then show ?thesis by simp
    qed
    show "finite (dom (snd (snd z)) \<union> dom (snd (snd y))) \<and> card (dom (snd (snd z)) \<union> dom (snd (snd y))) \<le> q"
      if "z \<in> set_spmf (exec_gpv (por (hor F) (LG.P.ro j)) (LG.with_aux j (hX j \<A>1) (\<lambda>a. (Pe a, u a)) os) ({}, Map.empty))"
        and "y \<in> set_spmf (exec_gpv (por (hor F) (LG.P.ro j)) (hA2 j \<A>2 \<A>3 (snd (snd (snd (fst z)))) ct) (snd z))"
      for Pe os u F z ct y
      by (rule hqb[OF bud that])
  qed
  have la: "length (TA.ats j) = length mems + length cmems" by (simp add: TA.ats_def)
  have m: "real (length (LG.hs j)) * (real (length (TA.ats j) + ?qH) / real CARD('z))
      \<le> real (length mems) * (real (length mems + length cmems + ?qH) / real CARD('z))"
    unfolding la by (rule mult_right_mono) (use length_hs[of j] in simp_all)
  show ?thesis
    unfolding hadj_leaf[OF j] hbound_def using L m by (simp add: LG.lggm_adv_def)
qed

section \<open>The ticket chosen by the adversary\<close>

definition hatk_game where
  "hatk_game b \<A>1 \<A>2 \<A>3 = bind_spmf (spmf_of_set UNIV) (\<lambda>F.
     TA.atk_game F b (\<lambda>tb u. hin F (\<A>1 tb u)) (\<lambda>st ct. hin F (\<A>2 st ct)) (\<lambda>st r. hin F (\<A>3 st r)))"

definition hatk_adv where
  "hatk_adv \<A>1 \<A>2 \<A>3 = \<bar>spmf (hatk_game True \<A>1 \<A>2 \<A>3) True - spmf (hatk_game False \<A>1 \<A>2 \<A>3) True\<bar>"

lemma hatk_split:
  "spmf (hatk_game b \<A>1 \<A>2 \<A>3) True = (\<Sum>j<2 ^ bits. spmf (hadj j b \<A>1 \<A>2 \<A>3) True)"
  unfolding hatk_game_def hadj_def by (rule spmf_bind_sum) (rule TA.atk_split)

theorem hticket_adaptive_secrecy:
  assumes l1: "\<And>tb u. lossless_gpv \<I>_full (\<A>1 tb u)"
    and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and l3: "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
    and h1: "\<And>tb u. hq_le h1 (\<A>1 tb u)" and h2: "\<And>st ct. hq_le h2 (\<A>2 st ct)" and h3: "\<And>st r. hq_le h3 (\<A>3 st r)"
    and bud: "hbud q \<A>1 \<A>2 \<A>3"
  shows "hatk_adv \<A>1 \<A>2 \<A>3 \<le> (\<Sum>j<2 ^ bits. hbound j q (h1 + h2 + h3) \<A>1 \<A>2 \<A>3)"
proof -
  have "hatk_adv \<A>1 \<A>2 \<A>3
      = \<bar>\<Sum>j<2 ^ bits. (spmf (hadj j True \<A>1 \<A>2 \<A>3) True - spmf (hadj j False \<A>1 \<A>2 \<A>3) True)\<bar>"
    by (simp add: hatk_adv_def hatk_split sum_subtractf)
  also have "\<dots> \<le> (\<Sum>j<2 ^ bits. \<bar>spmf (hadj j True \<A>1 \<A>2 \<A>3) True - spmf (hadj j False \<A>1 \<A>2 \<A>3) True\<bar>)"
    by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>j<2 ^ bits. hbound j q (h1 + h2 + h3) \<A>1 \<A>2 \<A>3)"
  proof (rule sum_mono)
    fix j assume "j \<in> {..<(2::nat) ^ bits}"
    then have j: "j < 2 ^ bits" by simp
    show "\<bar>spmf (hadj j True \<A>1 \<A>2 \<A>3) True - spmf (hadj j False \<A>1 \<A>2 \<A>3) True\<bar> \<le> hbound j q (h1 + h2 + h3) \<A>1 \<A>2 \<A>3"
      by (rule hticket_static[OF j l1 l2 l3 h1 h2 h3 bud])
  qed
  finally show ?thesis .
qed

text \<open>The derivation budget from per-stage counts, as in theory Tickets_Multi.\<close>

lemma hbud_adds:
  assumes a1: "\<And>F tb u. adds (LG.P.ro 0) c1 (hin F (\<A>1 tb u))"
    and a2: "\<And>F st ct. adds (LG.P.ro 0) c2 (hin F (\<A>2 st ct))"
    and a3: "\<And>F st r. adds (LG.P.ro 0) c3 (hin F (\<A>3 st r))"
    and q: "c1 + c2 + c3 \<le> q"
  shows "hbud q \<A>1 \<A>2 \<A>3"
  unfolding hbud_def
proof
  fix F
  show "TA.abudget q (\<lambda>tb u. hin F (\<A>1 tb u)) (\<lambda>st ct. hin F (\<A>2 st ct)) (\<lambda>st r. hin F (\<A>3 st r))"
    by (rule TA.abudget_adds[OF a1[of F] a2[of F] a3[of F] q])
qed

section \<open>Several challenges\<close>

text \<open>
  The game of theory Tickets_Multi with the hash as an oracle: n + 1 challenges, each to a
  ticket the adversary names after it has seen the earlier ciphertexts, all sealed left or all
  right; then the resolution, the releases and the kept states.

  The reductions are those of Tickets_Multi, as programs with both oracles. A reduction that
  seals a challenge itself needs the key function a sender holds. Theory Tickets_Multi reads
  it from the tables and gives every unlisted atom the key of an undefined seed (\<open>S.pkt\<close>); the
  label in that key is the hash at one fixed point, which the reduction here asks for. The
  header does not read it; the query is there so that the two programs are equal, and it is
  counted in the bound (one per sealed challenge).
\<close>

definition hpkt where
  "hpkt j dl tb ctx a = (if a \<in> TA.opn j then rkeys ctx a
     else case map_of (zip (map (\<lambda>i. tat i j) mems) tb) a of None \<Rightarrow> (fst (kg undefined), dl) | Some rw \<Rightarrow> the (rw j))"

lemma hpkt_pkt: "hpkt j (F (tix j, undefined)) tb ctx = TA.S.pkt j F tb ctx"
  by (rule ext) (simp only: hpkt_def TA.S.pkt_def TA.S.K.kem_pk_def fst_conv)

definition hseal where
  "hseal j b tb ctx m0 m1 = Pause (Inl (tix j, undefined :: 'dd \<times> 'z)) (\<lambda>r. bind_gpv (lift_spmf (spmf_of_set UNIV)) (\<lambda>K.
     Pause (Inr (K, digest (header (TA.fm j, hpkt j (projl r) tb ctx) ctx)))
       (\<lambda>\<rho>. Done (TA.S.enc_with j (hpkt j (projl r) tb ctx) ctx K (projr \<rho>) (if b then m0 else m1)))))"

lemma hin_hseal: "hin F (hseal j b tb ctx m0 m1) = TA.S.sealg j b (TA.S.pkt j F tb ctx) ctx m0 m1"
  by (simp add: hseal_def TA.S.sealg_def hin_bind hpkt_pkt)

definition hstep where
  "hstep bs tb i js r k bad = (case r of (j, ctx, m0, m1, st) \<Rightarrow>
     if j < 2 ^ bits \<and> valid_msgs m0 m1 then bind_gpv (hseal j (bs i) tb ctx m0 m1) (k (j # js) st) else bad)"

primrec hadv where
  "hadv 0 bs tb \<A>c i js r = Done (Some (js, r))"
| "hadv (Suc m) bs tb \<A>c i js r
     = hstep bs tb i js r (\<lambda>js' st ct. bind_gpv (\<A>c st ct) (hadv m bs tb \<A>c (Suc i) js')) (Done None)"

primrec haft where
  "haft 0 bs tb \<A>c fin bad i js st ct = fin js st ct"
| "haft (Suc n) bs tb \<A>c fin bad i js st ct
     = bind_gpv (\<A>c st ct) (\<lambda>r. hstep bs tb (Suc i) js r (haft n bs tb \<A>c fin bad (Suc i)) bad)"

definition hB1 where
  "hB1 k bs \<A>1 \<A>c tb u = bind_gpv (\<A>1 tb u) (\<lambda>r. bind_gpv (hadv k bs tb \<A>c 0 [] r) (\<lambda>x. Done (TA.kreq tb x)))"

definition hB2 where
  "hB2 m k bs \<A>c \<A>2 s ct = (case s of (tb, js, st) \<Rightarrow> haft m bs tb \<A>c (TA.fin2 \<A>2) TA.bad2 k js st ct)"

lemma hin_hstep:
  "hin F (hstep bs tb i js r k bad) = TA.step F bs tb i js r (\<lambda>js st ct. hin F (k js st ct)) (hin F bad)"
  by (simp add: hstep_def TA.step_def split_def hin_bind hin_hseal)

lemma hin_hadv:
  "hin F (hadv m bs tb \<A>c i js r) = TA.adv F m bs tb (\<lambda>st ct. hin F (\<A>c st ct)) i js r"
  by (induction m arbitrary: i js r) (simp_all add: hin_hstep hin_bind)

lemma hin_haft:
  assumes "\<And>js st ct. hin F (fin js st ct) = fin' js st ct" "hin F bad = bad'"
  shows "hin F (haft n bs tb \<A>c fin bad i js st ct) = TA.aft F n bs tb (\<lambda>st ct. hin F (\<A>c st ct)) fin' bad' i js st ct"
  by (induction n arbitrary: i js st ct) (simp_all add: hin_hstep hin_bind assms)

lemma hin_fin2: "hin F (TA.fin2 \<A>2 js st ct) = TA.fin2 (\<lambda>st ct. hin F (\<A>2 st ct)) js st ct"
  by (simp add: TA.fin2_def hin_bind)

lemma hin_bad2: "hin F TA.bad2 = TA.bad2"
  by (simp add: TA.bad2_def)

lemma hin_hB1:
  "hin F (hB1 k bs \<A>1 \<A>c tb u) = TA.B1 F k bs (\<lambda>tb u. hin F (\<A>1 tb u)) (\<lambda>st ct. hin F (\<A>c st ct)) tb u"
  by (simp add: hB1_def TA.B1_def hin_bind hin_hadv)

lemma hin_hB2:
  "hin F (hB2 m k bs \<A>c \<A>2 s ct) = TA.B2 F m k bs (\<lambda>st ct. hin F (\<A>c st ct)) (\<lambda>st ct. hin F (\<A>2 st ct)) s ct"
  by (simp add: hB2_def TA.B2_def split_def hin_haft[OF hin_fin2 hin_bad2])

lemma hin_B3: "hin F (TA.B3 \<A>3 s rel) = TA.B3 (\<lambda>st r. hin F (\<A>3 st r)) s rel"
  by (simp add: TA.B3_def split_def)

definition hmatk_game where
  "hmatk_game bs n \<A>1 \<A>c \<A>2 \<A>3 = bind_spmf (spmf_of_set UNIV) (\<lambda>F.
     TA.matk_game F bs n (\<lambda>tb u. hin F (\<A>1 tb u)) (\<lambda>st ct. hin F (\<A>c st ct)) (\<lambda>st ct. hin F (\<A>2 st ct))
       (\<lambda>st r. hin F (\<A>3 st r)))"

definition hmatk_adv where
  "hmatk_adv n \<A>1 \<A>c \<A>2 \<A>3 = \<bar>spmf (hmatk_game (\<lambda>_. True) n \<A>1 \<A>c \<A>2 \<A>3) True
     - spmf (hmatk_game (\<lambda>_. False) n \<A>1 \<A>c \<A>2 \<A>3) True\<bar>"

lemma hhyb_game:
  assumes "k \<le> n"
  shows "hmatk_game (bs(k := b)) n \<A>1 \<A>c \<A>2 \<A>3
     = hatk_game b (hB1 k bs \<A>1 \<A>c) (hB2 (n - k) k bs \<A>c \<A>2) (TA.B3 \<A>3)"
  unfolding hmatk_game_def hatk_game_def by (simp add: TA.hyb_game[OF assms] hin_hB1 hin_hB2 hin_B3)

lemma hmatk_cong:
  assumes "\<And>i. i \<le> n \<Longrightarrow> bs i = bs' i"
  shows "hmatk_game bs n \<A>1 \<A>c \<A>2 \<A>3 = hmatk_game bs' n \<A>1 \<A>c \<A>2 \<A>3"
proof -
  have e: "TA.mprog F bs n tb u rl A1 Ac A2 A3 = TA.mprog F bs' n tb u rl A1 Ac A2 A3" for F tb u rl A1 Ac A2 A3
    by (rule TA.mprog_cong) (rule assms)
  show ?thesis by (simp only: hmatk_game_def TA.matk_game_def e)
qed

theorem hmulti_hybrid:
  "hmatk_adv n \<A>1 \<A>c \<A>2 \<A>3
   \<le> (\<Sum>k<Suc n. hatk_adv (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3))"
proof -
  let ?H = "\<lambda>k. spmf (hmatk_game (\<lambda>i. i < k) n \<A>1 \<A>c \<A>2 \<A>3) True"
  have top: "hmatk_game (\<lambda>_. True) n \<A>1 \<A>c \<A>2 \<A>3 = hmatk_game (\<lambda>i. i < Suc n) n \<A>1 \<A>c \<A>2 \<A>3"
    by (rule hmatk_cong) simp
  have bot: "hmatk_game (\<lambda>_. False) n \<A>1 \<A>c \<A>2 \<A>3 = hmatk_game (\<lambda>i. i < 0) n \<A>1 \<A>c \<A>2 \<A>3" by simp
  have stp: "\<bar>?H k - ?H (Suc k)\<bar>
      = hatk_adv (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3)" if "k \<le> n" for k
  proof -
    have u1: "(\<lambda>i. i < k)(k := True) = (\<lambda>i. i < Suc k)" by (auto simp add: fun_eq_iff)
    have u0: "(\<lambda>i. i < k)(k := False) = (\<lambda>i. i < k)" by (auto simp add: fun_eq_iff)
    have "hmatk_game ((\<lambda>i. i < k)(k := True)) n \<A>1 \<A>c \<A>2 \<A>3
        = hatk_game True (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3)"
      by (rule hhyb_game[OF that])
    then have s: "?H (Suc k) = spmf (hatk_game True (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3)) True"
      by (simp only: u1)
    have "hmatk_game ((\<lambda>i. i < k)(k := False)) n \<A>1 \<A>c \<A>2 \<A>3
        = hatk_game False (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3)"
      by (rule hhyb_game[OF that])
    then have z: "?H k = spmf (hatk_game False (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3)) True"
      by (simp only: u0)
    show ?thesis unfolding s z hatk_adv_def by (rule abs_minus_commute)
  qed
  have "hmatk_adv n \<A>1 \<A>c \<A>2 \<A>3 = \<bar>?H (Suc n) - ?H 0\<bar>"
    by (simp only: hmatk_adv_def top bot)
  also have "\<dots> = \<bar>?H 0 - ?H (Suc n)\<bar>" by (rule abs_minus_commute)
  also have "\<dots> \<le> (\<Sum>k<Suc n. \<bar>?H k - ?H (Suc k)\<bar>)" by (rule telescope_abs)
  also have "\<dots> = (\<Sum>k<Suc n. hatk_adv (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3))"
    by (rule sum.cong[OF refl], rule stp) simp
  finally show ?thesis .
qed

subsection \<open>The premises of the single-challenge theorem, for the reductions\<close>

lemma hseal_lossless: "lossless_gpv \<I>_full (hseal j b tb ctx m0 m1)"
  by (simp add: hseal_def)

lemma hstep_lossless:
  assumes "\<And>js st ct. lossless_gpv \<I>_full (k js st ct)" "lossless_gpv \<I>_full bad"
  shows "lossless_gpv \<I>_full (hstep bs tb i js r k bad)"
  by (auto simp add: hstep_def hseal_lossless assms split: prod.split)

lemma hadv_lossless:
  assumes "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
  shows "lossless_gpv \<I>_full (hadv m bs tb \<A>c i js r)"
proof (induction m arbitrary: i js r)
  case 0
  show ?case by simp
next
  case (Suc m)
  have "lossless_gpv \<I>_full (bind_gpv (\<A>c st ct) (hadv m bs tb \<A>c (Suc i) js'))" for js' st ct
    by (simp add: assms Suc.IH)
  then show ?case unfolding hadv.simps by (intro hstep_lossless) simp_all
qed

lemma haft_lossless:
  assumes "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)" "\<And>js st ct. lossless_gpv \<I>_full (fin js st ct)"
    "lossless_gpv \<I>_full bad"
  shows "lossless_gpv \<I>_full (haft n bs tb \<A>c fin bad i js st ct)"
proof (induction n arbitrary: i js st ct)
  case 0
  show ?case by (simp add: assms(2))
next
  case (Suc n)
  have "lossless_gpv \<I>_full (hstep bs tb (Suc i) js r (haft n bs tb \<A>c fin bad (Suc i)) bad)" for r
    by (rule hstep_lossless) (rule Suc.IH, rule assms(3))
  then show ?case by (simp add: assms(1))
qed

lemma hB1_lossless:
  assumes "\<And>tb u. lossless_gpv \<I>_full (\<A>1 tb u)" "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
  shows "lossless_gpv \<I>_full (hB1 k bs \<A>1 \<A>c tb u)"
  by (simp add: hB1_def assms hadv_lossless)

lemma hB2_lossless:
  assumes "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)" "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
  shows "lossless_gpv \<I>_full (hB2 m k bs \<A>c \<A>2 s ct)"
proof -
  obtain tb js st where s: "s = (tb, js, st)" by (cases s)
  show ?thesis unfolding s hB2_def prod.case
    by (rule haft_lossless) (simp_all add: assms TA.fin2_def TA.bad2_def)
qed

lemma hseal_hcnt: "hcnt orc 1 (hseal j b tb ctx m0 m1)"
proof -
  have "hcnt orc (Suc (0 + 0)) (hseal j b tb ctx m0 m1)"
    unfolding hseal_def by (rule hcnt_hash, rule hcnt_bind[OF hcnt_lift], rule hcnt_query, simp)
  then show ?thesis by simp
qed

lemma hstep_hcnt:
  assumes k: "\<And>js st ct. hcnt orc c (k js st ct)" and bad: "hcnt orc 0 bad"
  shows "hcnt orc (Suc c) (hstep bs tb i js r k bad)"
proof -
  obtain j ctx m0 m1 st where r: "r = (j, ctx, m0, m1, st)" by (cases r)
  have "hcnt orc (1 + c) (bind_gpv (hseal j (bs i) tb ctx m0 m1) (k (j # js) st))"
    by (rule hcnt_bind) (rule hseal_hcnt, rule k)
  moreover have "hcnt orc (Suc c) bad" by (rule hcnt_mono[OF bad]) simp
  ultimately show ?thesis unfolding r by (simp add: hstep_def)
qed

lemma hadv_hcnt:
  assumes c: "\<And>st ct. hcnt orc hc (\<A>c st ct)"
  shows "hcnt orc (m * Suc hc) (hadv m bs tb \<A>c i js r)"
proof (induction m arbitrary: i js r)
  case 0
  show ?case by simp
next
  case (Suc m)
  have h: "hcnt orc (hc + m * Suc hc) (bind_gpv (\<A>c st ct) (hadv m bs tb \<A>c (Suc i) js'))" for js' st ct
    by (rule hcnt_bind) (rule c, rule Suc.IH)
  have "hcnt orc (Suc (hc + m * Suc hc))
      (hstep bs tb i js r (\<lambda>js' st ct. bind_gpv (\<A>c st ct) (hadv m bs tb \<A>c (Suc i) js')) (Done None))"
    by (rule hstep_hcnt) (rule h, simp)
  moreover have "Suc m * Suc hc = Suc (hc + m * Suc hc)" by simp
  ultimately show ?case by (simp only: hadv.simps)
qed

lemma haft_hcnt:
  assumes c: "\<And>st ct. hcnt orc hc (\<A>c st ct)"
    and f: "\<And>js st ct. hcnt orc cf (fin js st ct)" and b: "hcnt orc 0 bad"
  shows "hcnt orc (n * Suc hc + cf) (haft n bs tb \<A>c fin bad i js st ct)"
proof (induction n arbitrary: i js st ct)
  case 0
  show ?case by (simp add: f)
next
  case (Suc n)
  have h: "hcnt orc (Suc (n * Suc hc + cf)) (hstep bs tb (Suc i) js r (haft n bs tb \<A>c fin bad (Suc i)) bad)" for r
    by (rule hstep_hcnt) (rule Suc.IH, rule b)
  have "hcnt orc (hc + Suc (n * Suc hc + cf))
      (bind_gpv (\<A>c st ct) (\<lambda>r. hstep bs tb (Suc i) js r (haft n bs tb \<A>c fin bad (Suc i)) bad))"
    by (rule hcnt_bind) (rule c, rule h)
  then show ?case by (simp add: algebra_simps)
qed

lemma hB1_hcnt:
  assumes "\<And>tb u. hcnt orc h1 (\<A>1 tb u)" "\<And>st ct. hcnt orc hc (\<A>c st ct)"
  shows "hcnt orc (h1 + k * Suc hc) (hB1 k bs \<A>1 \<A>c tb u)"
proof -
  have "hcnt orc (h1 + (k * Suc hc + 0)) (hB1 k bs \<A>1 \<A>c tb u)"
    unfolding hB1_def
    by (rule hcnt_bind, rule assms(1), rule hcnt_bind, rule hadv_hcnt, rule assms(2), simp)
  then show ?thesis by simp
qed

lemma hB2_hcnt:
  assumes "\<And>st ct. hcnt orc hc (\<A>c st ct)" "\<And>st ct. hcnt orc h2 (\<A>2 st ct)"
  shows "hcnt orc (m * Suc hc + h2) (hB2 m k bs \<A>c \<A>2 s ct)"
proof -
  obtain tb js st where s: "s = (tb, js, st)" by (cases s)
  have f: "hcnt orc (h2 + 0) (TA.fin2 \<A>2 js st ct)" for js st ct
    unfolding TA.fin2_def by (rule hcnt_bind) (rule assms(2), simp)
  have "hcnt orc (m * Suc hc + (h2 + 0)) (haft m bs tb \<A>c (TA.fin2 \<A>2) TA.bad2 k js st ct)"
    by (rule haft_hcnt[OF assms(1) f]) (simp add: TA.bad2_def)
  then show ?thesis unfolding s hB2_def prod.case by simp
qed

lemma B3_hcnt:
  assumes "\<And>st r. hcnt orc h3 (\<A>3 st r)"
  shows "hcnt orc h3 (TA.B3 \<A>3 s r)"
proof -
  obtain flag st2 where s: "s = (flag, st2)" by (cases s)
  show ?thesis unfolding s TA.B3_def prod.case by (cases flag) (simp_all add: assms)
qed

lemma hB1_hq:
  assumes "\<And>tb u. hq_le h1 (\<A>1 tb u)" "\<And>st ct. hq_le hc (\<A>c st ct)"
  shows "hq_le (h1 + k * Suc hc) (hB1 k bs \<A>1 \<A>c tb u)"
  unfolding hq_le_def
proof (intro conjI allI)
  show "hcnt (LG.P.ro 0) (h1 + k * Suc hc) (hB1 k bs \<A>1 \<A>c tb u)"
    by (rule hB1_hcnt; rule hq_leD1[where j = 0]; rule assms)
  show "hcnt (LG.P.ro_at 0 x \<rho>) (h1 + k * Suc hc) (hB1 k bs \<A>1 \<A>c tb u)" for x \<rho>
    by (rule hB1_hcnt; rule hq_leD2[where j = 0]; rule assms)
qed

lemma hB2_hq:
  assumes "\<And>st ct. hq_le hc (\<A>c st ct)" "\<And>st ct. hq_le h2 (\<A>2 st ct)"
  shows "hq_le (m * Suc hc + h2) (hB2 m k bs \<A>c \<A>2 s ct)"
  unfolding hq_le_def
proof (intro conjI allI)
  show "hcnt (LG.P.ro 0) (m * Suc hc + h2) (hB2 m k bs \<A>c \<A>2 s ct)"
    by (rule hB2_hcnt; rule hq_leD1[where j = 0]; rule assms)
  show "hcnt (LG.P.ro_at 0 x \<rho>) (m * Suc hc + h2) (hB2 m k bs \<A>c \<A>2 s ct)" for x \<rho>
    by (rule hB2_hcnt; rule hq_leD2[where j = 0]; rule assms)
qed

lemma B3_hq:
  assumes "\<And>st r. hq_le h3 (\<A>3 st r)"
  shows "hq_le h3 (TA.B3 \<A>3 s r)"
  unfolding hq_le_def
proof (intro conjI allI)
  show "hcnt (LG.P.ro 0) h3 (TA.B3 \<A>3 s r)"
    by (rule B3_hcnt; rule hq_leD1[where j = 0]; rule assms)
  show "hcnt (LG.P.ro_at 0 x \<rho>) h3 (TA.B3 \<A>3 s r)" for x \<rho>
    by (rule B3_hcnt; rule hq_leD2[where j = 0]; rule assms)
qed

lemma hB_hbud:
  assumes kn: "k \<le> n"
    and a1: "\<And>F tb u. adds (LG.P.ro 0) q1 (hin F (\<A>1 tb u))" and ac: "\<And>F st ct. adds (LG.P.ro 0) qc (hin F (\<A>c st ct))"
    and a2: "\<And>F st ct. adds (LG.P.ro 0) q2 (hin F (\<A>2 st ct))" and a3: "\<And>F st r. adds (LG.P.ro 0) q3 (hin F (\<A>3 st r))"
  shows "hbud (q1 + n * Suc qc + q2 + q3) (hB1 k bs \<A>1 \<A>c) (hB2 (n - k) k bs \<A>c \<A>2) (TA.B3 \<A>3)"
  unfolding hbud_def
proof
  fix F
  have "TA.abudget (q1 + n * Suc qc + q2 + q3)
      (TA.B1 F k bs (\<lambda>tb u. hin F (\<A>1 tb u)) (\<lambda>st ct. hin F (\<A>c st ct)))
      (TA.B2 F (n - k) k bs (\<lambda>st ct. hin F (\<A>c st ct)) (\<lambda>st ct. hin F (\<A>2 st ct)))
      (TA.B3 (\<lambda>st r. hin F (\<A>3 st r)))"
    by (rule TA.B_budget[OF kn a1[of F] ac[of F] a2[of F] a3[of F]])
  then show "TA.abudget (q1 + n * Suc qc + q2 + q3) (\<lambda>tb u. hin F (hB1 k bs \<A>1 \<A>c tb u))
      (\<lambda>st ct. hin F (hB2 (n - k) k bs \<A>c \<A>2 st ct)) (\<lambda>st r. hin F (TA.B3 \<A>3 st r))"
    by (simp add: hin_hB1 hin_hB2 hin_B3)
qed

text \<open>
  Ticket secrecy for n + 1 challenge ciphertexts, the seed leaves hashed by a random oracle.
  Every stage is lossless. Stage 1 asks at most h1 hash queries and adds at most q1 points to
  the derivation table, each later request hc and qc, the resolution h2 and q2, the guess h3 and
  q3. The bound is the single-challenge bound \<open>hbound\<close>, once per challenge and ticket.
\<close>

theorem hticket_multi_secrecy:
  assumes l1: "\<And>tb u. lossless_gpv \<I>_full (\<A>1 tb u)"
    and lc: "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
    and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and l3: "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
    and h1: "\<And>tb u. hq_le h1 (\<A>1 tb u)" and hc: "\<And>st ct. hq_le hc (\<A>c st ct)"
    and h2: "\<And>st ct. hq_le h2 (\<A>2 st ct)" and h3: "\<And>st r. hq_le h3 (\<A>3 st r)"
    and a1: "\<And>F tb u. adds (LG.P.ro 0) q1 (hin F (\<A>1 tb u))" and ac: "\<And>F st ct. adds (LG.P.ro 0) qc (hin F (\<A>c st ct))"
    and a2: "\<And>F st ct. adds (LG.P.ro 0) q2 (hin F (\<A>2 st ct))" and a3: "\<And>F st r. adds (LG.P.ro 0) q3 (hin F (\<A>3 st r))"
  shows "hmatk_adv n \<A>1 \<A>c \<A>2 \<A>3
   \<le> (\<Sum>k<Suc n. \<Sum>j<2 ^ bits. hbound j (q1 + n * Suc qc + q2 + q3) (h1 + n * Suc hc + h2 + h3)
         (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3))"
proof -
  have "hmatk_adv n \<A>1 \<A>c \<A>2 \<A>3
      \<le> (\<Sum>k<Suc n. hatk_adv (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3))"
    by (rule hmulti_hybrid)
  also have "\<dots> \<le> (\<Sum>k<Suc n. \<Sum>j<2 ^ bits. hbound j (q1 + n * Suc qc + q2 + q3) (h1 + n * Suc hc + h2 + h3)
         (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3))"
  proof (rule sum_mono)
    fix k assume "k \<in> {..<Suc n}"
    then have kn: "k \<le> n" by simp
    have "k * Suc hc + (n - k) * Suc hc = n * Suc hc" using kn by (simp add: add_mult_distrib[symmetric])
    then have e: "(h1 + k * Suc hc) + ((n - k) * Suc hc + h2) + h3 = h1 + n * Suc hc + h2 + h3" by simp
    have "hatk_adv (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3)
        \<le> (\<Sum>j<2 ^ bits. hbound j (q1 + n * Suc qc + q2 + q3) ((h1 + k * Suc hc) + ((n - k) * Suc hc + h2) + h3)
         (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3))"
      by (rule hticket_adaptive_secrecy[OF hB1_lossless[OF l1 lc] hB2_lossless[OF lc l2] TA.B3_lossless[OF l3]
            hB1_hq[OF h1 hc] hB2_hq[OF hc h2] B3_hq[OF h3] hB_hbud[OF kn a1 ac a2 a3]])
    then show "hatk_adv (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3)
        \<le> (\<Sum>j<2 ^ bits. hbound j (q1 + n * Suc qc + q2 + q3) (h1 + n * Suc hc + h2 + h3)
         (hB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (hB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (TA.B3 \<A>3))"
      by (simp only: e)
  qed
  finally show ?thesis .
qed

text \<open>The premises of the three theorems hold for the stages that ask nothing.\<close>

lemma hash_premises_met:
  "lossless_gpv \<I>_full (Done x :: ('r, 'o, 'i) gpv)" "hq_le 0 (Done y)" "adds (LG.P.ro 0) 0 (hin F (Done w))"
  by (simp_all add: hq_le_Done adds_Done)

end

section \<open>Instance\<close>

text \<open>The instance of theory Tickets_Adaptive with a seed (d, z), z a bit, and the ticket's parity
  as the tweak: two members under a two-of-two policy, the second corrupted, one-bit outcome,
  two tickets.\<close>

interpretation ex_hash: ticket_hash "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ((), ())" "return_spmf ()" "\<lambda>(_ :: bool \<times> nat) (_ :: unit). ((), False)"
  "\<lambda>_. ()" "\<lambda>_. ()" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "Gate 2 [Atom False, Atom True]" "[False]" "[True]" Pair
  "\<lambda>(_ :: unit) (_ :: bool \<times> nat). ((), ())"
  "\<lambda>(_ :: (bool \<times> nat) formula \<times> (bool \<times> nat \<Rightarrow> unit \<times> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>_ _ _ (x :: unit \<Rightarrow> gf3329). x"
  "\<lambda>_ _ (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "[]" "[True]" 1 "\<lambda>j :: nat. even j"
  "\<lambda>(_ :: bool) (_ :: unit list) (_ :: unit list). ()"
  by unfold_locales
    (auto simp add: sat_Gate leaf_paths_Gate inj_on_def numeral_2_eq_2 less_Suc_eq tk_pt_inj tk_pt_nz)

end
