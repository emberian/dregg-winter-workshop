theory Round_Joint_Sim
  imports Round_Joint_Step
begin

text \<open>
  The layer step of theory \<open>Round_Joint\<close>, part 2: the joint game, restricted to the runs in
  which dealer \<open>i0\<close> sends its layer of round \<open>r0\<close> for \<open>vs\<close>, is the layer game of theory
  \<open>Round_Layer\<close> played by an explicit adversary \<open>Rk\<close>.

  \<open>Rk\<close> is given the slot keys K and a world W' of seeds and hashes that it uses for
  everything except: the seeds of round \<open>r0\<close> of the seats outside \<open>Kz\<close>, their pad hashes, and
  the tag and key hashes of dealer \<open>i0\<close> in round \<open>r0\<close>. Those are the layer game's. It runs the
  protocol code around the joint adversary, hands the layer game's layer out when the dealer
  precommits \<open>vs\<close> in round \<open>r0\<close>, forwards the three kinds of hash queries that name the layer
  game's hashes at any time, and opens a seat in the layer game when the joint adversary is
  entitled to that seat's seed of round \<open>r0\<close>. It stops answering and returns False from a
  state in which \<open>GU\<close> holds.
\<close>

record ('c, 's, 'sd) rstt =
  rc :: 'c
  rsp :: 's
  rsd :: "nat \<Rightarrow> 'sd option"

text \<open>The draws of the layer game that the reduction does not make itself: seeds, pad hashes,
  tag hashes, the key hash.\<close>

definition lwb :: "nat \<Rightarrow> ('a::finite list \<Rightarrow> 'b::finite list \<Rightarrow> 'c::finite list \<Rightarrow> 'e::finite \<Rightarrow> 'r spmf) \<Rightarrow> 'r spmf" where
  "lwb m F = bind_spmf (iid m (spmf_of_set UNIV)) (\<lambda>\<sigma>. bind_spmf (iid m (spmf_of_set UNIV)) (\<lambda>fp.
     bind_spmf (iid m (spmf_of_set UNIV)) (\<lambda>ft. bind_spmf (spmf_of_set UNIV) (\<lambda>fk. F \<sigma> fp ft fk))))"

text \<open>The sizes of the three logs of the layer game, of a pair of states.\<close>

definition cntP :: "'a \<times> ('sd, 'w) lstate \<Rightarrow> nat" where "cntP z = card (plog (snd z))"
definition cntT :: "'a \<times> ('sd, 'w) lstate \<Rightarrow> nat" where "cntT z = card (tlog (snd z))"
definition cntK :: "'a \<times> ('sd, 'w) lstate \<Rightarrow> nat" where "cntK z = card (klog (snd z))"

context round_joint
begin

definition Oz :: "nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "Oz i0 r0 = {..<nn} - Kz i0 r0"

text \<open>The world of the joint game from \<open>Rk\<close>'s world and the layer game's draws.\<close>

definition mkw where
  "mkw i0 r0 W \<sigma> fp ft fk =
     ((fst W)[r0 := pick (\<lambda>j. j \<notin> Kz i0 r0) nn \<sigma> (fst W ! r0)],
      (fst (snd W))[r0 := pick (\<lambda>j. j \<notin> Kz i0 r0) nn (map (\<lambda>F. padin (dl i0) \<circ> F) fp) (fst (snd W) ! r0)],
      (fst (snd (snd W)))[r0 := (fst (snd (snd W)) ! r0)[i0 := ft]],
      (snd (snd (snd W)))[r0 := (snd (snd (snd W)) ! r0)[i0 := fk]])"

definition wfw where
  "wfw W \<longleftrightarrow> length (fst W) = Rn \<and> length (fst (snd W)) = Rn \<and> length (fst (snd (snd W))) = Rn
     \<and> length (snd (snd (snd W))) = Rn
     \<and> (\<forall>r<Rn. length (fst (snd (snd W)) ! r) = nn \<and> length (snd (snd (snd W)) ! r) = nn)"

lemma wgen_wfw:
  assumes "W \<in> set_spmf wgen"
  shows "wfw W"
proof -
  from assms obtain sds G T Kf where W: "W = (sds, G, T, Kf)"
    and s: "sds \<in> set_spmf (iid Rn (iid nn (spmf_of_set UNIV)))"
    and g: "G \<in> set_spmf (iid Rn (iid nn (spmf_of_set UNIV)))"
    and t: "T \<in> set_spmf (iid Rn (iid nn (iid nn (spmf_of_set UNIV))))"
    and k: "Kf \<in> set_spmf (iid Rn (iid nn (spmf_of_set UNIV)))"
    by (auto simp add: wgen_def)
  have l: "length sds = Rn" "length G = Rn" "length T = Rn" "length Kf = Rn"
    by (rule set_iid_length[OF s], rule set_iid_length[OF g], rule set_iid_length[OF t], rule set_iid_length[OF k])
  have lt: "length (T ! r) = nn" if "r < Rn" for r
    by (rule set_iid_length[OF set_iid_nth[OF t]]) (use that l in simp)
  have lk: "length (Kf ! r) = nn" if "r < Rn" for r
    by (rule set_iid_length[OF set_iid_nth[OF k]]) (use that l in simp)
  show ?thesis using l lt lk by (simp add: wfw_def W)
qed

context
  fixes i0 r0 :: nat
    and K :: "'v \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)"
    and W' :: "('sd::finite, 'lf, 'd, 'm \<Rightarrow> 'f, 'tg::finite, 'kk) rworld"
    and b :: bool
    and A :: "(bool, ('v event, 'v, 'c, 'sd, 'm \<Rightarrow> 'f) jquery,
        (('ek, 'dk, 'sh, 'c, 'k) ranswer, 'sd, 'm \<Rightarrow> 'f, 'tg, 'kk, 'lf, 'ct, 'lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) janswer) gpv"
  assumes i0: "i0 < nn" and r0: "r0 < Rn" and nf: "\<not> fullS i0 r0 x0"
begin

text \<open>The number of seats and the threshold are written \<open>3 * f + 1\<close> and \<open>2 * f + 1\<close> in the
  parameters of the layer game; they are kept in that form.\<close>

declare One_nat_def [simp del]

section \<open>The layer game for this dealer and round\<close>

text \<open>The commitments of the round, the pads of another dealer, and the pads the seats of
  \<open>Kz\<close> have for this dealer, from the public parts in the layer game's view.\<close>

definition lvR :: "('lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) list \<Rightarrow> 'lf list" where
  "lvR lv = map (\<lambda>j. if j \<in> Kz i0 r0 then fst (wpad W' r0 j (wsd W' r0 j)) else fst (lv ! j)) [0..<nn]"

definition pdR :: "('lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) list \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "pdR lv i = map (\<lambda>j. if j \<in> corr (fst x0) then afalse r0 i (lvR lv) j
       else if j \<in> Kz i0 r0 then snd (wpad W' r0 j (wsd W' r0 j)) (dl i) else snd (lv ! j) (dl i)) [0..<nn]"

definition aR :: "('lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) list \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> 'f" where
  "aR lv j = (if j \<in> corr (fst x0) then afalse r0 i0 (lvR lv) j else snd (wpad W' r0 j (wsd W' r0 j)) (dl i0))"

lemma Kz_layer: "round_layer pt nn (2 * f + 1) (Kz i0 r0) (Oz i0 r0)"
proof (intro round_layer.intro round_layer_axioms.intro)
  show "round_pad pt nn (2 * f + 1)" by (rule rp.round_pad_axioms)
  show "Kz i0 r0 \<subseteq> {..<nn}" using i0 by (auto simp add: Kz_def kn_def)
  show "card (Kz i0 r0) < 2 * f + 1" using nf by (simp add: fullS_def Kz_def)
  show "Oz i0 r0 \<subseteq> {..<nn}" by (auto simp add: Oz_def)
  show "Oz i0 r0 \<inter> Kz i0 r0 = {}" by (auto simp add: Oz_def)
qed

interpretation L: round_layer pt nn "2 * f + 1" "Kz i0 r0" "Oz i0 r0" aR seal "Some (sh_of K vs ! i0)" "None :: 'sh option"
  by (rule Kz_layer)

section \<open>The reduction\<close>

text \<open>The seed of round \<open>r0\<close> of a seat: its own for a seat of \<open>Kz\<close>, remembered, or opened in
  the layer game.\<close>

definition getsd where
  "getsd rs j = (if j \<in> Kz i0 r0 then Done (Some (wsd W' r0 j), rs)
     else case rsd rs j of Some x \<Rightarrow> Done (Some x, rs)
        | None \<Rightarrow> Pause (lquery.QOpen j) (\<lambda>a. Done (case a of lresp.ROpen (Some x) \<Rightarrow> (Some x, rs\<lparr>rsd := (rsd rs)(j \<mapsto> x)\<rparr>) | _ \<Rightarrow> (None, rs))))"

text \<open>The layer of dealer p in round r. For the dealer \<open>i0\<close> in round \<open>r0\<close> it is the layer
  game's layer with the dealer's own seed; for another dealer in round \<open>r0\<close> its pads are in
  the public parts.\<close>

definition layR where
  "layR v rs p r msg = (if r \<noteq> r0 then Done (JLay (layer W' r p msg), rs)
     else if p = i0 then Done (JLay (wsd W' r0 i0, fst (snd v), fst (snd (snd v)), snd (snd (snd v))), rs)
     else bind_gpv (getsd rs p) (\<lambda>(so, rs'). Done (case so of
         Some sd \<Rightarrow> JLay (sd, rp.corrections (pdR (fst v) p), map (\<lambda>j. wtag W' r0 p j (rp.share (pdR (fst v) p) j)) [0..<nn],
                         seal (wkey W' r0 p (rp.secret (pdR (fst v) p))) msg)
       | None \<Rightarrow> JNo, rs')))"

definition rstep where
  "rstep v rs e = (case jpre True (rc rs) (rsp rs) e of (ok, lr, c', s') \<Rightarrow>
     if GU i0 r0 c' then Done (JNo, rs\<lparr>rc := c'\<rparr>)
     else (case lr of None \<Rightarrow> Done (JA (if ok then AOk else ARefused), rs\<lparr>rc := c', rsp := s'\<rparr>)
        | Some (p, r, v') \<Rightarrow> layR v (rs\<lparr>rc := c', rsp := s'\<rparr>) p r (payS (hyb (r0 * nn + i0)) K (fst s') p r v')))"

definition rcal where
  "rcal v rs q = (if GU i0 r0 (rc rs) then Done (JNo, rs) else (case q of
      JP pq \<Rightarrow> (case pq of PStep e \<Rightarrow> rstep v rs e
          | _ \<Rightarrow> bind_gpv (lift_spmf (jorc (hyb (r0 * nn + i0)) True b K W' (rc rs, rsp rs) (JP pq)))
                  (\<lambda>(a, c', s'). Done (a, rs\<lparr>rc := c', rsp := s'\<rparr>)))
    | JPad r j x \<Rightarrow> if r = r0 \<and> j < nn \<and> j \<notin> Kz i0 r0
          then Pause (lquery.QPad x j) (\<lambda>a. Done (case a of lresp.RPad y \<Rightarrow> JPadA (padin (dl i0) y) | _ \<Rightarrow> JNo, rs))
          else Done (if r < Rn \<and> j < nn then JPadA (wpad W' r j x) else JNo, rs)
    | JTag r i j w \<Rightarrow> if r = r0 \<and> i = i0 \<and> j < nn
          then Pause (lquery.QTag j w) (\<lambda>a. Done (case a of lresp.RTag y \<Rightarrow> JTagA y | _ \<Rightarrow> JNo, rs))
          else Done (if r < Rn \<and> i < nn \<and> j < nn then JTagA (wtag W' r i j w) else JNo, rs)
    | JKey r i w \<Rightarrow> if r = r0 \<and> i = i0
          then Pause (lquery.QKey w) (\<lambda>a. Done (case a of lresp.RKey y \<Rightarrow> JKeyA y | _ \<Rightarrow> JNo, rs))
          else Done (if r < Rn \<and> i < nn then JKeyA (wkey W' r i w) else JNo, rs)
    | JSeed r j \<Rightarrow> if r < Rn \<and> j < nn \<and> j \<notin> corr (fst x0) \<and> (j \<in> corr (fst (cx (rc rs))) \<or> seed_out (cx (rc rs)) j r)
          then (if r = r0 then bind_gpv (getsd rs j) (\<lambda>(so, rs'). Done (case so of Some x \<Rightarrow> JSeedA x | None \<Rightarrow> JNo, rs'))
                else Done (JSeedA (wsd W' r j), rs))
          else Done (JNo, rs)
    | JGrant r i \<Rightarrow> Done (if r < Rn \<and> i < nn \<and> i \<in> corr (fst (cx (rc rs))) \<and> dec (ps (fst (cx (rc rs))) i) = None
                             \<and> (spent \<longrightarrow> \<not> seed_out (cx (rc rs)) i r)
                          then (if r = r0 then (if i = i0 then JNo else JGrantA (pdR (fst v) i)) else JGrantA (pads W' r i))
                          else JNo, rs)
    | JLeaves \<Rightarrow> Done (JLeavesA (map (\<lambda>r. if r = r0 then lvR (fst v) else leaves W' r) [0..<Rn]), rs)))"

definition rout where
  "rout = (\<lambda>(g, rs). g \<and> cch (rc rs) \<and> \<not> cdead (rc rs) \<and> snt i0 r0 (rc rs) \<and> \<not> GU i0 r0 (rc rs))"

definition rs0 :: "(('v tstate \<times> (nat \<times> nat \<times> 'v) set) cstate,
    ('v tstate \<times> (nat \<times> nat \<times> 'v) set) \<times> 'v set \<times> ('v \<times> 'c) option, 'sd) rstt" where
  "rs0 = \<lparr>rc = c0, rsp = (x0, {}, None), rsd = Map.empty\<rparr>"

definition Rk where
  "Rk v = map_gpv rout id (inline (rcal v) A rs0)"

definition OR where
  "OR G v = (\<lambda>(rs, ls) q. map_spmf (\<lambda>((a, rs'), ls'). (a, rs', ls')) (exec_gpv G (rcal v rs q) ls))"

lemma exec_Rk:
  "exec_gpv G (Rk v) ls = map_spmf (\<lambda>(g, rs, ls'). (rout (g, rs), ls')) (exec_gpv (OR G v) A (rs0, ls))"
  by (simp add: Rk_def exec_gpv_map_gpv_id exec_gpv_inline OR_def spmf.map_comp o_def split_def)

lemma OR_GU: "GU i0 r0 (rc rs) \<Longrightarrow> OR G v (rs, ls) q = return_spmf (JNo, rs, ls)"
  by (simp add: OR_def rcal_def)

section \<open>Losslessness and the query bound\<close>

lemma Rk_lossless:
  assumes ll: "lossless_gpv \<I>_full A"
    and le: "vs \<in> slots \<Longrightarrow> lossless_spmf (encaps (ek_of K vs))" and lg: "lossless_spmf kem_key_gen"
  shows "lossless_gpv \<I>_full (Rk v)"
proof -
  have g: "lossless_gpv \<I>_full (getsd rs j)" for rs j
    by (simp add: getsd_def split: option.split)
  have l: "lossless_gpv \<I>_full (layR v rs p r msg)" for rs p r msg
    by (simp add: layR_def g split_def)
  have s: "lossless_gpv \<I>_full (rstep v rs e)" for rs e
    by (simp add: rstep_def l split: prod.split option.split)
  have j: "lossless_spmf (jorc md True b K W' cs q)" for md cs q
    by (rule jorc_lossless[OF le lg])
  have c: "lossless_gpv \<I>_full (rcal v rs q)" for rs q
  proof (cases q)
    case (JP pq)
    show ?thesis by (cases pq) (simp_all add: rcal_def JP s j split_def)
  qed (simp_all add: rcal_def g split_def)
  have "lossless_gpv \<I>_full (inline (rcal v) A rs0)"
    by (rule lossless_inline[where \<I> = \<I>_full]) (simp_all add: ll c)
  then show ?thesis by (simp add: Rk_def)
qed

lemma getsd_logs:
  assumes "z \<in> set_spmf (exec_gpv (L.gorc N \<sigma> fa ta ka) (getsd rs j) ls)"
  shows "plog (snd z) = plog ls \<and> tlog (snd z) = tlog ls \<and> klog (snd z) = klog ls"
  using assms by (auto simp add: getsd_def L.gorc_def split: option.splits if_split_asm)

lemma layR_logs:
  assumes "z \<in> set_spmf (exec_gpv (L.gorc N \<sigma> fa ta ka) (layR v rs p r msg) ls)"
  shows "plog (snd z) = plog ls \<and> tlog (snd z) = tlog ls \<and> klog (snd z) = klog ls"
  using assms by (auto simp add: layR_def exec_gpv_bind split_def split: if_split_asm dest!: getsd_logs)

lemma rstep_logs:
  assumes "z \<in> set_spmf (exec_gpv (L.gorc N \<sigma> fa ta ka) (rstep v rs e) ls)"
  shows "plog (snd z) = plog ls \<and> tlog (snd z) = tlog ls \<and> klog (snd z) = klog ls"
  using assms by (auto simp add: rstep_def split: prod.splits option.splits if_split_asm dest!: layR_logs)

text \<open>A query of the joint adversary adds at most one entry to one log of the layer game, and
  only a pad-hash query of round \<open>r0\<close>, a tag-hash query of this dealer and round, or a key-hash
  query of this dealer and round does.\<close>

lemma rcal_logs:
  assumes z: "z \<in> set_spmf (exec_gpv (L.gorc N \<sigma> fa ta ka) (rcal v rs q) ls)"
  shows "(plog (snd z) = plog ls \<or> ((\<exists>j x. q = JPad r0 j x) \<and> (\<exists>u. plog (snd z) = insert u (plog ls))))
       \<and> (tlog (snd z) = tlog ls \<or> ((\<exists>j w. q = JTag r0 i0 j w) \<and> (\<exists>u. tlog (snd z) = insert u (tlog ls))))
       \<and> (klog (snd z) = klog ls \<or> ((\<exists>w. q = JKey r0 i0 w) \<and> (\<exists>u. klog (snd z) = insert u (klog ls))))"
proof (cases "GU i0 r0 (rc rs)")
  case True
  then show ?thesis using z by (auto simp add: rcal_def)
next
  case False
  show ?thesis
  proof (cases q)
    case (JP pq)
    show ?thesis
    proof (cases pq)
      case (PStep e)
      have "z \<in> set_spmf (exec_gpv (L.gorc N \<sigma> fa ta ka) (rstep v rs e) ls)"
        using z False by (simp add: rcal_def JP PStep)
      from rstep_logs[OF this] show ?thesis by simp
    qed (use z False in \<open>auto simp add: rcal_def JP exec_gpv_bind split_def\<close>)
  next
    case (JSeed r j)
    then show ?thesis using z False
      by (auto simp add: rcal_def exec_gpv_bind split_def split: if_split_asm dest!: getsd_logs)
  qed (use z False in \<open>auto simp add: rcal_def L.gorc_def split: if_split_asm\<close>)
qed

lemma Rk_qbound:
  assumes qp: "interaction_bounded_by' (\<lambda>q. \<exists>j x. q = JPad r0 j x) A qp"
    and qt: "interaction_bounded_by' (\<lambda>q. \<exists>j w. q = JTag r0 i0 j w) A qt"
    and qk: "interaction_bounded_by' (\<lambda>q. \<exists>w. q = JKey r0 i0 w) A qk"
  shows "L.qbound Rk qp qt qk"
  unfolding L.qbound_def
proof (intro allI impI)
  fix N \<sigma> ys ws kst fp ft fk v g s
  assume run: "(g, s) \<in> set_spmf (exec_gpv (L.orc False N \<sigma> ys ws kst fp ft fk) (Rk v) L.s0)"
  let ?G = "L.gorc N \<sigma> (L.pap False \<sigma> ys fp) (L.pat False ys ws ft) (L.pak False ys kst fk)"
  let ?O = "OR ?G v"
  from run obtain g' rs where run': "(g', rs, s) \<in> set_spmf (exec_gpv ?O A (rs0, L.s0))"
    by (auto simp add: L.orc_def exec_Rk)
  have st: "(plog (snd z') = plog (snd z) \<or> ((\<exists>j x'. x = JPad r0 j x') \<and> (\<exists>u. plog (snd z') = insert u (plog (snd z)))))
       \<and> (tlog (snd z') = tlog (snd z) \<or> ((\<exists>j w. x = JTag r0 i0 j w) \<and> (\<exists>u. tlog (snd z') = insert u (tlog (snd z)))))
       \<and> (klog (snd z') = klog (snd z) \<or> ((\<exists>w. x = JKey r0 i0 w) \<and> (\<exists>u. klog (snd z') = insert u (klog (snd z)))))"
    if "(y, z') \<in> set_spmf (?O z x)" for z x y z'
  proof -
    have m: "((y, fst z'), snd z') \<in> set_spmf (exec_gpv ?G (rcal v (fst z) x) (snd z))"
      using that by (auto simp add: OR_def split_def)
    from rcal_logs[OF m] show ?thesis by simp
  qed
  interpret ci: callee_invariant_on ?O "\<lambda>z. finite (plog (snd z)) \<and> finite (tlog (snd z)) \<and> finite (klog (snd z))" \<I>_full
  proof (unfold_locales, goal_cases)
    case (1 z x y z')
    from st[OF 1(1)] 1(2) show ?case by auto
  next
    case 2
    show ?case by simp
  qed
  have I0: "finite (plog L.s0) \<and> finite (tlog L.s0) \<and> finite (klog L.s0)"
    by (simp add: L.s0_def)
  have fin: "finite (plog (snd (rs, s))) \<and> finite (tlog (snd (rs, s))) \<and> finite (klog (snd (rs, s)))"
    using ci.exec_gpv_invariant[OF run'] I0 by simp
  have cp: "cntP (rs, s) \<le> qp + cntP (rs0, L.s0 :: ('sd, 'm \<Rightarrow> 'f) lstate)"
  proof (rule ci.interaction_bounded_by'_exec_gpv_count[OF qp run', where count = cntP], goal_cases)
    case (1 z x y z')
    from st[OF 1(1)] 1(2,3) show ?case by (auto simp add: cntP_def card_insert_if)
  next
    case (2 z x y z')
    from st[OF 2(1)] 2(2,3) show ?case by (auto simp add: cntP_def)
  qed (simp_all add: I0)
  have ct: "cntT (rs, s) \<le> qt + cntT (rs0, L.s0 :: ('sd, 'm \<Rightarrow> 'f) lstate)"
  proof (rule ci.interaction_bounded_by'_exec_gpv_count[OF qt run', where count = cntT], goal_cases)
    case (1 z x y z')
    from st[OF 1(1)] 1(2,3) show ?case by (auto simp add: cntT_def card_insert_if)
  next
    case (2 z x y z')
    from st[OF 2(1)] 2(2,3) show ?case by (auto simp add: cntT_def)
  qed (simp_all add: I0)
  have ck: "cntK (rs, s) \<le> qk + cntK (rs0, L.s0 :: ('sd, 'm \<Rightarrow> 'f) lstate)"
  proof (rule ci.interaction_bounded_by'_exec_gpv_count[OF qk run', where count = cntK], goal_cases)
    case (1 z x y z')
    from st[OF 1(1)] 1(2,3) show ?case by (auto simp add: cntK_def card_insert_if)
  next
    case (2 z x y z')
    from st[OF 2(1)] 2(2,3) show ?case by (auto simp add: cntK_def)
  qed (simp_all add: I0)
  show "finite (plog s) \<and> card (plog s) \<le> qp \<and> finite (tlog s) \<and> card (tlog s) \<le> qt \<and> card (klog s) \<le> qk"
    using fin cp ct ck by (simp add: L.s0_def cntP_def cntT_def cntK_def)
qed

section \<open>The simulation\<close>

text \<open>\<open>Wrel W \<sigma> fp ft fk\<close>: W is \<open>Rk\<close>'s world W' with the layer game's seeds \<open>\<sigma>\<close> and hashes fp,
  ft, fk in the places named above.\<close>

definition Wrel where
  "Wrel W \<sigma> fp ft fk \<longleftrightarrow>
     (\<forall>r j. r < Rn \<longrightarrow> j < nn \<longrightarrow> wsd W r j = (if r = r0 \<and> j \<notin> Kz i0 r0 then \<sigma> ! j else wsd W' r j))
   \<and> (\<forall>r j. r < Rn \<longrightarrow> j < nn \<longrightarrow> wpad W r j = (if r = r0 \<and> j \<notin> Kz i0 r0 then padin (dl i0) \<circ> (fp ! j) else wpad W' r j))
   \<and> (\<forall>r i j. r < Rn \<longrightarrow> i < nn \<longrightarrow> j < nn \<longrightarrow> wtag W r i j = (if r = r0 \<and> i = i0 then ft ! j else wtag W' r i j))
   \<and> (\<forall>r i. r < Rn \<longrightarrow> i < nn \<longrightarrow> wkey W r i = (if r = r0 \<and> i = i0 then fk else wkey W' r i))"

lemma mkw_Wrel:
  assumes wf: "wfw W'" and len: "length fp = nn"
  shows "Wrel (mkw i0 r0 W' \<sigma> fp ft fk) \<sigma> fp ft fk"
proof -
  have t: "length (fst (snd (snd W')) ! r0) = nn" "length (snd (snd (snd W')) ! r0) = nn"
    using wf r0 by (simp_all add: wfw_def)
  have l: "length (fst W') = Rn" "length (fst (snd W')) = Rn" "length (fst (snd (snd W'))) = Rn" "length (snd (snd (snd W'))) = Rn"
    using wf by (simp_all add: wfw_def)
  show ?thesis using t l len i0 r0
    by (auto simp add: Wrel_def mkw_def wsd_def wpad_def wtag_def wkey_def pick_nth nth_list_update)
qed

text \<open>What relates the two sides: \<open>Rk\<close> has the consensus state and the state of the slot keys;
  it is not in a state of \<open>GU\<close>; the seats known in the layer game are \<open>Kz\<close> and those \<open>Rk\<close> has
  opened, each with the layer game's seed; and all of them have their seed of round \<open>r0\<close> out in
  the consensus state, or are the dealer.\<close>

definition Xs where
  "Xs \<sigma> rs ls \<longleftrightarrow> known ls = Kz i0 r0 \<union> dom (rsd rs) \<and> (\<forall>j x. rsd rs j = Some x \<longrightarrow> j < nn \<and> j \<notin> Kz i0 r0 \<and> x = \<sigma> ! j)"

definition Xr where
  "Xr \<sigma> = (\<lambda>(rs, ls) (c, s). rc rs = c \<and> rsp rs = s \<and> \<not> GU i0 r0 c \<and> Xs \<sigma> rs ls
     \<and> Kz i0 r0 \<union> dom (rsd rs) \<subseteq> insert i0 (kn f (cx c) r0))"

context
  fixes W \<sigma> fp ft fk and ys0 :: "(('lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) \<times> ('m \<Rightarrow> 'f)) list" and bb :: bool
  assumes W: "Wrel W \<sigma> fp ft fk" and sp: spent
begin

lemma wsdD: "r < Rn \<Longrightarrow> j < nn \<Longrightarrow> wsd W r j = (if r = r0 \<and> j \<notin> Kz i0 r0 then \<sigma> ! j else wsd W' r j)"
  using W by (simp add: Wrel_def)
lemma wpadD: "r < Rn \<Longrightarrow> j < nn \<Longrightarrow> wpad W r j = (if r = r0 \<and> j \<notin> Kz i0 r0 then padin (dl i0) \<circ> (fp ! j) else wpad W' r j)"
  using W by (simp add: Wrel_def)
lemma wtagD: "r < Rn \<Longrightarrow> i < nn \<Longrightarrow> j < nn \<Longrightarrow> wtag W r i j = (if r = r0 \<and> i = i0 then ft ! j else wtag W' r i j)"
  using W by (simp add: Wrel_def)
lemma wkeyD: "r < Rn \<Longrightarrow> i < nn \<Longrightarrow> wkey W r i = (if r = r0 \<and> i = i0 then fk else wkey W' r i)"
  using W by (simp add: Wrel_def)

abbreviation "ysR \<equiv> readl (\<lambda>j. j \<in> Oz i0 r0) (\<lambda>j. \<sigma> ! j) nn ys0 fp"
abbreviation "vR \<equiv> L.lview ysR (map (\<lambda>j. (ft ! j) (L.shr ysR j)) [0..<nn]) (fk (L.sct ysR)) bb"
abbreviation "GR \<equiv> L.gorc {} \<sigma> (L.hap fp) (L.hat ft) fk"
abbreviation "mdJ \<equiv> (\<lambda>p r. if p = i0 \<and> r = r0 then \<not> bb else hyb (r0 * nn + i0) p r)"

lemma ys_nth: "j < nn \<Longrightarrow> ysR ! j = (if j \<notin> Kz i0 r0 then (fp ! j) (\<sigma> ! j) else ys0 ! j)"
  by (auto simp add: readl_nth Oz_def)

lemma lvR_eq: "leaves W r0 = lvR (map fst ysR)"
  unfolding leaves_def lvR_def
  by (rule map_cong[OF refl]) (auto simp add: wsdD wpadD r0 ys_nth padin_def)

lemma pdR_other:
  assumes "i < nn" "i \<noteq> i0"
  shows "pads W r0 i = pdR (map fst ysR) i"
proof -
  have dne: "dl i \<noteq> dl i0" using dl_inj assms i0 by (auto simp add: inj_on_def)
  show ?thesis unfolding pads_def pdR_def lvR_eq
    by (rule map_cong[OF refl]) (auto simp add: wsdD wpadD r0 ys_nth padin_def dne)
qed

lemma pds_own: "pads W r0 i0 = L.pds ysR"
proof -
  have ck: "j \<in> Kz i0 r0" if "j \<in> corr (fst x0)" "j < nn" for j using that by (simp add: Kz_def kn_def)
  show ?thesis unfolding pads_def L.pds_def rp.mrg_def lvR_eq
    by (rule map_cong[OF refl]) (auto simp add: wsdD wpadD r0 ys_nth padin_def aR_def dest: ck)
qed

lemma layer_own:
  "layer W r0 i0 msg = (wsd W' r0 i0, L.crr ysR, map (\<lambda>j. (ft ! j) (L.shr ysR j)) [0..<nn], seal (fk (L.sct ysR)) msg)"
proof -
  have ik: "i0 \<in> Kz i0 r0" by (simp add: Kz_def)
  show ?thesis using i0 r0 ik
    by (simp add: layer_def pds_own L.crr_def L.shr_def L.sct_def wsdD wtagD wkeyD cong: map_cong)
qed

lemma other_round:
  assumes "r < Rn" "r \<noteq> r0"
  shows "leaves W r = leaves W' r" and "pads W r i = pads W' r i" and "p < nn \<Longrightarrow> layer W r p msg = layer W' r p msg"
proof -
  show l: "leaves W r = leaves W' r" using assms by (simp add: leaves_def wsdD wpadD cong: map_cong)
  have pd: "pads W r i' = pads W' r i'" for i' using assms by (simp add: pads_def l wsdD wpadD cong: map_cong)
  show "pads W r i = pads W' r i" by (rule pd)
  show "layer W r p msg = layer W' r p msg" if "p < nn"
    using assms that by (simp add: layer_def pd wsdD wtagD wkeyD cong: map_cong)
qed

lemma layer_other:
  assumes "p < nn" "p \<noteq> i0"
  shows "layer W r0 p msg = (wsd W r0 p, rp.corrections (pdR (map fst ysR) p),
     map (\<lambda>j. wtag W' r0 p j (rp.share (pdR (map fst ysR) p) j)) [0..<nn], seal (wkey W' r0 p (rp.secret (pdR (map fst ysR) p))) msg)"
  using assms r0 by (simp add: layer_def pdR_other wtagD wkeyD cong: map_cong)

lemma getsd_run:
  assumes X: "Xs \<sigma> rs ls" and j: "j < nn" and c: "card (insert j (Kz i0 r0 \<union> dom (rsd rs))) < 2 * f + 1"
  shows "\<exists>rs' ls'. exec_gpv (L.gorc {} \<sigma> fa ta ka) (getsd rs j) ls = return_spmf ((Some (wsd W r0 j), rs'), ls')
     \<and> rc rs' = rc rs \<and> rsp rs' = rsp rs \<and> Xs \<sigma> rs' ls' \<and> dom (rsd rs') \<subseteq> insert j (dom (rsd rs))"
proof (cases "j \<in> Kz i0 r0")
  case True
  have "exec_gpv (L.gorc {} \<sigma> fa ta ka) (getsd rs j) ls = return_spmf ((Some (wsd W r0 j), rs), ls)"
    using True by (simp add: getsd_def wsdD[OF r0 j])
  then show ?thesis using X by blast
next
  case False
  show ?thesis
  proof (cases "rsd rs j")
    case (Some x)
    then have "x = \<sigma> ! j" using X by (auto simp add: Xs_def)
    then have "exec_gpv (L.gorc {} \<sigma> fa ta ka) (getsd rs j) ls = return_spmf ((Some (wsd W r0 j), rs), ls)"
      using False Some by (simp add: getsd_def wsdD[OF r0 j])
    then show ?thesis using X by blast
  next
    case None
    have nk: "j \<notin> known ls" using X False None by (auto simp add: Xs_def)
    have op: "j \<in> Oz i0 r0" using j False by (simp add: Oz_def)
    have cd: "card (insert j (known ls)) < 2 * f + 1" using c X by (simp add: Xs_def)
    let ?rs = "rs\<lparr>rsd := (rsd rs)(j \<mapsto> \<sigma> ! j)\<rparr>"
    let ?ls = "ls\<lparr>known := insert j (known ls)\<rparr>"
    have E: "exec_gpv (L.gorc {} \<sigma> fa ta ka) (getsd rs j) ls = return_spmf ((Some (wsd W r0 j), ?rs), ?ls)"
      using False None nk op cd by (simp add: getsd_def L.gorc_def wsdD[OF r0 j])
    have XS: "Xs \<sigma> ?rs ?ls" using X j False by (auto simp add: Xs_def)
    have "rc ?rs = rc rs \<and> rsp ?rs = rsp rs \<and> dom (rsd ?rs) \<subseteq> insert j (dom (rsd rs))" by auto
    then show ?thesis using E XS by blast
  qed
qed

text \<open>One query: \<open>Rk\<close> against the layer game's oracle and the joint game's oracle give the
  same answer and related states, unless the joint game moves into a state of \<open>GU\<close>.\<close>

lemma sim_step:
  assumes X: "Xr \<sigma> (rs, ls) (c, s)"
  shows "rel_spmf (\<lambda>(a, s1') (a', s2'). GU i0 r0 (rc (fst s1')) = GU i0 r0 (fst s2')
            \<and> (if GU i0 r0 (fst s2') then True else a = a' \<and> Xr \<sigma> s1' s2'))
     (OR GR vR (rs, ls) q) (jorc mdJ True b K W (c, s) q)"
proof -
  have rc: "rc rs = c" and rsp: "rsp rs = s" and nG: "\<not> GU i0 r0 c" and XS: "Xs \<sigma> rs ls"
    and sub: "Kz i0 r0 \<union> dom (rsd rs) \<subseteq> insert i0 (kn f (cx c) r0)"
    using X by (simp_all add: Xr_def)
  have nG': "\<not> GU i0 r0 (rc rs)" using nG rc by simp
  have ORe: "OR G vR (rs, ls) q' = map_spmf (\<lambda>((a, rs'), ls'). (a, rs', ls')) (exec_gpv G (rcal vR rs q') ls)" for G q'
    by (simp add: OR_def)
  have cardj: "card (insert j (Kz i0 r0 \<union> D)) < 2 * f + 1"
    if "\<not> fullS i0 r0 x" "Kz i0 r0 \<union> D \<subseteq> insert i0 (kn f x r0)" "j \<in> kn f x r0" for j x D
  proof -
    have "card (insert j (Kz i0 r0 \<union> D)) \<le> card (insert i0 (kn f x r0))" by (rule card_mono) (use that in auto)
    then show ?thesis using that(1) by (simp add: fullS_def)
  qed
  have fv: "fst vR = map fst ysR" by (simp add: L.lview_def)
  show ?thesis
  proof (cases q)
    case (JPad r j x)
    show ?thesis using nG' rc rsp XS sub nG r0
      by (auto simp add: ORe JPad rcal_def jorc_def cv_def L.gorc_def L.hap_def Xr_def Xs_def wpadD rel_spmf_return_spmf1)
  next
    case (JTag r i j w)
    show ?thesis using nG' rc rsp XS sub nG r0 i0
      by (auto simp add: ORe JTag rcal_def jorc_def cv_def L.gorc_def L.hat_def Xr_def Xs_def wtagD rel_spmf_return_spmf1)
  next
    case (JKey r i w)
    show ?thesis using nG' rc rsp XS sub nG r0 i0
      by (auto simp add: ORe JKey rcal_def jorc_def cv_def L.gorc_def Xr_def Xs_def wkeyD rel_spmf_return_spmf1)
  next
    case (JSeed r j)
    show ?thesis
    proof (cases "r < Rn \<and> j < nn \<and> j \<notin> corr (fst x0) \<and> (j \<in> corr (fst (cx c)) \<or> seed_out (cx c) j r)")
      case False
      then show ?thesis using nG' rc rsp XS sub nG
        by (auto simp add: ORe JSeed rcal_def jorc_def cv_def Xr_def rel_spmf_return_spmf1)
    next
      case True
      show ?thesis
      proof (cases "r = r0")
        case False
        then show ?thesis using True nG' rc rsp XS sub nG
          by (auto simp add: ORe JSeed rcal_def jorc_def cv_def Xr_def wsdD rel_spmf_return_spmf1)
      next
        case r: True
        have jn: "j < nn" using True by simp
        have jk: "j \<in> kn f (cx c) r0" using True r by (auto simp add: kn_def)
        have nfc: "\<not> fullS i0 r0 (cx c)" using nG by (simp add: GU_def gux_def)
        from getsd_run[OF XS jn cardj[OF nfc sub jk], where fa = "L.hap fp" and ta = "L.hat ft" and ka = fk]
        obtain rs' ls' where E: "exec_gpv GR (getsd rs j) ls = return_spmf ((Some (wsd W r0 j), rs'), ls')"
          and kk: "rc rs' = rc rs" "rsp rs' = rsp rs" "Xs \<sigma> rs' ls'" "dom (rsd rs') \<subseteq> insert j (dom (rsd rs))"
          by blast
        have Re: "OR GR vR (rs, ls) q = return_spmf (JSeedA (wsd W r0 j), rs', ls')"
          using True r nG' rc by (simp add: ORe JSeed rcal_def exec_gpv_bind E)
        have Je: "jorc mdJ True b K W (c, s) q = return_spmf (JSeedA (wsd W r0 j), c, s)"
          using True r by (simp add: JSeed jorc_def cv_def)
        show ?thesis unfolding Re Je using kk rc rsp nG sub jk
          by (auto simp add: rel_spmf_return_spmf1 Xr_def)
      qed
    qed
  next
    case (JGrant r i)
    let ?leg = "r < Rn \<and> i < nn \<and> i \<in> corr (fst (cx c)) \<and> dec (ps (fst (cx c)) i) = None \<and> (spent \<longrightarrow> \<not> seed_out (cx c) i r)"
    have Re: "OR GR vR (rs, ls) q = return_spmf (if ?leg then (if r = r0 then (if i = i0 then JNo else JGrantA (pdR (fst vR) i))
          else JGrantA (pads W' r i)) else JNo, rs, ls)"
      using nG' rc by (simp add: ORe JGrant rcal_def)
    have Je: "jorc mdJ True b K W (c, s) q = return_spmf (if ?leg then JGrantA (pads W r i) else JNo, c, s)"
      by (simp add: JGrant jorc_def cv_def)
    have ans: "(if ?leg then (if r = r0 then (if i = i0 then JNo else JGrantA (pdR (fst vR) i)) else JGrantA (pads W' r i)) else JNo)
        = (if ?leg then JGrantA (pads W r i) else JNo)"
    proof (cases ?leg)
      case False
      then have lf: "?leg = False" by simp
      show ?thesis unfolding lf by simp
    next
      case True
      then have lt: "?leg = True" by simp
      show ?thesis
      proof (cases "r = r0")
        case False
        have "pads W r i = pads W' r i" using other_round(2)[of r i] True False by simp
        then show ?thesis unfolding lt using False by simp
      next
        case r: True
        have ii: "i \<noteq> i0" using True r sp nG by (auto simp add: GU_def gux_def)
        have "pads W r0 i = pdR (fst vR) i" using pdR_other[of i] True ii fv by simp
        then show ?thesis unfolding lt using r ii by simp
      qed
    qed
    show ?thesis unfolding Re Je ans using nG rc rsp XS sub by (auto simp add: rel_spmf_return_spmf1 Xr_def)
  next
    case JLeaves
    have E: "map (leaves W) [0..<Rn] = map (\<lambda>r. if r = r0 then lvR (fst vR) else leaves W' r) [0..<Rn]"
      by (rule map_cong[OF refl]) (auto simp add: lvR_eq other_round(1) fv)
    have Re: "OR GR vR (rs, ls) q = return_spmf (JLeavesA (map (\<lambda>r. if r = r0 then lvR (fst vR) else leaves W' r) [0..<Rn]), rs, ls)"
      using nG' by (simp add: ORe JLeaves rcal_def)
    have Je: "jorc mdJ True b K W (c, s) q = return_spmf (JLeavesA (map (leaves W) [0..<Rn]), c, s)"
      by (simp add: JLeaves jorc_def cv_def)
    show ?thesis unfolding Re Je E using nG rc rsp XS sub by (auto simp add: rel_spmf_return_spmf1 Xr_def)
  next
    case (JP pq)
    show ?thesis
    proof (cases "\<exists>e. pq = PStep e")
      case False
      then have ns: "\<And>e. pq \<noteq> PStep e" by blast
      let ?p = "jorc (hyb (r0 * nn + i0)) True b K W' (c, s) (JP pq)"
      have Je: "jorc mdJ True b K W (c, s) q = ?p" unfolding JP by (rule jorc_nostep[OF ns])
      have Re: "OR GR vR (rs, ls) q = map_spmf (\<lambda>(a, c', s'). (a, rs\<lparr>rc := c', rsp := s'\<rparr>, ls)) ?p"
      proof (cases pq)
        case (PStep e)
        then show ?thesis using ns[of e] by simp
      qed (use nG' rc rsp in \<open>simp_all add: ORe JP rcal_def exec_gpv_bind map_spmf_conv_bind_spmf bind_spmf_assoc split_def\<close>)
      have key0: "GU i0 r0 c' = GU i0 r0 c \<and> cx c' = cx c" if "(a, c', s') \<in> set_spmf ?p" for a c' s'
        using cnext_nostep[OF ns jorc_results[OF that]] by (simp add: GU_def)
      show ?thesis unfolding Re Je spmf_rel_map
      proof (rule rel_spmf_reflI, goal_cases)
        case (1 z)
        obtain a c' s' where zz: "z = (a, c', s')" by (cases z) auto
        from key0[OF 1[unfolded zz]] have g: "GU i0 r0 c' = GU i0 r0 c" and cc: "cx c' = cx c" by simp_all
        show ?case unfolding zz using g cc nG XS sub by (auto simp add: Xr_def Xs_def)
      qed
    next
      case True
      then obtain e where pq: "pq = PStep e" by blast
      obtain ok lr c' s' where pre: "jpre True c s e = (ok, lr, c', s')" by (cases "jpre True c s e") auto
      have Je: "jorc mdJ True b K W (c, s) q = return_spmf (case lr of None \<Rightarrow> JA (if ok then AOk else ARefused)
            | Some (p, r, v) \<Rightarrow> JLay (layer W r p (payS mdJ K (fst s') p r v)), c', s')"
        by (simp add: JP pq jorc_step pre)
      have Rc: "rcal vR rs q = (if GU i0 r0 c' then Done (JNo, rs\<lparr>rc := c'\<rparr>)
          else (case lr of None \<Rightarrow> Done (JA (if ok then AOk else ARefused), rs\<lparr>rc := c', rsp := s'\<rparr>)
             | Some (p, r, v) \<Rightarrow> layR vR (rs\<lparr>rc := c', rsp := s'\<rparr>) p r (payS (hyb (r0 * nn + i0)) K (fst s') p r v)))"
        using nG' rc rsp by (simp add: JP pq rcal_def rstep_def pre)
      have knm: "kn f (cx c) r0 \<subseteq> kn f (cx c') r0"
      proof (cases "hstep f (cx c) e")
        case None
        then show ?thesis using pre by (simp add: jpre_def)
      next
        case (Some x')
        from kn_step[OF Some] have "kn f (cx c) r0 \<subseteq> kn f x' r0" .
        then show ?thesis using pre Some by (auto simp add: jpre_def split: if_split_asm)
      qed
      show ?thesis
      proof (cases "GU i0 r0 c'")
        case True
        have Re: "OR GR vR (rs, ls) q = return_spmf (JNo, rs\<lparr>rc := c'\<rparr>, ls)"
          using True by (simp add: ORe Rc)
        show ?thesis unfolding Re Je using True by (simp add: rel_spmf_return_spmf1)
      next
        case nG2: False
        have nf2: "\<not> fullS i0 r0 (cx c')" and n4: "\<And>v. (i0, r0, v) \<in> snd (cx c') \<Longrightarrow> v = vs"
          using nG2 by (auto simp add: GU_def gux_def)
        have sub2: "Kz i0 r0 \<union> dom (rsd rs) \<subseteq> insert i0 (kn f (cx c') r0)" using sub knm by auto
        let ?rs = "rs\<lparr>rc := c', rsp := s'\<rparr>"
        have XS2: "Xs \<sigma> ?rs ls" using XS by (simp add: Xs_def)
        show ?thesis
        proof (cases lr)
          case None
          have Re: "OR GR vR (rs, ls) q = return_spmf (JA (if ok then AOk else ARefused), ?rs, ls)"
            using nG2 None by (simp add: ORe Rc)
          have Je1: "jorc mdJ True b K W (c, s) q = return_spmf (JA (if ok then AOk else ARefused), c', s')"
            using Je None by simp
          show ?thesis unfolding Re Je1 using nG2 XS2 sub2 by (simp add: rel_spmf_return_spmf1 Xr_def)
        next
          case (Some prv)
          obtain p r v where prv: "prv = (p, r, v)" by (cases prv)
          from pre Some obtain x' where hx: "hstep f (cx c) e = Some x'" and ly: "lay (cx c) e = Some (p, r, v)" and cx': "cx c' = x'"
            by (auto simp add: jpre_def prv split: option.splits if_split_asm)
          have bd: "p < nn" "r < Rn" using lay_bounds[OF hx ly] by simp_all
          have hist: "(p, r, v) \<in> snd (cx c')" using lay_hist[OF hx ly] cx' by simp
          let ?msg = "payS (hyb (r0 * nn + i0)) K (fst s') p r v"
          have Je2: "jorc mdJ True b K W (c, s) q = return_spmf (JLay (layer W r p (payS mdJ K (fst s') p r v)), c', s')"
            using Je by (simp add: Some prv)
          have Rc2: "rcal vR rs q = layR vR ?rs p r ?msg"
            using Rc nG2 by (simp add: Some prv)
          show ?thesis
          proof (cases "r = r0")
            case False
            have L1: "layR vR ?rs p r ?msg = Done (JLay (layer W' r p ?msg), ?rs)" using False by (simp add: layR_def)
            have A1: "layer W r p (payS mdJ K (fst s') p r v) = layer W' r p ?msg"
              using False other_round(3)[OF bd(2) False bd(1)] by (simp add: payS_def)
            have Re: "OR GR vR (rs, ls) q = return_spmf (JLay (layer W' r p ?msg), ?rs, ls)"
              by (simp add: ORe Rc2 L1)
            show ?thesis unfolding Re Je2 A1 using nG2 XS2 sub2 by (simp add: rel_spmf_return_spmf1 Xr_def)
          next
            case r: True
            show ?thesis
            proof (cases "p = i0")
              case p: True
              have v: "v = vs" using n4 hist r p by simp
              let ?lay = "(wsd W' r0 i0, fst (snd vR), fst (snd (snd vR)), snd (snd (snd vR)))"
              have L1: "layR vR ?rs p r ?msg = Done (JLay ?lay, ?rs)"
                using r p by (simp add: layR_def)
              have A1: "layer W r p (payS mdJ K (fst s') p r v) = ?lay"
                using r p v by (simp add: payS_def layer_own L.lview_def)
              have Re: "OR GR vR (rs, ls) q = return_spmf (JLay ?lay, ?rs, ls)"
                by (simp add: ORe Rc2 L1)
              show ?thesis unfolding Re Je2 A1 using nG2 XS2 sub2 by (simp add: rel_spmf_return_spmf1 Xr_def)
            next
              case p: False
              have pk: "p \<in> kn f (cx c') r0" using hist r bd(1) by (auto simp add: kn_def seed_out_def)
              have cd: "card (insert p (Kz i0 r0 \<union> dom (rsd ?rs))) < 2 * f + 1" using cardj[OF nf2 sub2 pk] by simp
              from getsd_run[OF XS2 bd(1) cd, where fa = "L.hap fp" and ta = "L.hat ft" and ka = fk]
              obtain rs' ls' where E: "exec_gpv GR (getsd ?rs p) ls = return_spmf ((Some (wsd W r0 p), rs'), ls')"
                and kk: "rc rs' = rc ?rs" "rsp rs' = rsp ?rs" "Xs \<sigma> rs' ls'" "dom (rsd rs') \<subseteq> insert p (dom (rsd ?rs))"
                by blast
              let ?lay = "(wsd W r0 p, rp.corrections (pdR (fst vR) p), map (\<lambda>j. wtag W' r0 p j (rp.share (pdR (fst vR) p) j)) [0..<nn],
                  seal (wkey W' r0 p (rp.secret (pdR (fst vR) p))) ?msg)"
              have A1: "layer W r p (payS mdJ K (fst s') p r v) = ?lay"
                using r p layer_other[OF bd(1) p] by (simp add: payS_def fv)
              have Re: "OR GR vR (rs, ls) q = return_spmf (JLay ?lay, rs', ls')"
                using r p by (simp add: ORe Rc2 layR_def exec_gpv_bind E)
              show ?thesis unfolding Re Je2 A1 using nG2 kk sub2 pk
                by (auto simp add: rel_spmf_return_spmf1 Xr_def)
            qed
          qed
        qed
      qed
    qed
  qed
qed

text \<open>The whole run. The layer game's output for \<open>Rk\<close> is the event of the joint game "the
  adversary wins and the dealer sent the layer".\<close>

lemma sim_run:
  assumes ll: "lossless_gpv \<I>_full A"
    and le: "vs \<in> slots \<Longrightarrow> lossless_spmf (encaps (ek_of K vs))" and lg: "lossless_spmf kem_key_gen"
  shows "map_spmf fst (L.hrun bb Rk \<sigma> ys0 fp ft fk)
       = map_spmf (\<lambda>z. jout True z \<and> snt i0 r0 (fst (snd z))) (exec_gpv (jorc mdJ True b K W) A (c0, (x0, {}, None)))"
proof -
  let ?J = "jorc mdJ True b K W"
  let ?O = "OR GR vR"
  have hr: "L.hrun bb Rk \<sigma> ys0 fp ft fk = exec_gpv GR (Rk vR) L.s0" by (simp add: L.hrun_def Let_def)
  have ks: "Kz i0 r0 \<subseteq> insert i0 (kn f x0 r0)" by (simp add: Kz_def)
  have X0: "\<not> GU i0 r0 c0 \<Longrightarrow> Xr \<sigma> (rs0, L.s0) (c0, (x0, {}, None))"
    using ks by (auto simp add: Xr_def Xs_def rs0_def L.s0_def c0_def)
  have rel: "rel_spmf (\<lambda>(a, s1) (a', s2). GU i0 r0 (rc (fst s1)) = GU i0 r0 (fst s2) \<and> (\<not> GU i0 r0 (fst s2) \<longrightarrow> a = a' \<and> Xr \<sigma> s1 s2))
      (exec_gpv ?O A (rs0, L.s0)) (exec_gpv ?J A (c0, (x0, {}, None)))"
    apply (rule exec_gpv_oracle_bisim_bad[of "\<lambda>s2. GU i0 r0 (fst s2)" _ "\<lambda>_ _. True" _ "Xr \<sigma>" "\<lambda>s1. GU i0 r0 (rc (fst s1))" _ _ \<I>_full])
    subgoal using X0 by auto
    subgoal by (simp add: rs0_def)
    subgoal for s1 s2 x
      using sim_step[of "fst s1" "snd s1" "fst s2" "snd s2" x] by simp
    subgoal for s2
      apply unfold_locales
      subgoal for s x y s' by (cases s) (auto simp add: OR_GU)
      subgoal by simp
      done
    subgoal for s1 using jorc_GU[of mdJ b K W i0 r0] by simp
    subgoal for s1 x by (cases s1) (simp add: OR_GU)
    subgoal for s2 x by (rule jorc_lossless[OF le lg])
    subgoal by (rule ll)
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal by auto
    done
  have m1: "map_spmf (\<lambda>(g, rs, ls). rout (g, rs)) (exec_gpv ?O A (rs0, L.s0))
      = map_spmf (\<lambda>(g, c, s). g \<and> cch c \<and> \<not> cdead c \<and> snt i0 r0 c \<and> \<not> GU i0 r0 c) (exec_gpv ?J A (c0, (x0, {}, None)))"
    unfolding spmf_rel_eq[symmetric] spmf_rel_map
    by (rule rel_spmf_mono[OF rel]) (auto simp add: rout_def Xr_def)
  have m2: "map_spmf (\<lambda>(g, c, s). g \<and> cch c \<and> \<not> cdead c \<and> snt i0 r0 c \<and> \<not> GU i0 r0 c) (exec_gpv ?J A (c0, (x0, {}, None)))
      = map_spmf (\<lambda>z. jout True z \<and> snt i0 r0 (fst (snd z))) (exec_gpv ?J A (c0, (x0, {}, None)))"
    by (rule map_spmf_cong[OF refl])
       (use final_not_GU[OF i0, where md = mdJ and b = b and K = K and W = W and A = A] in \<open>auto simp add: jout_def\<close>)
  have "map_spmf fst (L.hrun bb Rk \<sigma> ys0 fp ft fk) = map_spmf (\<lambda>(g, rs, ls). rout (g, rs)) (exec_gpv ?O A (rs0, L.s0))"
    by (simp add: hr exec_Rk spmf.map_comp o_def split_def)
  then show ?thesis by (simp only: m1 m2)
qed

end

section \<open>The layer game of \<open>Rk\<close> and the joint game\<close>

definition lgR where "lgR bb = L.layer_game bb Rk"
definition otR where "otR = L.ot_red Rk"
definition bdR where "bdR bb = map_spmf L.badx (L.run False {} bb Rk)"

lemma lgR_joint:
  assumes wf: "wfw W'" and sp: spent and ll: "lossless_gpv \<I>_full A"
    and le: "vs \<in> slots \<Longrightarrow> lossless_spmf (encaps (ek_of K vs))" and lg: "lossless_spmf kem_key_gen"
  shows "lgR bb = lwb nn (\<lambda>\<sigma> fp ft fk.
         map_spmf (\<lambda>z. jout True z \<and> snt i0 r0 (fst (snd z)))
           (exec_gpv (jorc (\<lambda>p r. if p = i0 \<and> r = r0 then \<not> bb else hyb (r0 * nn + i0) p r) True b K (mkw i0 r0 W' \<sigma> fp ft fk))
              A (c0, (x0, {}, None))))"
proof -
  let ?X = "\<lambda>W. map_spmf (\<lambda>z. jout True z \<and> snt i0 r0 (fst (snd z)))
           (exec_gpv (jorc (\<lambda>p r. if p = i0 \<and> r = r0 then \<not> bb else hyb (r0 * nn + i0) p r) True b K W) A (c0, (x0, {}, None)))"
  have "lgR bb = bind_spmf (iid nn (spmf_of_set UNIV)) (\<lambda>\<sigma>.
        bind_spmf (iid nn (spmf_of_set (UNIV :: (('lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) \<times> ('m \<Rightarrow> 'f)) set))) (\<lambda>ys0.
        bind_spmf (iid nn (spmf_of_set UNIV)) (\<lambda>fp. bind_spmf (iid nn (spmf_of_set UNIV)) (\<lambda>ft. bind_spmf (spmf_of_set UNIV) (\<lambda>fk.
          ?X (mkw i0 r0 W' \<sigma> fp ft fk))))))"
    unfolding lgR_def L.layer_game_def
  proof (intro bind_spmf_cong refl)
    fix \<sigma> :: "'sd list" and ys0 :: "(('lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) \<times> ('m \<Rightarrow> 'f)) list"
      and fp :: "('sd \<Rightarrow> ('lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)) \<times> ('m \<Rightarrow> 'f)) list"
      and ft :: "(('m \<Rightarrow> 'f) \<Rightarrow> 'tg) list" and fk :: "('m \<Rightarrow> 'f) \<Rightarrow> 'kk"
    assume "fp \<in> set_spmf (iid nn (spmf_of_set UNIV))"
    then have len: "length fp = nn" by (rule set_iid_length)
    show "map_spmf fst (L.hrun bb Rk \<sigma> ys0 fp ft fk) = ?X (mkw i0 r0 W' \<sigma> fp ft fk)"
      by (rule sim_run[OF mkw_Wrel[OF wf len] sp ll le lg])
  qed
  then show ?thesis by (simp add: lwb_def bind_spmf_const lossless_weight_spmfD)
qed

lemma lgR_bound:
  assumes ll: "lossless_gpv \<I>_full A"
    and le: "vs \<in> slots \<Longrightarrow> lossless_spmf (encaps (ek_of K vs))" and lg: "lossless_spmf kem_key_gen"
    and qp: "interaction_bounded_by' (\<lambda>q. \<exists>j x. q = JPad r0 j x) A qp"
    and qt: "interaction_bounded_by' (\<lambda>q. \<exists>j w. q = JTag r0 i0 j w) A qt"
    and qk: "interaction_bounded_by' (\<lambda>q. \<exists>w. q = JKey r0 i0 w) A qk"
  shows "\<bar>spmf (lgR bb) True
          - spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>ky. otR (seal ky (if bb then None else Some (sh_of K vs ! i0))))) True\<bar>
        \<le> spmf (bdR bb) True"
    and "spmf (bdR bb) True
        \<le> real qk / real CARD('m \<Rightarrow> 'f) + (real nn * (real qt / real CARD('m \<Rightarrow> 'f)) + real nn * (real qp / real CARD('sd)))"
proof -
  have l: "\<And>v. lossless_gpv \<I>_full (Rk v)" by (rule Rk_lossless[OF ll le lg])
  have q: "L.qbound Rk qp qt qk" by (rule Rk_qbound[OF qp qt qk])
  show "\<bar>spmf (lgR bb) True
          - spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>ky. otR (seal ky (if bb then None else Some (sh_of K vs ! i0))))) True\<bar>
        \<le> spmf (bdR bb) True"
  proof -
    have "\<bar>spmf (L.layer_game bb Rk) True - spmf (L.ot_game bb (L.ot_red Rk)) True\<bar>
        \<le> spmf (map_spmf L.badx (L.run False {} bb Rk)) True"
      unfolding L.layer_game_run L.ideal_ot[symmetric] by (rule L.run_until_bad[OF l])
    from this[unfolded L.ot_game_def] show ?thesis unfolding lgR_def otR_def bdR_def .
  qed
  show "spmf (bdR bb) True
        \<le> real qk / real CARD('m \<Rightarrow> 'f) + (real nn * (real qt / real CARD('m \<Rightarrow> 'f)) + real nn * (real qp / real CARD('sd)))"
    unfolding bdR_def by (rule L.ideal_bad[where A = Rk and b = bb, OF l q])
qed

end

end

end
