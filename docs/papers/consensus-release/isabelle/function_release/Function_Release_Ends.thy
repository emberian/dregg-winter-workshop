theory Function_Release_Ends
  imports Function_Release_Tickets
begin

text \<open>
  How a run ends. The simulator's clearing never stops with an error, whatever the adversary
  does; if it ends it ends with the price and the padded results; and it does not stall if 2f + 1
  honest posts are there when each round is read (\<open>sclr_ends\<close>). By \<open>clear_sim\<close> the same holds for
  the validators' clearing.
\<close>

context rounds
begin

definition ends :: "'f adv \<Rightarrow> ('x \<Rightarrow> bool) \<Rightarrow> ('x res \<times> 'f hist) spmf \<Rightarrow> bool" where
  "ends adv Q d \<longleftrightarrow> (\<forall>rh\<in>set_spmf d. fst rh \<noteq> Bad \<and> (\<forall>x. fst rh = Fin x \<longrightarrow> Q x) \<and> (timely adv \<longrightarrow> fst rh \<noteq> Stall))"

definition okres :: "nat \<Rightarrow> (nat \<Rightarrow> 'f) \<Rightarrow> nat \<Rightarrow> nat \<times> 'f list \<Rightarrow> bool" where "okres p0 zv B r \<longleftrightarrow> r = (p0, map zv [0..<B])"

context
  fixes adv :: "'f adv" and K :: "item \<Rightarrow> 'f poly"
  assumes K: "wfK K"
begin

lemma ends_Opn:
  assumes "\<And>F. F \<in> set Fs \<Longrightarrow> degree F \<le> f" "\<And>h. ends adv Q (lrun adv K (k (map (\<lambda>F. poly F 0) Fs)) i q c h)"
  shows "ends adv Q (lrun adv K (Opn Fs k) i q c h)"
proof -
  let ?h = "h @ [(posts Fs, adv h (posts Fs))]"
  have e: "lrun adv K (Opn Fs k) i q c h = (if okr adv h Fs
     then lrun adv K (k (map (\<lambda>F. poly F 0) Fs)) i q c ?h else return_spmf (Stall, ?h))"
    by (rule lrun_Opn) (rule assms(1))
  show ?thesis
  proof (cases "okr adv h Fs")
    case True
    then show ?thesis unfolding e if_P[OF True] by (intro assms(2))
  next
    case False
    then have "\<not> timely adv" using timely_okr by blast
    then show ?thesis unfolding e if_not_P[OF False] ends_def by simp
  qed
qed

lemma ends_bind: "(\<And>x. x \<in> set_spmf p \<Longrightarrow> ends adv Q (g x)) \<Longrightarrow> ends adv Q (bind_spmf p g)"
  unfolding ends_def
proof
  assume a: "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<forall>rh\<in>set_spmf (g x). fst rh \<noteq> Bad \<and> (\<forall>x. fst rh = Fin x \<longrightarrow> Q x) \<and> (timely adv \<longrightarrow> fst rh \<noteq> Stall)"
  fix rh assume "rh \<in> set_spmf (bind_spmf p g)"
  then obtain x where "x \<in> set_spmf p" "rh \<in> set_spmf (g x)" by (auto simp add: set_bind_spmf)
  then show "fst rh \<noteq> Bad \<and> (\<forall>x. fst rh = Fin x \<longrightarrow> Q x) \<and> (timely adv \<longrightarrow> fst rh \<noteq> Stall)" using a by blast
qed

lemma up_degs: "\<forall>x\<in>set Xs. zr x \<Longrightarrow> F \<in> set (map2 up us Xs) \<Longrightarrow> degree F \<le> f"
  by (auto dest!: set_zip_rightD intro!: up_deg)

lemma ends_prods:
  assumes z: "\<And>x. x \<in> set xys \<Longrightarrow> zr (fst x) \<and> zr (snd x)" and e: "\<And>F. F \<in> set ex \<Longrightarrow> degree F \<le> f"
    and k: "\<And>Rs vs i q c h. length Rs = length xys \<Longrightarrow> \<forall>R\<in>set Rs. zr R \<Longrightarrow> ends adv Q (lrun adv K (k Rs vs) i q c h)"
  shows "ends adv Q (lrun adv K (sprods xys ex k) i q c h)"
  unfolding sprods_def lrun_stris lrun_rnds2
proof (rule ends_bind)
  fix ds assume "ds \<in> set_spmf (iid (length xys) U2)"
  then have l: "length ds = length xys" by (rule set_iid_length)
  let ?Z = "map2 dif xys (map (ktri K) [q..<q + length xys])"
  have Z: "\<forall>p\<in>set ?Z. zr (fst p) \<and> zr (snd p)"
  proof
    fix p assume "p \<in> set ?Z"
    then obtain x t where "(x, t) \<in> set (zip xys (map (ktri K) [q..<q + length xys]))" "p = dif x t" by auto
    moreover from this(1) have "x \<in> set xys" "t \<in> range (ktri K)" using set_zip_leftD set_zip_rightD by fastforce+
    ultimately show "zr (fst p) \<and> zr (snd p)" using z[of x] K by (auto simp add: dif_def ktri_def wfK_def intro!: zr_diff)
  qed
  have gen: "\<forall>x\<in>set (map2 (\<lambda>d p. (up (fst d) (fst p), up (snd d) (snd p))) ds Z). degree (fst x) \<le> f \<and> degree (snd x) \<le> f"
    if "\<forall>p\<in>set Z. zr (fst p) \<and> zr (snd p)" for Z
  proof
    fix x assume "x \<in> set (map2 (\<lambda>d p. (up (fst d) (fst p), up (snd d) (snd p))) ds Z)"
    then obtain d p where dp: "(d, p) \<in> set (zip ds Z)" "x = (up (fst d) (fst p), up (snd d) (snd p))" by force
    have "p \<in> set Z" using dp(1) by (rule set_zip_rightD)
    then show "degree (fst x) \<le> f \<and> degree (snd x) \<le> f" using that by (simp add: dp(2) up_deg)
  qed
  note a = ball_flat[OF gen[OF Z]]
  show "ends adv Q (lrun adv K (Opn (flat (map2 (\<lambda>d p. (up (fst d) (fst p), up (snd d) (snd p))) ds ?Z) @ ex)
     (\<lambda>vs. k (map2 (bee cz) (map (ktri K) [q..<q + length xys]) (unflat (take (2 * length xys) vs))) (drop (2 * length xys) vs))) i (q + length xys) c h)"
    (is "ends adv Q (lrun adv K (Opn ?Fs ?k) _ _ _ _)")
  proof (rule ends_Opn)
    show "degree F \<le> f" if "F \<in> set ?Fs" for F
      using that unfolding set_append Un_iff by (rule disjE) (rule bspec[OF a], assumption, rule e)
    fix h
    let ?vs = "map (\<lambda>F. poly F 0) ?Fs"
    have lv: "length (unflat (take (2 * length xys) ?vs)) = length xys"
    proof -
      have "take (2 * length xys) ?vs = map (\<lambda>F. poly F 0) (flat (map2 (\<lambda>d p. (up (fst d) (fst p), up (snd d) (snd p))) ds ?Z))"
        by (simp add: l)
      then show ?thesis by (simp only: map_flat unflat_flat length_map) (simp add: l)
    qed
    show "ends adv Q (lrun adv K (?k ?vs) i (q + length xys) c h)"
      by (rule k) (use lv in simp, auto dest!: set_zip_leftD intro!: bee_zr[OF K])
  qed
qed

lemma wants_in: "x \<in> set (wants bs) \<Longrightarrow> \<exists>b\<in>set bs. snd b = Some x"
  by (induction bs rule: wants.induct) auto

lemma wants_zr:
  assumes "\<And>b. b \<in> set bs \<Longrightarrow> zr (fst b) \<and> (\<forall>X Y. snd b = Some (X, Y) \<longrightarrow> zr X \<and> zr Y)"
  shows "x \<in> set (wants bs) \<Longrightarrow> zr (fst x) \<and> zr (snd x)" and "length Rs = length (wants bs) \<Longrightarrow> \<forall>R\<in>set Rs. zr R \<Longrightarrow>
     length (fill bs Rs) = length bs \<and> (\<forall>R\<in>set (fill bs Rs). zr R)"
proof -
  show "zr (fst x) \<and> zr (snd x)" if x: "x \<in> set (wants bs)"
  proof -
    obtain b where "b \<in> set bs" "snd b = Some (fst x, snd x)" using wants_in[OF x] by auto
    then show ?thesis using assms by blast
  qed
  show "length Rs = length (wants bs) \<Longrightarrow> \<forall>R\<in>set Rs. zr R \<Longrightarrow> length (fill bs Rs) = length bs \<and> (\<forall>R\<in>set (fill bs Rs). zr R)" using assms
  proof (induction bs arbitrary: Rs)
    case Nil
    then show ?case by simp
  next
    case (Cons b bs)
    have b: "zr (fst b)" using Cons.prems(3)[of b] by simp
    have bs: "zr (fst b') \<and> (\<forall>X Y. snd b' = Some (X, Y) \<longrightarrow> zr X \<and> zr Y)" if "b' \<in> set bs" for b'
      by (rule Cons.prems(3)) (use that in simp)
    show ?case
    proof (cases "snd b")
      case None
      then have e: "b = (fst b, None)" by (simp add: prod_eq_iff)
      have "length (fill bs Rs) = length bs \<and> (\<forall>R\<in>set (fill bs Rs). zr R)"
        by (rule Cons.IH[OF _ Cons.prems(2) bs]) (use Cons.prems(1) in \<open>subst (asm) e, simp\<close>)
      then show ?thesis by (subst (1 3) e) (simp add: b)
    next
      case (Some r)
      then have e: "b = (fst b, Some r)" by (simp add: prod_eq_iff)
      have l: "length Rs = Suc (length (wants bs))" using Cons.prems(1) by (subst (asm) e) simp
      then obtain R Rt where R: "Rs = R # Rt" by (cases Rs) auto
      have "length (fill bs Rt) = length bs \<and> (\<forall>R\<in>set (fill bs Rt). zr R)"
        by (rule Cons.IH[OF _ _ bs]) (use l Cons.prems(2) R in simp_all)
      moreover have "zr (fst b + R)" using b Cons.prems(2) R by (simp add: zr_add)
      ultimately show ?thesis by (subst (1 3) e) (simp add: R)
    qed
  qed
qed

lemma bel_zr: "zr (fst (bel cz (ktab K i) a)) \<and> (\<forall>X Y. snd (bel cz (ktab K i) a) = Some (X, Y) \<longrightarrow> zr X \<and> zr Y)"
  unfolding bel_def using ktab_zr[OF K] zr_cz by (auto intro!: zr_sum)

lemma ends_gts:
  assumes z: "\<forall>x\<in>set xs. zr x"
    and k: "\<And>Rs i q c h. length Rs = length xs \<Longrightarrow> \<forall>R\<in>set Rs. zr R \<Longrightarrow> ends adv Q (lrun adv K (k Rs) i q c h)"
  shows "ends adv Q (lrun adv K (sgts b xs k) i q c h)"
  unfolding sgts_def lrun_stabs lrun_rnds
proof (rule ends_bind)
  fix us assume "us \<in> set_spmf (iid (length xs) U1)"
  then have l: "length us = length xs" by (rule set_iid_length)
  let ?ts = "map (ktab K) [i..<i + length xs]"
  let ?X = "map2 (\<lambda>x t. x + fst t) xs ?ts"
  have X: "\<forall>x\<in>set ?X. zr x"
  proof
    fix x assume "x \<in> set ?X"
    then obtain a t where "(a, t) \<in> set (zip xs ?ts)" "x = a + fst t" by auto
    moreover from this(1) have "a \<in> set xs" "t \<in> range (ktab K)" using set_zip_leftD set_zip_rightD by fastforce+
    ultimately show "zr x" using z ktab_zr(1)[OF K] by (auto intro!: zr_add)
  qed
  show "ends adv Q (lrun adv K (Opn (map2 up us ?X) (\<lambda>vs. sprods (wants (bels cz b ?ts vs)) [] (\<lambda>rs _. k (signs cz b vs (fill (bels cz b ?ts vs) rs))))) (i + length xs) q c h)"
  proof (rule ends_Opn)
    show "degree F \<le> f" if "F \<in> set (map2 up us ?X)" for F by (rule up_degs[OF X that])
    fix h
    let ?vs = "map (\<lambda>F. poly F 0) (map2 up us ?X)"
    have lv: "length ?vs = length xs" by (simp add: l)
    let ?bs = "bels cz b ?ts ?vs"
    have lb: "length ?bs = 2 * length xs" using lv by (simp add: bels_def)
    have bz: "zr (fst x) \<and> (\<forall>X Y. snd x = Some (X, Y) \<longrightarrow> zr X \<and> zr Y)" if "x \<in> set ?bs" for x
    proof -
      have "\<forall>x\<in>set ?bs. zr (fst x) \<and> (\<forall>X Y. snd x = Some (X, Y) \<longrightarrow> zr X \<and> zr Y)" unfolding bels_def
      proof (rule ball_flat, rule ballI)
        fix y assume "y \<in> set (map2 (\<lambda>t v. (bel cz t (thr b v 0), bel cz t (thr b v 1))) ?ts ?vs)"
        then obtain t v where tv: "(t, v) \<in> set (zip ?ts ?vs)" "y = (bel cz t (thr b v 0), bel cz t (thr b v 1))" by auto
        have "t \<in> set ?ts" using tv(1) by (rule set_zip_leftD)
        then obtain j where "t = ktab K j" by auto
        then show "(zr (fst (fst y)) \<and> (\<forall>X Y. snd (fst y) = Some (X, Y) \<longrightarrow> zr X \<and> zr Y)) \<and>
            zr (fst (snd y)) \<and> (\<forall>X Y. snd (snd y) = Some (X, Y) \<longrightarrow> zr X \<and> zr Y)"
          unfolding tv(2) fst_conv snd_conv using bel_zr by blast
      qed
      then show ?thesis using that by blast
    qed
    show "ends adv Q (lrun adv K (sprods (wants ?bs) [] (\<lambda>rs _. k (signs cz b ?vs (fill ?bs rs)))) (i + length xs) q c h)"
    proof (rule ends_prods)
      show "zr (fst x) \<and> zr (snd x)" if "x \<in> set (wants ?bs)" for x by (rule wants_zr(1)[OF bz that])
      fix Rs :: "'f poly list" and vs :: "'f list" and i q c h
      assume "length Rs = length (wants ?bs)" "\<forall>R\<in>set Rs. zr R"
      then have fl: "length (fill ?bs Rs) = length ?bs" "\<forall>R\<in>set (fill ?bs Rs). zr R" using wants_zr(2)[OF bz] by blast+
      have sg: "length vs' = m \<Longrightarrow> length Os = 2 * m \<Longrightarrow> \<forall>R\<in>set Os. zr R \<Longrightarrow> length (signs cz b vs' Os) = m \<and> (\<forall>R\<in>set (signs cz b vs' Os). zr R)" for vs' Os m
      proof (induction vs' arbitrary: Os m)
        case Nil
        then show ?case by (simp add: signs_def)
      next
        case (Cons v vs')
        obtain Y Z Ot where O1: "Os = Y # Z # Ot" using Cons.prems by (cases Os; cases "tl Os") auto
        then show ?case using Cons.IH[of "length vs'" Ot] Cons.prems by (auto simp add: signs_def intro!: zrs)
      qed
      show "ends adv Q (lrun adv K (k (signs cz b ?vs (fill ?bs Rs))) i q c h)"
        by (rule k) (use sg[OF lv, of "fill ?bs Rs"] fl lb in simp_all)
    qed simp
  qed
qed

lemma ends_steps:
  assumes ex: "\<And>h. zr (ex h)"
  shows "(\<And>i q c h. ends adv Q (lrun adv K (k (snd (dsearch S ss lo))) i q c h)) \<Longrightarrow> ends adv Q (lrun adv K (ssteps b S ex ss lo k) i q c h)"
proof (induction ss arbitrary: lo i q c h)
  case (Cons s ss)
  show ?case unfolding ssteps.simps
  proof (rule ends_gts)
    show "\<forall>x\<in>set (map ex (tests s (2 ^ sum_list ss) lo)). zr x" using ex by simp
    fix Rs :: "'f poly list" and i q c h assume "\<forall>R\<in>set Rs. zr R"
    then show "ends adv Q (lrun adv K (Opn (map2 up (map (\<lambda>h. indi (S h)) (tests s (2 ^ sum_list ss) lo)) Rs)
        (\<lambda>_. ssteps b S ex ss (snd (kstep S s (2 ^ sum_list ss) lo)) k)) i q c h)"
      by (intro ends_Opn Cons.IH) (rule up_degs, use Cons.prems in \<open>simp_all add: Let_def\<close>)
  qed
qed simp

context
  fixes p0 :: nat and xv :: "nat \<Rightarrow> nat \<Rightarrow> 'f" and zv :: "nat \<Rightarrow> 'f" and B :: nat and pl :: "prow \<Rightarrow> 'f poly"
  assumes p0: "p0 < 2 ^ kk" and pl: "\<And>r. zr (pl r)"
begin

lemma gg_zr: "zr (gg pl j x o1 h)" unfolding gg_def using pl by (auto intro!: zrs)

lemma ends_srch:
  "ws = drop j wz \<Longrightarrow> pre = p0 div 2 ^ sum_list ws \<Longrightarrow> j + length ws = length wz \<Longrightarrow>
   (\<forall>x. zr (aa x)) \<Longrightarrow> (\<forall>x. zr (st x)) \<Longrightarrow> (\<forall>x. zr (su x)) \<Longrightarrow>
   (\<And>aa st su i q c h. (\<forall>x. zr (aa x)) \<Longrightarrow> (\<forall>x. zr (st x)) \<Longrightarrow> (\<forall>x. zr (su x)) \<Longrightarrow> ends adv Q (lrun adv K (k p0 aa st su) i q c h)) \<Longrightarrow>
   ends adv Q (lrun adv K (ssrch p0 xv B pl ws j pre aa st su k) i q c h)"
proof (induction ws arbitrary: j pre aa st su i q c h)
  case Nil
  then show ?case by simp
next
  case (Cons w ws)
  have j: "j < length wz" using Cons.prems(3) by simp
  have dr: "drop j wz = wz ! j # drop (Suc j) wz" using j by (rule Cons_nth_drop_Suc[symmetric])
  have w: "w = wz ! j" and ws: "ws = drop (Suc j) wz" using Cons.prems(1) dr by simp_all
  have sw: "sum_list (stp w) = w" by (rule stp) (use w j in simp)
  have pre: "pre = p0 div 2 ^ (sum_list ws + w)" using Cons.prems(2) by (simp add: add.commute)
  have nx: "pre * 2 ^ w + snd (dsearch (\<lambda>h. level (sum_list ws) w pre h < p0) (stp w) 0) = p0 div 2 ^ sum_list ws"
    using digit_found[where P = "\<lambda>p. p < p0" and s = p0, OF refl sw pre] by simp
  have su: "zr (su' pl j x su o1)" for x o1 unfolding su'_def using pl Cons.prems(6) by (auto intro!: zrs)
  have st: "zr (st' pl w j x st d o1)" for x d o1 unfolding st'_def using Cons.prems(5) gg_zr by (auto intro!: zrs)
  have "ends adv Q (lrun adv K (ssteps (bd B) (\<lambda>h. level (sum_list ws) w pre h < p0) (rowf B pl w j x st (su' pl j x su)) (stp w) 0 (\<lambda>d.
       ssrch p0 xv B pl ws (Suc j) (pre * 2 ^ w + d) (\<lambda>o1. gg pl j x o1 d) (st' pl w j x st d) (su' pl j x su) k)) i q c h)" for x i q c h
  proof (rule ends_steps)
    show "zr (rowf B pl w j x st (su' pl j x su) h)" for h
      unfolding rowf_def by (intro zr_sum zr_diff zr_add su gg_zr) (use Cons.prems(5) in blast)
  qed (rule Cons.IH[OF ws nx], use Cons.prems(3,7) gg_zr st su in simp_all)
  note body = this
  show ?case
  proof (cases "scaled j")
    case True
    show ?thesis unfolding ssrch.simps sreach_def if_P[OF True]
    proof (rule ends_Opn)
      show "degree F \<le> f" if "F \<in> set (map (\<lambda>o1. up (xv o1 j) (aa o1 - pl (PA o1 j))) [0..<B])" for F
        using that Cons.prems(4) pl by (auto intro!: up_deg zr_diff)
    qed (rule body)
  next
    case False
    show ?thesis unfolding ssrch.simps sreach_def if_not_P[OF False] by (rule body)
  qed
qed

lemma ends_fin:
  assumes "\<And>x. x < B \<Longrightarrow> zr (v x)"
  shows "ends adv (okres p0 zv B) (lrun adv K (sfin zv B pl p0 v) i q c h)"
  unfolding sfin_def
proof (rule ends_Opn)
  have z: "zr (v x + pl (PP x))" if "x < B" for x by (rule zr_add[OF assms[OF that] pl])
  show "degree F \<le> f" if "F \<in> set (map (\<lambda>o1. up (zv o1) (v o1 + pl (PP o1))) [0..<B])" for F using that z by (auto intro!: up_deg)
  have e: "map (\<lambda>F. poly F 0) (map (\<lambda>o1. up (zv o1) (v o1 + pl (PP o1))) [0..<B]) = map zv [0..<B]" using z by (simp add: up_0)
  show "ends adv (okres p0 zv B) (lrun adv K (Ret (p0, map (\<lambda>F. poly F 0) (map (\<lambda>o1. up (zv o1) (v o1 + pl (PP o1))) [0..<B]))) i q c h)" for h
    unfolding e ends_def okres_def by simp
qed

lemma ends_clamp:
  assumes aa: "\<forall>x. zr (aa x)" and st: "\<forall>x. zr (st x)" and su: "\<forall>x. zr (su x)" and sel: "\<forall>x. zr (sel x)"
    and k: "\<And>x i q c h. (\<And>o1. o1 < B \<Longrightarrow> zr (x o1)) \<Longrightarrow> ends adv Q (lrun adv K (k x) i q c h)"
  shows "ends adv Q (lrun adv K (sclamp B sel aa st su k) i q c h)"
proof -
  let ?m = "2 * B" and ?s = "csz (2 * B)" and ?c = "cct (2 * B)"
  have s: "0 < ?s" by (rule csz_pos)
  show ?thesis unfolding sclamp_def
  proof (rule ends_prods)
    show "zr (fst x) \<and> zr (snd x)" if "x \<in> set (map (\<lambda>o1. (aa o1, sel o1)) [0..<B])" for x using that aa sel by auto
    fix Ss :: "'f poly list" and vs :: "'f list" and i q c h
    assume S: "length Ss = length (map (\<lambda>o1. (aa o1, sel o1)) [0..<B])" "\<forall>R\<in>set Ss. zr R"
    have w: "zr (wrow B aa Ss j)" if "j < ?m" for j
      unfolding wrow_def using S aa that by (auto intro!: zr_diff)
    have x: "zr (rrow B aa st su Ss j)" if "j \<le> ?m" for j
      unfolding rrow_def by (intro zr_diff zr_sum w) (use st su that in auto)
    show "ends adv Q (lrun adv K (sgts (bd B) (map (\<lambda>j. rrow B aa st su Ss (j * ?s)) [0..<?c]) (\<lambda>us.
        sprods (map (\<lambda>i. (erow ?m us (i div ?s), rrow B aa st su Ss i)) [0..<?m]) [] (\<lambda>pk _.
        sgts (bd B) (map (brow ?m pk) [1..<?s]) (\<lambda>vs.
        sprods (map (cfac ?m (rrow B aa st su Ss) us pk vs) (clst ?m)) [] (\<lambda>ts _. k (frow B st pk ts)))))) i q c h)"
    proof (rule ends_gts)
      show "\<forall>y\<in>set (map (\<lambda>j. rrow B aa st su Ss (j * ?s)) [0..<?c]). zr y" by (auto intro!: x simp add: cct_iff)
      fix Us :: "'f poly list" and i q c h
      assume U: "length Us = length (map (\<lambda>j. rrow B aa st su Ss (j * ?s)) [0..<?c])" "\<forall>R\<in>set Us. zr R"
      have u: "zr (Us ! j)" if "j < ?c" for j using U that by simp
      have bl: "j div ?s < ?c" if "j < ?m" for j
        unfolding cct_iff by (rule le_less_trans[OF div_times_less_eq_dividend that])
      show "ends adv Q (lrun adv K (sprods (map (\<lambda>i. (erow ?m Us (i div ?s), rrow B aa st su Ss i)) [0..<?m]) [] (\<lambda>pk _.
          sgts (bd B) (map (brow ?m pk) [1..<?s]) (\<lambda>vs.
          sprods (map (cfac ?m (rrow B aa st su Ss) Us pk vs) (clst ?m)) [] (\<lambda>ts _. k (frow B st pk ts))))) i q c h)"
      proof (rule ends_prods)
        show "zr (fst y) \<and> zr (snd y)" if "y \<in> set (map (\<lambda>i. (erow ?m Us (i div ?s), rrow B aa st su Ss i)) [0..<?m])" for y
          using that by (auto simp add: erow_def intro!: x u zr_diff bl)
        fix Ps :: "'f poly list" and vs :: "'f list" and i q c h
        assume P: "length Ps = length (map (\<lambda>i. (erow ?m Us (i div ?s), rrow B aa st su Ss i)) [0..<?m])" "\<forall>R\<in>set Ps. zr R"
        have p: "zr (Ps ! j)" if "j < ?m" for j using P that by simp
        show "ends adv Q (lrun adv K (sgts (bd B) (map (brow ?m Ps) [1..<?s]) (\<lambda>vs.
            sprods (map (cfac ?m (rrow B aa st su Ss) Us Ps vs) (clst ?m)) [] (\<lambda>ts _. k (frow B st Ps ts)))) i q c h)"
        proof (rule ends_gts)
          show "\<forall>y\<in>set (map (brow ?m Ps) [1..<?s]). zr y" by (auto simp add: brow_def intro!: zr_sum p)
          fix Vs :: "'f poly list" and i q c h
          assume V: "length Vs = length (map (brow ?m Ps) [1..<?s])" "\<forall>R\<in>set Vs. zr R"
          have v: "zr (Vs ! (l mod ?s - 1))" if "0 < l mod ?s" for l
          proof -
            have "l mod ?s < ?s" using s by simp
            then have "l mod ?s - 1 < length Vs" using V(1) that by simp
            then show ?thesis using V(2) nth_mem by blast
          qed
          show "ends adv Q (lrun adv K (sprods (map (cfac ?m (rrow B aa st su Ss) Us Ps Vs) (clst ?m)) [] (\<lambda>ts _. k (frow B st Ps ts))) i q c h)"
          proof (rule ends_prods)
            fix y assume "y \<in> set (map (cfac ?m (rrow B aa st su Ss) Us Ps Vs) (clst ?m))"
            then obtain l b where lb: "(l, b) \<in> set (clst ?m)" "y = cfac ?m (rrow B aa st su Ss) Us Ps Vs (l, b)" by auto
            have l: "l < ?m" "if b then 0 < l mod ?s else Suc (l div ?s) < ?c" using lb(1) unfolding clst_in by simp_all
            show "zr (fst y) \<and> zr (snd y)"
            proof (cases b)
              case True
              then show ?thesis using v[of l] p[OF l(1)] l(2) unfolding lb(2) by (simp only: cfac_def fst_conv snd_conv if_True simp_thms)
            next
              case False
              then show ?thesis using u[of "Suc (l div ?s)"] x[of l] l unfolding lb(2) by (simp only: cfac_def fst_conv snd_conv if_False less_imp_le simp_thms)
            qed
          next
            fix Ts :: "'f poly list" and vs :: "'f list" and i q c h
            assume T: "length Ts = length (map (cfac ?m (rrow B aa st su Ss) Us Ps Vs) (clst ?m))" "\<forall>R\<in>set Ts. zr R"
            have t: "zr (lkp (clst ?m) Ts kb)" if "kb \<in> set (clst ?m)" for kb
            proof -
              have "map fst (zip (clst ?m) Ts) = clst ?m" using T(1) by simp
              then have "kb \<in> dom (map_of (zip (clst ?m) Ts))" using that by (metis dom_map_of_conv_image_fst list.set_map)
              then obtain R where R: "map_of (zip (clst ?m) Ts) kb = Some R" by blast
              then have "R \<in> set Ts" by (meson map_of_SomeD set_zip_rightD)
              then show ?thesis using T(2) R by (simp add: lkp_def)
            qed
            have M: "zr (mrow ?m Ps Ts l)" for l
              unfolding mrow_def by (auto intro!: zr_add t p simp add: clst_in)
            show "ends adv Q (lrun adv K (k (frow B st Ps Ts)) i q c h)"
              by (rule k) (unfold frow_def, intro zr_add zr_diff M, use st in blast)
          qed simp
        qed
      qed simp
    qed
  qed simp
qed

lemma ends_fill:
  assumes aa: "\<forall>x. zr (aa x)" and st: "\<forall>x. zr (st x)" and su: "\<forall>x. zr (su x)"
  shows "ends adv (okres p0 zv B) (lrun adv K (sfill zv B pl p0 aa st su) i q c h)"
  unfolding sfill_def
proof (rule ends_clamp[OF aa st su])
  show "\<forall>x. zr (pl (PS x))" using pl by blast
  fix x :: "nat \<Rightarrow> 'f poly" and i q c h
  assume x: "\<And>o1. o1 < B \<Longrightarrow> zr (x o1)"
  show "ends adv (okres p0 zv B) (lrun adv K (if \<not> bit then sfin zv B pl p0 x else scoins nc (\<lambda>co. rnds nc (\<lambda>cs.
      sprods (arg B st aa x) (map2 up cs co) (\<lambda>tm cv. Opn (map (\<lambda>l. up 0 (acc B (wts cv l) x su tm)) [0..<nl]) (\<lambda>_. sfin zv B pl p0 x))))) i q c h)"
  proof (cases bit)
    case False
    show ?thesis unfolding if_P[OF False] by (rule ends_fin[OF x])
  next
    case True
    then have nn: "\<not> \<not> bit" by blast
    show ?thesis unfolding if_not_P[OF nn] lrun_scoins lrun_rnds
    proof (rule ends_bind, rule ends_prods)
      show "zr (fst y) \<and> zr (snd y)" if "y \<in> set (arg B st aa x)" for y
        using that aa st x unfolding arg_def by (auto intro!: zr_diff)
      show "degree F \<le> f" if "F \<in> set (map2 up cs (map (\<lambda>x. K (CO x)) [c..<c + nc]))" for F cs
        by (rule up_degs[OF _ that]) (use K in \<open>simp add: wfK_def\<close>)
      fix Ms :: "'f poly list" and vs :: "'f list" and i q c h
      assume M: "length Ms = length (arg B st aa x)" "\<forall>R\<in>set Ms. zr R"
      have "zr (acc B w x su Ms)" for w
        unfolding acc_def by (intro zr_add zr_smult zr_sum zr_diff) (use su x M in \<open>auto simp add: arg_def\<close>)
      then show "ends adv (okres p0 zv B) (lrun adv K (Opn (map (\<lambda>l. up 0 (acc B (wts vs l) x su Ms)) [0..<nl]) (\<lambda>_. sfin zv B pl p0 x)) i q c h)"
        by (intro ends_Opn ends_fin x) (auto intro!: up_deg)
    qed
  qed
qed

theorem sclr_ends: "ends adv (okres p0 zv B) (lrun adv K (sclr p0 xv zv B pl) i q c h)"
  unfolding sclr_def
  by (rule ends_srch) (use p0 pl in \<open>auto simp add: at0_def zr_cz ends_fill\<close>)

end

end

end

end
