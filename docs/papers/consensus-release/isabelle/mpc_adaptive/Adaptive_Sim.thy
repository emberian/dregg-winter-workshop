theory Adaptive_Sim
  imports Adaptive_Core
begin

text \<open>
  The simulator, and the theorem that the protocol game of \<open>Adaptive_Core\<close> is the release game
  run by it.
\<close>

section \<open>Corrupting a list of parties\<close>

primrec corrupt_all :: "nat list \<Rightarrow> ('a, ('slot, 'c) rquery, 'ans) gpv \<Rightarrow> ('a, ('slot, 'c) rquery, 'ans) gpv" where
  "corrupt_all [] g = g"
| "corrupt_all (j # js) g = Pause (QCorrupt j) (\<lambda>_. corrupt_all js g)"

context threshold_release
begin

lemma exec_corrupt_all:
  assumes "distinct js" "set js \<subseteq> {..<n}" "card (rcorrupted st \<union> set js) \<le> d" "rchal st = None"
    "finite (rcorrupted st)"
  shows "exec_gpv (game_oracle b None False K) (corrupt_all js g) (st, L)
       = exec_gpv (game_oracle b None False K) g (st\<lparr>rcorrupted := rcorrupted st \<union> set js\<rparr>, L)"
  using assms
proof (induction js arbitrary: st)
  case Nil then show ?case by simp
next
  case (Cons j js)
  let ?st' = "st\<lparr>rcorrupted := insert j (rcorrupted st)\<rparr>"
  have j: "j < n" using Cons.prems by simp
  have c: "card (insert j (rcorrupted st)) \<le> d"
  proof -
    have "card (insert j (rcorrupted st)) \<le> card (rcorrupted st \<union> set (j # js))"
      by (rule card_mono) (use Cons.prems in auto)
    then show ?thesis using Cons.prems by simp
  qed
  have ok: "chal_ok ?st'" using Cons.prems by (simp add: chal_ok_def)
  have 1: "exec_gpv (game_oracle b None False K) (corrupt_all (j # js) g) (st, L)
      = exec_gpv (game_oracle b None False K) (corrupt_all js g) (?st', L)"
    using j c ok by (simp add: Let_def over_def)
  have 2: "exec_gpv (game_oracle b None False K) (corrupt_all js g) (?st', L)
      = exec_gpv (game_oracle b None False K) g (?st'\<lparr>rcorrupted := rcorrupted ?st' \<union> set js\<rparr>, L)"
    by (rule Cons.IH) (use Cons.prems in simp_all)
  have 3: "?st'\<lparr>rcorrupted := rcorrupted ?st' \<union> set js\<rparr> = st\<lparr>rcorrupted := rcorrupted st \<union> set (j # js)\<rparr>"
    by simp
  show ?case unfolding 1 2 3 ..
qed

end

section \<open>Translating the shares in the answers\<close>

primrec trans_ans :: "(nat \<Rightarrow> 'slot \<Rightarrow> 'sh \<Rightarrow> 'sh) \<Rightarrow> ('slot, 'c) rquery
    \<Rightarrow> ('ek, 'dk, 'sh, 'c, 'k) ranswer \<Rightarrow> ('ek, 'dk, 'sh, 'c, 'k) ranswer" where
  "trans_ans f (QEk s) a = a"
| "trans_ans f (QCorrupt j) a = a"
| "trans_ans f (QShare j s) a = (case a of AShare v \<Rightarrow> AShare (f j s v) | _ \<Rightarrow> a)"
| "trans_ans f (QVote j s) a = (case a of AShare v \<Rightarrow> AShare (f j s v) | _ \<Rightarrow> a)"
| "trans_ans f (QRelease s) a = a"
| "trans_ans f (QDecaps s c) a = a"
| "trans_ans f (QChallenge s) a = a"

lemma trans_ans_triv [simp]:
  "apfst (trans_ans f (QEk s)) = (\<lambda>x. x)" "apfst (trans_ans f (QCorrupt j)) = (\<lambda>x. x)"
  "apfst (trans_ans f (QRelease s)) = (\<lambda>x. x)" "apfst (trans_ans f (QDecaps s c)) = (\<lambda>x. x)"
  "apfst (trans_ans f (QChallenge s)) = (\<lambda>x. x)"
  by (auto simp add: fun_eq_iff)

definition trK :: "nat \<Rightarrow> (nat \<Rightarrow> 'slot \<Rightarrow> 'sh \<Rightarrow> 'sh) \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list))
    \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list))" where
  "trK m f K = (\<lambda>s. map_option (\<lambda>e. (fst e, fst (snd e), map (\<lambda>j. f j s (snd (snd e) ! j)) [0..<m])) (K s))"

definition cv :: "(nat \<Rightarrow> 'slot \<Rightarrow> 'sh \<Rightarrow> 'sh) \<Rightarrow> unit \<Rightarrow> ('slot, 'c) rquery
    \<Rightarrow> (('ek, 'dk, 'sh, 'c, 'k) ranswer \<times> unit, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "cv f u q = Pause q (\<lambda>a. Done (trans_ans f q a, ()))"

definition ek_ans :: "('ek, 'dk, 'sh, 'c, 'k) ranswer option \<Rightarrow> 'ek" where
  "ek_ans a = (case a of Some (AEk ek) \<Rightarrow> ek | _ \<Rightarrow> undefined)"

definition sh_ans :: "('ek, 'dk, 'sh, 'c, 'k) ranswer option \<Rightarrow> 'sh" where
  "sh_ans a = (case a of Some (AShare v) \<Rightarrow> v | _ \<Rightarrow> undefined)"

lemma ek_ans_simp [simp]: "ek_ans (Some (AEk ek)) = ek" by (simp add: ek_ans_def)
lemma sh_ans_simp [simp]: "sh_ans (Some (AShare v)) = v" by (simp add: sh_ans_def)

context threshold_release
begin

lemma trK_ek [simp]: "ek_of (trK m f K) s = ek_of K s"
  by (cases "K s") (simp_all add: ek_of_def trK_def)

lemma trK_dk [simp]: "dk_of (trK m f K) s = dk_of K s"
  by (cases "K s") (simp_all add: dk_of_def trK_def)

lemma trK_sh: "K s \<noteq> None \<Longrightarrow> j < m \<Longrightarrow> sh_of (trK m f K) s ! j = f j s (sh_of K s ! j)"
  by (cases "K s") (simp_all add: sh_of_def trK_def)

lemma trans_step:
  assumes K: "\<And>s. s \<in> slots \<Longrightarrow> K s \<noteq> None" and sub: "rcorrupted (fst stL) \<subseteq> {..<n}"
  shows "game_oracle b None False (trK n f K) stL q
       = map_spmf (apfst (trans_ans f q)) (game_oracle b None False K stL q)"
proof (cases q)
  case (QEk s) then show ?thesis by simp
next
  case (QCorrupt j) then show ?thesis by (simp add: Let_def over_def)
next
  case (QShare j s)
  show ?thesis
  proof (cases "j \<in> rcorrupted (fst stL) \<and> s \<in> slots")
    case True
    then have "j < n" using sub by auto
    then show ?thesis using True K[of s] by (simp add: QShare get_share_def trK_sh)
  next
    case False then show ?thesis by (auto simp add: QShare)
  qed
next
  case (QVote j s)
  show ?thesis
  proof (cases "j < n \<and> s \<in> slots")
    case True
    then show ?thesis using K[of s] by (simp add: QVote get_share_def trK_sh Let_def over_def)
  next
    case False then show ?thesis by (auto simp add: QVote Let_def)
  qed
next
  case (QRelease s) then show ?thesis by simp
next
  case (QDecaps s c) then show ?thesis by simp
next
  case (QChallenge s) then show ?thesis by simp
qed

lemma go_corrupted_sub:
  assumes "(a, stL') \<in> set_spmf (game_oracle b None False K stL q)" "rcorrupted (fst stL) \<subseteq> {..<n}"
  shows "rcorrupted (fst stL') \<subseteq> {..<n}"
  using assms by (cases q) (auto simp add: Let_def over_def get_share_def split: if_split_asm)

text \<open>Running the adversary behind the translating converter is running it on the translated table.\<close>

lemma exec_cv:
  assumes K: "\<And>s. s \<in> slots \<Longrightarrow> K s \<noteq> None" and sub: "rcorrupted (fst stL) \<subseteq> {..<n}"
  shows "map_spmf (\<lambda>x. fst (fst x)) (exec_gpv (game_oracle b None False K) (inline (cv f) \<A> ()) stL)
       = map_spmf fst (exec_gpv (game_oracle b None False (trK n f K)) \<A> stL)"
proof -
  define LO where "LO = (\<lambda>(u :: unit, s) q. map_spmf (\<lambda>((x, u'), s'). (x, u', s'))
      (exec_gpv (game_oracle b None False K) (cv f u q) s))"
  define X where "X s1 s2 \<longleftrightarrow> snd s1 = s2 \<and> rcorrupted (fst s2) \<subseteq> {..<n}"
    for s1 :: "unit \<times> ('slot, 'c, 'sh) gstate" and s2 :: "('slot, 'c, 'sh) gstate"
  have step: "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> X s1' s2') (LO s1 q) (game_oracle b None False (trK n f K) s2 q)"
    if x: "X s1 s2" for s1 s2 q
  proof -
    obtain u s where s1: "s1 = (u, s)" by (cases s1)
    from x have e: "s = s2" and sb: "rcorrupted (fst s2) \<subseteq> {..<n}" by (simp_all add: X_def s1)
    have l: "LO s1 q = map_spmf (\<lambda>y. (trans_ans f q (fst y), (), snd y)) (game_oracle b None False K s2 q)"
      by (simp add: LO_def s1 e cv_def map_spmf_conv_bind_spmf split_def)
    have r: "game_oracle b None False (trK n f K) s2 q
        = map_spmf (apfst (trans_ans f q)) (game_oracle b None False K s2 q)"
      by (rule trans_step[OF K sb])
    show ?thesis unfolding l r spmf_rel_map
    proof (rule rel_spmf_reflI)
      fix y assume y: "y \<in> set_spmf (game_oracle b None False K s2 q)"
      obtain a s' where ys: "y = (a, s')" by (cases y)
      have "rcorrupted (fst s') \<subseteq> {..<n}" using y sb unfolding ys by (rule go_corrupted_sub)
      then show "(case (trans_ans f q (fst y), (), snd y) of (a, s1') \<Rightarrow> \<lambda>(b', s2'). a = b' \<and> X s1' s2')
          (apfst (trans_ans f q) y)"
        by (simp add: ys X_def)
    qed
  qed
  have bisim: "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> X s1' s2') (exec_gpv LO \<A> ((), stL))
      (exec_gpv (game_oracle b None False (trK n f K)) \<A> stL)"
    by (rule exec_gpv_oracle_bisim'[where X=X]) (simp add: X_def sub, rule step)
  have "rel_spmf (=) (map_spmf fst (exec_gpv LO \<A> ((), stL)))
      (map_spmf fst (exec_gpv (game_oracle b None False (trK n f K)) \<A> stL))"
    unfolding spmf_rel_map by (rule rel_spmf_mono[OF bisim]) auto
  then have "map_spmf fst (exec_gpv LO \<A> ((), stL))
      = map_spmf fst (exec_gpv (game_oracle b None False (trK n f K)) \<A> stL)"
    by (simp add: spmf_rel_eq)
  moreover have "map_spmf (\<lambda>x. fst (fst x)) (exec_gpv (game_oracle b None False K) (inline (cv f) \<A> ()) stL)
      = map_spmf fst (exec_gpv LO \<A> ((), stL))"
    by (simp add: exec_gpv_inline LO_def spmf.map_comp o_def split_def)
  ultimately show ?thesis by simp
qed

end

section \<open>The simulator\<close>

context adaptive_keygen
begin

text \<open>Views, openings and the translation, with the sessions read by index.\<close>

definition pv :: "nat set \<Rightarrow> 'ek list \<Rightarrow> 'r list \<Rightarrow> ('pub \<times> 'v) list" where
  "pv C eks rs = map (\<lambda>i. (pub (eks ! i), view C (rs ! i))) [0..<length slot_list]"

definition os :: "nat set \<Rightarrow> 'ek list \<Rightarrow> 'r list \<Rightarrow> 'x list \<Rightarrow> 'o list" where
  "os C eks rs xs = map (\<lambda>i. sopn C (rs ! i) (eks ! i) (xs ! i)) [0..<length slot_list]"

definition simf :: "nat set \<Rightarrow> 'ek list \<Rightarrow> 'r list \<Rightarrow> ('slot \<Rightarrow> nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'slot \<Rightarrow> 'sh \<Rightarrow> 'sh" where
  "simf C eks rs g j s v = (case map_of (zip slot_list [0..<length slot_list]) s of
       Some i \<Rightarrow> tr C (ssh (pub (eks ! i)) (rs ! i)) (g s) j v | None \<Rightarrow> v)"

definition shq :: "nat set \<Rightarrow> ('slot, 'c) rquery list" where
  "shq C = concat (map (\<lambda>s. map (\<lambda>j. QShare j s) (sorted_list_of_set C)) slot_list)"

text \<open>
  The simulator: read every public key; run every session honestly up to its checks, with the
  public parameters of those keys; let the adversary make its corruptions on that run and
  repeat them towards the functionality; read the corrupted parties' ideal shares; publish the
  simulated openings; from then on pass every query through, translating the shares in the
  answers.
\<close>

definition sim3 :: "('pub, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) stage2 \<Rightarrow> nat set \<Rightarrow> 'ek list \<Rightarrow> 'r list \<Rightarrow> 'x list
    \<Rightarrow> ('slot \<Rightarrow> nat \<Rightarrow> 'sh) \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "sim3 \<A> C eks rs xs g = do {
     (b', _) \<leftarrow> inline (cv (simf C eks rs g)) (\<A> C (pv C eks rs) (os C eks rs xs)) ();
     Done b' }"

definition sim2 :: "(('pub \<times> 'v) list \<Rightarrow> nat option) \<Rightarrow> ('pub, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) stage2
    \<Rightarrow> 'ek list \<Rightarrow> 'r list \<Rightarrow> 'x list \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "sim2 \<sigma> \<A> eks rs xs = (let C = arun \<sigma> (cstep n d) d {} (\<lambda>C. pv C eks rs) in
     corrupt_all (sorted_list_of_set C)
       (ask_all (shq C) Map.empty (\<lambda>T. sim3 \<A> C eks rs xs (\<lambda>s i. sh_ans (T (QShare i s))))))"

definition sim :: "(('pub \<times> 'v) list \<Rightarrow> nat option) \<Rightarrow> ('pub, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) stage2
    \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "sim \<sigma> \<A> = ask_all (map QEk slot_list) Map.empty (\<lambda>T. do {
     rx \<leftarrow> lift_spmf (pair_spmf (iid (length slot_list) \<mu>) (iid (length slot_list) aux));
     sim2 \<sigma> \<A> (map (\<lambda>s. ek_ans (T (QEk s))) slot_list) (fst rx) (snd rx) })"

subsection \<open>What the simulator's run amounts to, for a fixed table of the functionality\<close>

lemma exec_sim2:
  assumes K: "\<And>s. s \<in> slots \<Longrightarrow> K s \<noteq> None"
  shows "map_spmf fst (exec_gpv (game_oracle b None False K) (sim2 \<sigma> \<A> eks rs xs) (rinit, Map.empty))
       = (let C = arun \<sigma> (cstep n d) d {} (\<lambda>C. pv C eks rs) in
          map_spmf fst (exec_gpv (game_oracle b None False (trK n (simf C eks rs (\<lambda>s i. sh_of K s ! i)) K))
             (\<A> C (pv C eks rs) (os C eks rs xs)) (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty)))"
proof -
  define C where "C = arun \<sigma> (cstep n d) d {} (\<lambda>C. pv C eks rs)"
  have "C \<in> csets n d" unfolding C_def by (rule arun_csets) (simp add: csets_def)
  then have Csub: "C \<subseteq> {..<n}" and Ccard: "card C \<le> d" by (simp_all add: csets_def)
  have fC: "finite C" using Csub by (rule finite_subset) simp
  let ?st = "rinit\<lparr>rcorrupted := C\<rparr>"
  let ?k2 = "\<lambda>T :: ('slot, 'c) rquery \<rightharpoonup> ('ek, 'dk, 'sh, 'c, 'k) ranswer. sim3 \<A> C eks rs xs (\<lambda>s i. sh_ans (T (QShare i s)))"
  define ans2 :: "('slot, 'c) rquery \<Rightarrow> ('ek, 'dk, 'sh, 'c, 'k) ranswer"
    where "ans2 q = (case q of QShare j s \<Rightarrow> AShare (sh_of K s ! j) | _ \<Rightarrow> ARefused)" for q
  define T2 where "T2 = (\<lambda>q. if q \<in> set (shq C) then Some (ans2 q) else None)"
  have s2: "sim2 \<sigma> \<A> eks rs xs = corrupt_all (sorted_list_of_set C) (ask_all (shq C) Map.empty ?k2)"
    by (simp add: sim2_def C_def Let_def)
  have r0: "rinit\<lparr>rcorrupted := rcorrupted rinit \<union> set (sorted_list_of_set C)\<rparr> = ?st"
    using fC by (simp add: rinit_def)
  have c0: "exec_gpv (game_oracle b None False K) (corrupt_all (sorted_list_of_set C) (ask_all (shq C) Map.empty ?k2)) (rinit, Map.empty)
        = exec_gpv (game_oracle b None False K) (ask_all (shq C) Map.empty ?k2)
            (rinit\<lparr>rcorrupted := rcorrupted rinit \<union> set (sorted_list_of_set C)\<rparr>, Map.empty)"
    using exec_corrupt_all[where js="sorted_list_of_set C" and st=rinit and L=Map.empty and b=b and K=K
        and g="ask_all (shq C) Map.empty ?k2"] fC Csub Ccard
    by (simp add: rinit_def)
  have 1: "exec_gpv (game_oracle b None False K) (sim2 \<sigma> \<A> eks rs xs) (rinit, Map.empty)
        = exec_gpv (game_oracle b None False K) (ask_all (shq C) Map.empty ?k2) (?st, Map.empty)"
    unfolding s2 using c0 by (simp only: r0)
  have 2: "exec_gpv (game_oracle b None False K) (ask_all (shq C) Map.empty ?k2) (?st, Map.empty)
        = exec_gpv (game_oracle b None False K) (?k2 T2) (?st, Map.empty)"
    unfolding T2_def
  proof (rule exec_ask_all)
    fix q :: "('slot, 'c) rquery" assume "q \<in> set (shq C)"
    then obtain j s where q: "q = QShare j s" "j \<in> C" "s \<in> slots" using fC by (auto simp add: shq_def)
    show "game_oracle b None False K (?st, Map.empty) q = return_spmf (ans2 q, (?st, Map.empty))"
      by (simp add: q ans2_def get_share_def)
  qed
  have f: "simf C eks rs (\<lambda>s i. sh_ans (T2 (QShare i s))) = simf C eks rs (\<lambda>s i. sh_of K s ! i)"
  proof (intro ext)
    fix j s v
    show "simf C eks rs (\<lambda>s i. sh_ans (T2 (QShare i s))) j s v = simf C eks rs (\<lambda>s i. sh_of K s ! i) j s v"
    proof (cases "map_of (zip slot_list [0..<length slot_list]) s")
      case None show ?thesis unfolding simf_def None by simp
    next
      case (Some i)
      then have s: "s \<in> slots" by (auto dest!: map_of_SomeD set_zip_leftD)
      have "tr C w (\<lambda>i. sh_ans (T2 (QShare i s))) = tr C w (\<lambda>i. sh_of K s ! i)" for w
        by (rule tr_local) (use s fC in \<open>auto simp add: T2_def shq_def ans2_def\<close>)
      then show ?thesis unfolding simf_def Some by simp
    qed
  qed
  have 3: "map_spmf fst (exec_gpv (game_oracle b None False K) (?k2 T2) (?st, Map.empty))
        = map_spmf fst (exec_gpv (game_oracle b None False (trK n (simf C eks rs (\<lambda>s i. sh_of K s ! i)) K))
            (\<A> C (pv C eks rs) (os C eks rs xs)) (?st, Map.empty))"
  proof -
    have "map_spmf fst (exec_gpv (game_oracle b None False K) (?k2 T2) (?st, Map.empty))
        = map_spmf (\<lambda>x. fst (fst x)) (exec_gpv (game_oracle b None False K)
            (inline (cv (simf C eks rs (\<lambda>s i. sh_of K s ! i))) (\<A> C (pv C eks rs) (os C eks rs xs)) ()) (?st, Map.empty))"
      by (simp add: sim3_def f exec_gpv_bind map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
    also have "\<dots> = map_spmf fst (exec_gpv (game_oracle b None False (trK n (simf C eks rs (\<lambda>s i. sh_of K s ! i)) K))
            (\<A> C (pv C eks rs) (os C eks rs xs)) (?st, Map.empty))"
    proof (rule exec_cv[OF K])
      have "rcorrupted (rinit\<lparr>rcorrupted := C\<rparr>) = C" by (simp add: rinit_def)
      then show "rcorrupted (fst (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty :: nat \<rightharpoonup> 'sh)) \<subseteq> {..<n}"
        using Csub by simp
    qed
    finally show ?thesis .
  qed
  show ?thesis unfolding 1 2 3 by (simp add: C_def Let_def)
qed

subsection \<open>Reading the sessions by index\<close>

lemma by_index:
  assumes l: "length rs = length slot_list" "length ks = length slot_list" "length xs = length slot_list"
  defines "K \<equiv> map_of (zip slot_list ks)"
  shows "pview' C (zip rs (zip ks xs)) = pv C (map (ek_of K) slot_list) rs"
    and "opns' C (zip rs (zip ks xs)) = os C (map (ek_of K) slot_list) rs xs"
    and "Ksim C (zip rs (zip ks xs)) = trK n (simf C (map (ek_of K) slot_list) rs (\<lambda>s i. sh_of K s ! i)) K"
proof -
  have Kn: "K (slot_list ! i) = Some (ks ! i)" if "i < length slot_list" for i
    unfolding K_def using that l distinct_slots by (simp add: map_of_zip_nth)
  have ekn: "ek_of K (slot_list ! i) = fst (ks ! i)" if "i < length slot_list" for i
    using that Kn[OF that] by (simp add: ek_of_def)
  show "pview' C (zip rs (zip ks xs)) = pv C (map (ek_of K) slot_list) rs"
    unfolding pview'_def pv_def map_zip3_nth[OF l]
    by (rule map_cong[OF refl]) (simp add: split_def ekn)
  show "opns' C (zip rs (zip ks xs)) = os C (map (ek_of K) slot_list) rs xs"
    unfolding opns'_def os_def map_zip3_nth[OF l]
    by (rule map_cong[OF refl]) (simp add: split_def ekn)
  show "Ksim C (zip rs (zip ks xs)) = trK n (simf C (map (ek_of K) slot_list) rs (\<lambda>s i. sh_of K s ! i)) K"
  proof (rule ext)
    fix s
    show "Ksim C (zip rs (zip ks xs)) s = trK n (simf C (map (ek_of K) slot_list) rs (\<lambda>s i. sh_of K s ! i)) K s"
    proof (cases "s \<in> slots")
      case False
      then have "K s = None" unfolding K_def using l by simp
      moreover have "Ksim C (zip rs (zip ks xs)) s = None" using False l by (simp add: Ksim_def)
      ultimately show ?thesis by (simp add: trK_def)
    next
      case True
      then obtain i where i: "i < length slot_list" "s = slot_list ! i" by (auto simp add: in_set_conv_nth)
      have ix: "map_of (zip slot_list [0..<length slot_list]) s = Some i"
        using i distinct_slots by (simp add: map_of_zip_nth)
      have "Ksim C (zip rs (zip ks xs)) s = Some ((\<lambda>(r, (ek, dk, sh), x).
          (ek, dk, map (\<lambda>j. tr C (ssh (pub ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n])) (rs ! i, ks ! i, xs ! i))"
        unfolding Ksim_def i(2) using i(1) l distinct_slots by (simp add: map_of_zip_nth)
      then show ?thesis
        using Kn[OF i(1)] ekn[OF i(1)] ix i(1)
        by (simp add: trK_def simf_def i(2)[symmetric] split_def sh_of_def)
    qed
  qed
qed

lemma f_keygen_Some:
  assumes "length ks = length slot_list" "s \<in> slots"
  shows "map_of (zip slot_list ks) s \<noteq> None"
  using assms by simp

subsection \<open>The theorem\<close>

theorem real_is_ideal: "real_game b \<sigma> \<A> = release_game b (sim \<sigma> \<A>)"
proof -
  let ?M = "length slot_list"
  define body where "body C pvw ops K' = map_spmf fst (exec_gpv (game_oracle b None False K') (\<A> C pvw ops)
      (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty))" for C pvw ops K'
  have R: "real_game b \<sigma> \<A> = iid ?M (pair_spmf \<mu> (pair_spmf key_and_shares aux))
      \<bind> (\<lambda>ws. let C = corr' \<sigma> ws in body C (pview' C ws) (opns' C ws) (Ksim C ws))"
  proof -
    have "real_game b \<sigma> \<A>
        = map_spmf (\<lambda>zs. let C = corr \<sigma> zs in (C, pview C zs, opns zs, Kreal zs)) (iid ?M (pair_spmf pgen \<mu>))
          \<bind> (\<lambda>t. body (fst t) (fst (snd t)) (fst (snd (snd t))) (snd (snd (snd t))))"
      by (simp add: real_game_def body_def bind_map_spmf o_def Let_def split_def map_spmf_conv_bind_spmf)
    also have "\<dots> = map_spmf (\<lambda>ws. let C = corr' \<sigma> ws in (C, pview' C ws, opns' C ws, Ksim C ws))
            (iid ?M (pair_spmf \<mu> (pair_spmf key_and_shares aux)))
          \<bind> (\<lambda>t. body (fst t) (fst (snd t)) (fst (snd (snd t))) (snd (snd (snd t))))"
      by (simp only: pool_adaptive)
    also have "\<dots> = iid ?M (pair_spmf \<mu> (pair_spmf key_and_shares aux))
      \<bind> (\<lambda>ws. let C = corr' \<sigma> ws in body C (pview' C ws) (opns' C ws) (Ksim C ws))"
      by (simp add: bind_map_spmf o_def Let_def)
    finally show ?thesis .
  qed
  have U: "iid ?M (pair_spmf \<mu> (pair_spmf key_and_shares aux)) \<bind> F
      = iid ?M key_and_shares \<bind> (\<lambda>ks. iid ?M \<mu> \<bind> (\<lambda>rs. iid ?M aux \<bind> (\<lambda>xs. F (zip rs (zip ks xs)))))"
    for F :: "('r \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x) list \<Rightarrow> bool spmf"
  proof -
    have z: "iid ?M (pair_spmf \<mu> (pair_spmf key_and_shares aux))
        = map_spmf (\<lambda>(rs, kx). zip rs kx) (pair_spmf (iid ?M \<mu>)
            (map_spmf (\<lambda>(ks, xs). zip ks xs) (pair_spmf (iid ?M key_and_shares) (iid ?M aux))))"
      by (simp only: iid_unzip)
    have "iid ?M (pair_spmf \<mu> (pair_spmf key_and_shares aux)) \<bind> F
        = iid ?M \<mu> \<bind> (\<lambda>rs. iid ?M key_and_shares \<bind> (\<lambda>ks. iid ?M aux \<bind> (\<lambda>xs. F (zip rs (zip ks xs)))))"
      unfolding z by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
    also have "\<dots> = iid ?M key_and_shares \<bind> (\<lambda>ks. iid ?M \<mu> \<bind> (\<lambda>rs. iid ?M aux \<bind> (\<lambda>xs. F (zip rs (zip ks xs)))))"
      by (rule bind_commute_spmf)
    finally show ?thesis .
  qed
  have I: "release_game b (sim \<sigma> \<A>) = iid ?M key_and_shares \<bind> (\<lambda>ks. iid ?M \<mu> \<bind> (\<lambda>rs. iid ?M aux \<bind> (\<lambda>xs.
        let K = map_of (zip slot_list ks); eks = map (ek_of K) slot_list;
            C = arun \<sigma> (cstep n d) d {} (\<lambda>C. pv C eks rs)
        in body C (pv C eks rs) (os C eks rs xs) (trK n (simf C eks rs (\<lambda>s i. sh_of K s ! i)) K))))"
  proof -
    have per: "map_spmf fst (exec_gpv (game_oracle b None False K) (sim \<sigma> \<A>) (rinit, Map.empty))
        = iid ?M \<mu> \<bind> (\<lambda>rs. iid ?M aux \<bind> (\<lambda>xs.
            let eks = map (ek_of K) slot_list; C = arun \<sigma> (cstep n d) d {} (\<lambda>C. pv C eks rs)
            in body C (pv C eks rs) (os C eks rs xs) (trK n (simf C eks rs (\<lambda>s i. sh_of K s ! i)) K)))"
      if K: "\<And>s. s \<in> slots \<Longrightarrow> K s \<noteq> None" for K
    proof -
      define ans1 :: "('slot, 'c) rquery \<Rightarrow> ('ek, 'dk, 'sh, 'c, 'k) ranswer"
        where "ans1 q = (case q of QEk s \<Rightarrow> AEk (ek_of K s) | _ \<Rightarrow> ARefused)" for q
      define T1 where "T1 = (\<lambda>q. if q \<in> set (map QEk slot_list) then Some (ans1 q) else None)"
      let ?k1 = "\<lambda>T :: ('slot, 'c) rquery \<rightharpoonup> ('ek, 'dk, 'sh, 'c, 'k) ranswer. do {
         rx \<leftarrow> lift_spmf (pair_spmf (iid (length slot_list) \<mu>) (iid (length slot_list) aux));
         sim2 \<sigma> \<A> (map (\<lambda>s. ek_ans (T (QEk s))) slot_list) (fst rx) (snd rx) }"
      have a: "exec_gpv (game_oracle b None False K) (sim \<sigma> \<A>) (rinit, Map.empty)
          = exec_gpv (game_oracle b None False K) (?k1 T1) (rinit, Map.empty)"
        unfolding sim_def T1_def
      proof (rule exec_ask_all)
        fix q :: "('slot, 'c) rquery" assume "q \<in> set (map QEk slot_list)"
        then obtain s where q: "q = QEk s" "s \<in> slots" by auto
        show "game_oracle b None False K (rinit, Map.empty) q = return_spmf (ans1 q, (rinit, Map.empty))"
          by (simp add: q ans1_def)
      qed
      have eks: "map (\<lambda>s. ek_ans (T1 (QEk s))) slot_list = map (ek_of K) slot_list"
        by (rule map_cong[OF refl]) (simp add: T1_def ans1_def)
      have "map_spmf fst (exec_gpv (game_oracle b None False K) (?k1 T1) (rinit, Map.empty))
          = pair_spmf (iid ?M \<mu>) (iid ?M aux) \<bind> (\<lambda>rx. map_spmf fst (exec_gpv (game_oracle b None False K)
              (sim2 \<sigma> \<A> (map (ek_of K) slot_list) (fst rx) (snd rx)) (rinit, Map.empty)))"
        by (simp add: eks exec_gpv_bind map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
      also have "\<dots> = iid ?M \<mu> \<bind> (\<lambda>rs. iid ?M aux \<bind> (\<lambda>xs.
            let eks = map (ek_of K) slot_list; C = arun \<sigma> (cstep n d) d {} (\<lambda>C. pv C eks rs)
            in body C (pv C eks rs) (os C eks rs xs) (trK n (simf C eks rs (\<lambda>s i. sh_of K s ! i)) K)))"
        by (simp add: exec_sim2[OF K] pair_spmf_alt_def bind_spmf_assoc body_def Let_def)
      finally show ?thesis unfolding a .
    qed
    have "release_game b (sim \<sigma> \<A>) = iid ?M key_and_shares \<bind> (\<lambda>ks.
        map_spmf fst (exec_gpv (game_oracle b None False (map_of (zip slot_list ks))) (sim \<sigma> \<A>) (rinit, Map.empty)))"
      by (simp add: release_game_def guessed_game_def f_keygen_def bind_map_spmf o_def split_def map_spmf_conv_bind_spmf)
    also have "\<dots> = iid ?M key_and_shares \<bind> (\<lambda>ks. iid ?M \<mu> \<bind> (\<lambda>rs. iid ?M aux \<bind> (\<lambda>xs.
        let K = map_of (zip slot_list ks); eks = map (ek_of K) slot_list;
            C = arun \<sigma> (cstep n d) d {} (\<lambda>C. pv C eks rs)
        in body C (pv C eks rs) (os C eks rs xs) (trK n (simf C eks rs (\<lambda>s i. sh_of K s ! i)) K))))"
    proof (rule bind_spmf_cong[OF refl])
      fix ks assume "ks \<in> set_spmf (iid ?M key_and_shares)"
      then have lk: "length ks = ?M" by (rule set_iid_length)
      show "map_spmf fst (exec_gpv (game_oracle b None False (map_of (zip slot_list ks))) (sim \<sigma> \<A>) (rinit, Map.empty))
          = iid ?M \<mu> \<bind> (\<lambda>rs. iid ?M aux \<bind> (\<lambda>xs.
        let K = map_of (zip slot_list ks); eks = map (ek_of K) slot_list;
            C = arun \<sigma> (cstep n d) d {} (\<lambda>C. pv C eks rs)
        in body C (pv C eks rs) (os C eks rs xs) (trK n (simf C eks rs (\<lambda>s i. sh_of K s ! i)) K)))"
        by (subst per) (use lk in \<open>simp_all add: Let_def\<close>)
    qed
    finally show ?thesis .
  qed
  show ?thesis unfolding R U I
  proof (intro bind_spmf_cong refl)
    fix ks rs xs
    assume "ks \<in> set_spmf (iid ?M key_and_shares)" "rs \<in> set_spmf (iid ?M \<mu>)" "xs \<in> set_spmf (iid ?M aux)"
    then have l: "length rs = ?M" "length ks = ?M" "length xs = ?M" by (auto dest: set_iid_length)
    show "(let C = corr' \<sigma> (zip rs (zip ks xs)) in body C (pview' C (zip rs (zip ks xs))) (opns' C (zip rs (zip ks xs)))
            (Ksim C (zip rs (zip ks xs))))
        = (let K = map_of (zip slot_list ks); eks = map (ek_of K) slot_list;
            C = arun \<sigma> (cstep n d) d {} (\<lambda>C. pv C eks rs)
        in body C (pv C eks rs) (os C eks rs xs) (trK n (simf C eks rs (\<lambda>s i. sh_of K s ! i)) K))"
      by (simp add: Let_def corr'_def by_index[OF l])
  qed
qed

text \<open>
  The protocol game with adaptive corruptions and erasures is bounded by the IND-CCA advantage
  of an explicit adversary: the release reduction run on the simulator.
\<close>

theorem adaptive_keygen_secure:
  "real_adv \<sigma> \<A> \<le> length slot_list * cca_adv (release_reduction (sim \<sigma> \<A>))"
  unfolding real_adv_def real_is_ideal using release_secure[of "sim \<sigma> \<A>"] by (simp add: release_adv_def)

end

end
