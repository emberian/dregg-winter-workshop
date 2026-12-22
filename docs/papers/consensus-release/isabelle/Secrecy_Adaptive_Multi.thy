theory Secrecy_Adaptive_Multi
  imports Secrecy_Adaptive
begin

text \<open>
  Several challenge ciphertexts under late corruption.

  After the keys the adversary obtains n + 1 challenge ciphertexts one after another. For each
  it names a context (with it the rogue keys) and two messages, after it has seen the
  ciphertexts before; every challenge is sealed to the left message or every one to the right.
  Before, between and after the challenges it queries the pad and derivation oracles. Until the
  last challenge an opening query is answered if it covers only atoms of the set opened from
  the start; after the last challenge the opening oracle refuses only what would make the
  opened set satisfy the formula. A request with an invalid message pair ends the run with the
  guess False.

  The challenger seals through the oracles: one derivation query at (message key, digest) and
  one pad query per leaf (\<open>asealg\<close>). The first result is that the single-challenge game of
  theory \<open>Secrecy_Adaptive\<close> is that program run against the lazily sampled oracles
  (\<open>agame_plain\<close>): the oracle \<open>orc Real\<close>, which holds the challenge's points in its parameters,
  is the plain oracle whose tables hold them (\<open>orc_aporc\<close>). The second is the hybrid over the
  challenges as an identity of games (\<open>mgame_hyb\<close>): the game whose challenge k carries the bit
  b is the single-challenge game for an explicit adversary that seals the other challenges
  itself, through its oracles, and refuses by itself the opening queries that the game with
  several challenges refuses between challenge k and the last one. The theorem
  \<open>multi_secrecy\<close> is the sum over the challenges of the bound of \<open>adaptive_secrecy\<close>, with one
  derivation point and one pad point per leaf added to the query counts for each challenge
  the adversary of the hybrid step seals.

  Not covered: an opening outside the initially opened set between two challenges. The
  single-challenge theorem gives stage 0 only the openings inside that set, and the adversary
  of hybrid step k runs everything before challenge k in its stage 0.
\<close>

section \<open>Tools\<close>

text \<open>A function of the state that commutes with every oracle step commutes with a run.\<close>

lemma exec_gpv_proj:
  assumes "\<And>s q. O2 (f s) q = map_spmf (\<lambda>(r, s'). (r, f s')) (O1 s q)"
  shows "exec_gpv O2 A (f s) = map_spmf (\<lambda>(r, s'). (r, f s')) (exec_gpv O1 A s)"
proof -
  have "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s2' = f s1') (exec_gpv O1 A s) (exec_gpv O2 A (f s))"
  proof (rule exec_gpv_oracle_bisim'[where X="\<lambda>s1 s2. s2 = f s1"])
    show "f s = f s" ..
  next
    fix s1 s2 x
    assume X: "s2 = f s1"
    show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s2' = f s1') (O1 s1 x) (O2 s2 x)"
      unfolding X assms by (auto simp add: spmf_rel_map intro!: rel_spmf_reflI)
  qed
  then have "rel_spmf (=) (map_spmf (\<lambda>(r, s'). (r, f s')) (exec_gpv O1 A s)) (exec_gpv O2 A (f s))"
    unfolding spmf_rel_map by (rule rel_spmf_mono) auto
  then show ?thesis by (simp add: spmf_rel_eq)
qed

lemma spmf_bind_cong_T:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) True = spmf (g x) True"
  shows "spmf (bind_spmf p f) True = spmf (bind_spmf p g) True"
proof (rule order_antisym)
  show "spmf (bind_spmf p f) True \<le> spmf (bind_spmf p g) True" by (rule spmf_bind_mono) (simp add: assms)
  show "spmf (bind_spmf p g) True \<le> spmf (bind_spmf p f) True" by (rule spmf_bind_mono) (simp add: assms)
qed

text \<open>Two samplers move below three others, the second of which may depend on nothing of
  them.\<close>

lemma bind_sink3:
  "bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf D (\<lambda>d. bind_spmf E (\<lambda>e. bind_spmf F (\<lambda>f. Y a b d e f)))))
   = bind_spmf D (\<lambda>d. bind_spmf E (\<lambda>e. bind_spmf F (\<lambda>f. bind_spmf B (\<lambda>b. bind_spmf A (\<lambda>a. Y a b d e f)))))"
proof -
  have "bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf D (\<lambda>d. bind_spmf E (\<lambda>e. bind_spmf F (\<lambda>f. Y a b d e f)))))
      = bind_spmf D (\<lambda>d. bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf E (\<lambda>e. bind_spmf F (\<lambda>f. Y a b d e f)))))"
    by (rule bind_rot3)
  also have "\<dots> = bind_spmf D (\<lambda>d. bind_spmf E (\<lambda>e. bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf F (\<lambda>f. Y a b d e f)))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_rot3)
  also have "\<dots> = bind_spmf D (\<lambda>d. bind_spmf E (\<lambda>e. bind_spmf F (\<lambda>f. bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. Y a b d e f)))))"
    by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl]) (rule bind_rot3)
  also have "\<dots> = bind_spmf D (\<lambda>d. bind_spmf E (\<lambda>e. bind_spmf F (\<lambda>f. bind_spmf B (\<lambda>b. bind_spmf A (\<lambda>a. Y a b d e f)))))"
    by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  finally show ?thesis .
qed

subsection \<open>Query bounds of composed programs\<close>

lemma ibb_bind:
  assumes "interaction_bounded_by c g n" "\<And>x. interaction_bounded_by c (f x) m"
  shows "interaction_bounded_by c (bind_gpv g f) (n + m)"
proof (rule interaction_bounded_by_mono)
  show "interaction_bounded_by c (bind_gpv g f) (n + (SUP x\<in>results'_gpv g. m))"
    by (rule interaction_bounded_by_bindI[where m="\<lambda>_. m"]) (rule assms)+
  show "n + (SUP x\<in>results'_gpv g. m) \<le> n + m"
    by (intro add_left_mono SUP_least) simp
qed

lemma ibb'_bind:
  assumes "interaction_bounded_by' c g n" "\<And>x. interaction_bounded_by' c (f x) m"
  shows "interaction_bounded_by' c (bind_gpv g f) (n + m)"
  using ibb_bind[of c g "enat n" f "enat m"] assms by simp

lemma ibb'_bind0:
  assumes "interaction_bounded_by' c g n" "\<And>x. interaction_bounded_by' c (f x) 0"
  shows "interaction_bounded_by' c (bind_gpv g f) n"
  using ibb'_bind[OF assms] by simp

lemma ibb'_lift_bind:
  assumes "\<And>x. interaction_bounded_by' c (f x) n"
  shows "interaction_bounded_by' c (bind_gpv (lift_spmf p) f) n"
  using assms by simp

lemma ibb'_Pause_cons:
  assumes "c out" "\<And>x. interaction_bounded_by' c (k x) n"
  shows "interaction_bounded_by' c (Pause out k) (Suc n)"
  using assms by (simp add: one_enat_def zero_enat_def)

lemma ibb'_Pause_skip:
  assumes "\<not> c out" "\<And>x. interaction_bounded_by' c (k x) n"
  shows "interaction_bounded_by' c (Pause out k) n"
  using assms by simp

section \<open>Refusing some queries without asking\<close>

text \<open>\<open>flt rf A\<close> is A with every query q for which \<open>rf q = Some r\<close> answered r on the spot;
  the other queries go to the oracle. Against any oracle it is A against the oracle that
  refuses those queries (\<open>exec_flt\<close>).\<close>

definition fcal :: "('o \<Rightarrow> 'i option) \<Rightarrow> unit \<Rightarrow> 'o \<Rightarrow> ('i \<times> unit, 'o, 'i) gpv" where
  "fcal rf u q = (case rf q of Some r \<Rightarrow> Done (r, u) | None \<Rightarrow> Pause q (\<lambda>r. Done (r, u)))"

definition flt :: "('o \<Rightarrow> 'i option) \<Rightarrow> ('x, 'o, 'i) gpv \<Rightarrow> ('x, 'o, 'i) gpv" where
  "flt rf A = map_gpv fst id (inline (fcal rf) A ())"

definition forc :: "('o \<Rightarrow> 'i option) \<Rightarrow> ('s \<Rightarrow> 'o \<Rightarrow> ('i \<times> 's) spmf) \<Rightarrow> 's \<Rightarrow> 'o \<Rightarrow> ('i \<times> 's) spmf" where
  "forc rf cal s q = (case rf q of Some r \<Rightarrow> return_spmf (r, s) | None \<Rightarrow> cal s q)"

lemma exec_flt: "exec_gpv cal (flt rf A) s = exec_gpv (forc rf cal) A s"
proof -
  define C where "C = (\<lambda>(u :: unit, s') y. map_spmf (\<lambda>((z, u'), s''). (z, u', s'')) (exec_gpv cal (fcal rf u y) s'))"
  have C: "C (Pair () s') y = map_spmf (\<lambda>(r, s''). (r, Pair () s'')) (forc rf cal s' y)" for s' y
    by (simp add: C_def fcal_def forc_def map_spmf_conv_bind_spmf split_def split: option.split)
  have "exec_gpv C A (Pair () s) = map_spmf (\<lambda>(r, s''). (r, Pair () s'')) (exec_gpv (forc rf cal) A s)"
    by (rule exec_gpv_proj[where f="Pair ()"]) (rule C)
  then show ?thesis
    unfolding flt_def exec_gpv_map_gpv_id exec_gpv_inline C_def[symmetric]
    by (simp add: spmf.map_comp o_def split_def)
qed

lemma flt_lossless:
  assumes "lossless_gpv \<I>_full A"
  shows "lossless_gpv \<I>_full (flt rf A)"
proof -
  have "lossless_gpv \<I>_full (inline (fcal rf) A ())"
    by (rule lossless_inline[where \<I>=\<I>_full]) (auto simp add: assms fcal_def split: option.split)
  then show ?thesis by (simp add: flt_def)
qed

lemma flt_bound:
  assumes "interaction_bounded_by' c A n"
  shows "interaction_bounded_by' c (flt rf A) n"
proof -
  have "interaction_bounded_by c (inline (fcal rf) A ()) (enat n * 1)"
  proof (rule interaction_bounded_by_inline[where consider'=c, OF assms])
    show "interaction_bounded_by c (fcal rf s x) 1" if "c x" for s x
      using that by (auto simp add: fcal_def split: option.split)
    show "interaction_bounded_by c (fcal rf s x) 0" if "\<not> c x" for s x
      using that by (auto simp add: fcal_def split: option.split)
  qed
  then show ?thesis by (simp add: flt_def interaction_bounded_by_map_gpv_id)
qed

section \<open>Several challenges as one program\<close>

text \<open>
  A request is (context, left message, right message, state). \<open>sl b ctx m0 m1\<close> is the program
  that seals a request with the bit b; \<open>vd\<close> says which message pairs are valid.

  \<open>mstp\<close>: one challenge, then the continuation with the state and the ciphertext, or the
  end of the run if the pair is invalid. \<open>maft n\<close>: after a challenge, with n challenges to
  come; it ends with the last state and ciphertext. \<open>mpre n\<close>: stage 0 and the n + 1
  challenges. Challenge i carries the bit \<open>bs i\<close>.
\<close>

definition mstp where
  "mstp sl vd b r k = (case r of (ctx, m0, m1, st) \<Rightarrow>
     if vd m0 m1 then bind_gpv (sl b ctx m0 m1) (k st) else Done None)"

lemma mstp_tuple:
  "mstp sl vd b (ctx, m0, m1, st) k = (if vd m0 m1 then bind_gpv (sl b ctx m0 m1) (k st) else Done None)"
  by (simp add: mstp_def)

primrec maft where
  "maft 0 sl vd bs \<A>c i st ct = Done (Some (st, ct))"
| "maft (Suc n) sl vd bs \<A>c i st ct
     = bind_gpv (\<A>c st ct) (\<lambda>r. mstp sl vd (bs (Suc i)) r (maft n sl vd bs \<A>c (Suc i)))"

definition mpre where
  "mpre n sl vd bs A0 \<A>c = bind_gpv A0 (\<lambda>r. mstp sl vd (bs 0) r (maft n sl vd bs \<A>c 0))"

text \<open>The first m challenges from request r on, sealed by whoever runs the adversary; the
  result is the next request, or the first request with an invalid pair.\<close>

primrec madv where
  "madv 0 sl vd bs \<A>c i r = Done r"
| "madv (Suc m) sl vd bs \<A>c i r = (case r of (ctx, m0, m1, st) \<Rightarrow>
     if vd m0 m1 then bind_gpv (sl (bs i) ctx m0 m1) (\<lambda>ct. bind_gpv (\<A>c st ct) (madv m sl vd bs \<A>c (Suc i)))
     else Done r)"

lemma madv_tuple:
  "madv (Suc m) sl vd bs \<A>c i (ctx, m0, m1, st) = (if vd m0 m1
     then bind_gpv (sl (bs i) ctx m0 m1) (\<lambda>ct. bind_gpv (\<A>c st ct) (madv m sl vd bs \<A>c (Suc i)))
     else Done (ctx, m0, m1, st))"
  by simp

lemma mstp_split:
  "mstp sl vd (bs i) r (maft (m + n') sl vd bs \<A>c i)
   = bind_gpv (madv m sl vd bs \<A>c i r) (\<lambda>r'. mstp sl vd (bs (i + m)) r' (maft n' sl vd bs \<A>c (i + m)))"
proof (induction m arbitrary: i r)
  case 0
  show ?case by simp
next
  case (Suc m)
  obtain ctx m0 m1 st where r: "r = (ctx, m0, m1, st)" by (cases r) auto
  show ?case
  proof (cases "vd m0 m1")
    case False
    then show ?thesis unfolding r by (simp add: mstp_tuple)
  next
    case True
    then show ?thesis unfolding r by (simp add: mstp_tuple Suc.IH bind_gpv_assoc)
  qed
qed

lemma madv_cong:
  assumes "\<And>j. i \<le> j \<Longrightarrow> j < i + m \<Longrightarrow> bs j = bs' j"
  shows "madv m sl vd bs \<A>c i r = madv m sl vd bs' \<A>c i r"
  using assms
proof (induction m arbitrary: i r)
  case 0
  show ?case by simp
next
  case (Suc m)
  have b: "bs i = bs' i" by (rule Suc.prems) simp_all
  have ih: "madv m sl vd bs \<A>c (Suc i) = madv m sl vd bs' \<A>c (Suc i)"
    by (rule ext, rule Suc.IH) (rule Suc.prems, simp_all)
  obtain ctx m0 m1 st where r: "r = (ctx, m0, m1, st)" by (cases r) auto
  show ?case unfolding r madv_tuple by (simp add: b ih)
qed

lemma maft_cong:
  assumes "\<And>j. i < j \<Longrightarrow> j \<le> i + n \<Longrightarrow> bs j = bs' j"
  shows "maft n sl vd bs \<A>c i = maft n sl vd bs' \<A>c i"
  using assms
proof (induction n arbitrary: i)
  case 0
  show ?case by (intro ext) simp
next
  case (Suc n)
  have b: "bs (Suc i) = bs' (Suc i)" by (rule Suc.prems) simp_all
  have r: "maft n sl vd bs \<A>c (Suc i) = maft n sl vd bs' \<A>c (Suc i)"
    by (rule Suc.IH) (rule Suc.prems, simp_all)
  show ?case by (intro ext) (simp add: b r)
qed

text \<open>
  Two games over a pair of oracles. \<open>O0\<close> answers until the last challenge, \<open>O1\<close> after it, from
  the state \<open>ij t\<close> where t is the state \<open>O0\<close> ended in.

  \<open>SGg\<close>: one challenge. Stage 0 against \<open>O0\<close>, the sealing program against \<open>O0\<close>, stage 1
  against \<open>O1\<close>. \<open>MGg\<close>: stage 0, n + 1 challenges and the adversary's steps between them
  against \<open>O0\<close>, the last stage against \<open>O1\<close>. An invalid pair gives the guess False.
\<close>

definition SGg where
  "SGg O0 O1 ij sl vd b B0 B1 t0 =
     bind_spmf (exec_gpv O0 B0 t0) (\<lambda>(r, t). case r of (ctx, m0, m1, st) \<Rightarrow>
       if vd m0 m1 then bind_spmf (exec_gpv O0 (sl b ctx m0 m1) t) (\<lambda>(ct, t'). map_spmf fst (exec_gpv O1 (B1 st ct) (ij t')))
       else return_spmf False)"

definition mfin where
  "mfin O1 ij \<A>1 = (\<lambda>(x, t). case x of None \<Rightarrow> return_spmf False
     | Some (st, ct) \<Rightarrow> map_spmf fst (exec_gpv O1 (\<A>1 st ct) (ij t)))"

lemma mfin_None: "mfin O1 ij \<A>1 (None, t) = return_spmf False"
  by (simp add: mfin_def)

definition MGg where
  "MGg O0 O1 ij sl vd n bs A0 \<A>c \<A>1 t0 = bind_spmf (exec_gpv O0 (mpre n sl vd bs A0 \<A>c) t0) (mfin O1 ij \<A>1)"

text \<open>The adversary of hybrid step k. Stage 0: the adversary up to its request k, the earlier
  challenges sealed with the bits \<open>bs\<close>. Stage 1: the m later challenges sealed with \<open>bs\<close>, the
  queries \<open>rf\<close> names refused on the spot until the last of them, then the adversary's last
  stage.\<close>

definition MR0 where "MR0 k sl vd bs A0 \<A>c = bind_gpv A0 (madv k sl vd bs \<A>c 0)"

definition MR1 where
  "MR1 m k rf sl vd bs \<A>c \<A>1 st ct = bind_gpv (flt rf (maft m sl vd bs \<A>c k st ct))
     (\<lambda>x. case x of None \<Rightarrow> Done False | Some (st', ct') \<Rightarrow> \<A>1 st' ct')"

lemma SGg_retag:
  "SGg O0 O1 ij sl vd b (map_gpv (\<lambda>(ctx, m0, m1, st). (ctx, m0, m1, g st)) id B0) B1 t0
   = SGg O0 O1 ij sl vd b B0 (\<lambda>st. B1 (g st)) t0"
  by (simp add: SGg_def exec_gpv_map_gpv_id bind_map_spmf o_def split_def cong: if_cong)

text \<open>The hybrid step as an identity: if \<open>O1\<close> behind the refusals of \<open>rf\<close> is \<open>O0\<close>, the game
  with n + 1 challenges whose challenge k carries the bit b is the single-challenge game with
  the bit b for the adversary of step k.\<close>

lemma mhyb_gen:
  fixes \<A>1 :: "'st \<Rightarrow> 'ct \<Rightarrow> (bool, 'o, 'i) gpv"
  assumes F: "\<And>(M :: (('st \<times> 'ct) option, 'o, 'i) gpv) (f :: ('st \<times> 'ct) option \<Rightarrow> (bool, 'o, 'i) gpv) t.
        exec_gpv O1 (bind_gpv (flt rf M) f) (ij t)
        = bind_spmf (exec_gpv O0 M t) (\<lambda>(x, t'). exec_gpv O1 (f x) (ij t'))"
    and kn: "k \<le> n"
  shows "MGg O0 O1 ij sl vd n (bs(k := b)) A0 \<A>c \<A>1 t0
       = SGg O0 O1 ij sl vd b (MR0 k sl vd bs A0 \<A>c) (MR1 (n - k) k rf sl vd bs \<A>c \<A>1) t0"
proof -
  define n' where "n' = n - k"
  have n: "n = k + n'" using kn by (simp add: n'_def)
  have a1: "madv k sl vd (bs(k := b)) \<A>c 0 r = madv k sl vd bs \<A>c 0 r" for r by (rule madv_cong) simp
  have a2: "maft n' sl vd (bs(k := b)) \<A>c k = maft n' sl vd bs \<A>c k" by (rule maft_cong) simp
  have s0: "mstp sl vd ((bs(k := b)) 0) r (maft (k + n') sl vd (bs(k := b)) \<A>c 0)
      = bind_gpv (madv k sl vd (bs(k := b)) \<A>c 0 r)
          (\<lambda>r'. mstp sl vd ((bs(k := b)) (0 + k)) r' (maft n' sl vd (bs(k := b)) \<A>c (0 + k)))" for r
    by (rule mstp_split[where bs="bs(k := b)" and i=0 and m=k and n'=n'])
  have s: "mstp sl vd ((bs(k := b)) 0) r (maft (k + n') sl vd (bs(k := b)) \<A>c 0)
      = bind_gpv (madv k sl vd bs \<A>c 0 r) (\<lambda>r'. mstp sl vd b r' (maft n' sl vd bs \<A>c k))" for r
    unfolding s0 a1 by (simp add: a2)
  have P: "mpre n sl vd (bs(k := b)) A0 \<A>c
      = bind_gpv (MR0 k sl vd bs A0 \<A>c) (\<lambda>r. mstp sl vd b r (maft n' sl vd bs \<A>c k))"
    unfolding mpre_def MR0_def n s bind_gpv_assoc ..
  define fn where "fn = (\<lambda>x. case x of None \<Rightarrow> Done False | Some (st', ct') \<Rightarrow> \<A>1 st' ct')"
  have fin: "mfin O1 ij \<A>1 = (\<lambda>p. map_spmf fst (exec_gpv O1 (fn (fst p)) (ij (snd p))))"
    by (auto simp add: mfin_def fn_def fun_eq_iff split_def split: option.split)
  have tail: "bind_spmf (exec_gpv O0 (maft n' sl vd bs \<A>c k st ct) t) (mfin O1 ij \<A>1)
      = map_spmf fst (exec_gpv O1 (MR1 n' k rf sl vd bs \<A>c \<A>1 st ct) (ij t))" for st ct t
  proof -
    have "exec_gpv O1 (MR1 n' k rf sl vd bs \<A>c \<A>1 st ct) (ij t)
        = bind_spmf (exec_gpv O0 (maft n' sl vd bs \<A>c k st ct) t) (\<lambda>(x, t'). exec_gpv O1 (fn x) (ij t'))"
      unfolding MR1_def fn_def[symmetric] by (rule F)
    then show ?thesis by (simp add: map_bind_spmf o_def split_def fin)
  qed
  have step: "bind_spmf (exec_gpv O0 (mstp sl vd b r (maft n' sl vd bs \<A>c k)) t) (mfin O1 ij \<A>1)
      = (case r of (ctx, m0, m1, st) \<Rightarrow>
          if vd m0 m1 then bind_spmf (exec_gpv O0 (sl b ctx m0 m1) t)
            (\<lambda>(ct, t'). map_spmf fst (exec_gpv O1 (MR1 n' k rf sl vd bs \<A>c \<A>1 st ct) (ij t')))
          else return_spmf False)" for r t
  proof -
    obtain ctx m0 m1 st where r: "r = (ctx, m0, m1, st)" by (cases r) auto
    show ?thesis unfolding r
      by (simp add: mstp_tuple exec_gpv_bind bind_spmf_assoc split_def tail mfin_None)
  qed
  have "MGg O0 O1 ij sl vd n (bs(k := b)) A0 \<A>c \<A>1 t0
      = bind_spmf (exec_gpv O0 (MR0 k sl vd bs A0 \<A>c) t0)
          (\<lambda>(r, t). bind_spmf (exec_gpv O0 (mstp sl vd b r (maft n' sl vd bs \<A>c k)) t) (mfin O1 ij \<A>1))"
    unfolding MGg_def P by (simp add: exec_gpv_bind bind_spmf_assoc split_def)
  then show ?thesis unfolding SGg_def n'_def[symmetric] by (simp add: step split_def)
qed

subsection \<open>Losslessness and query counts of the adversaries of the hybrid\<close>

lemma mstp_lossless:
  assumes "\<And>b ctx m0 m1. lossless_gpv \<I>_full (sl b ctx m0 m1)" "\<And>st ct. lossless_gpv \<I>_full (k st ct)"
  shows "lossless_gpv \<I>_full (mstp sl vd b r k)"
  by (auto simp add: mstp_def assms split: prod.split)

lemma maft_lossless:
  assumes s: "\<And>b ctx m0 m1. lossless_gpv \<I>_full (sl b ctx m0 m1)" and c: "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
  shows "lossless_gpv \<I>_full (maft n sl vd bs \<A>c i st ct)"
proof (induction n arbitrary: i st ct)
  case 0
  show ?case by simp
next
  case (Suc n)
  have "lossless_gpv \<I>_full (mstp sl vd (bs (Suc i)) r (maft n sl vd bs \<A>c (Suc i)))" for r
    by (rule mstp_lossless) (rule s, rule Suc.IH)
  then show ?case by (simp add: c)
qed

lemma madv_lossless:
  assumes s: "\<And>b ctx m0 m1. lossless_gpv \<I>_full (sl b ctx m0 m1)" and c: "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
  shows "lossless_gpv \<I>_full (madv m sl vd bs \<A>c i r)"
proof (induction m arbitrary: i r)
  case 0
  show ?case by simp
next
  case (Suc m)
  then show ?case by (auto simp add: s c split: prod.split)
qed

lemma MR0_lossless:
  assumes "lossless_gpv \<I>_full A0" "\<And>b ctx m0 m1. lossless_gpv \<I>_full (sl b ctx m0 m1)"
    and "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
  shows "lossless_gpv \<I>_full (MR0 k sl vd bs A0 \<A>c)"
proof -
  have m: "lossless_gpv \<I>_full (madv k sl vd bs \<A>c 0 r)" for r
    by (rule madv_lossless) (rule assms)+
  show ?thesis unfolding MR0_def by (simp add: assms(1) m)
qed

lemma MR1_lossless:
  assumes "\<And>b ctx m0 m1. lossless_gpv \<I>_full (sl b ctx m0 m1)" "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
    and "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
  shows "lossless_gpv \<I>_full (MR1 m k rf sl vd bs \<A>c \<A>1 st ct)"
proof -
  have m: "lossless_gpv \<I>_full (flt rf (maft m sl vd bs \<A>c k st ct))"
    by (rule flt_lossless, rule maft_lossless) (rule assms)+
  show ?thesis unfolding MR1_def using m
    by (auto simp add: assms(3) split: option.split prod.split)
qed

lemma mstp_bound:
  assumes s: "\<And>b ctx m0 m1. interaction_bounded_by' c (sl b ctx m0 m1) qs"
    and k: "\<And>st ct. interaction_bounded_by' c (k st ct) q"
  shows "interaction_bounded_by' c (mstp sl vd b r k) (qs + q)"
proof -
  obtain ctx m0 m1 st where r: "r = (ctx, m0, m1, st)" by (cases r) auto
  have "interaction_bounded_by' c (bind_gpv (sl b ctx m0 m1) (k st)) (qs + q)"
    by (rule ibb'_bind) (rule s, rule k)
  then show ?thesis unfolding r by (simp add: mstp_tuple)
qed

lemma maft_bound:
  assumes s: "\<And>b ctx m0 m1. interaction_bounded_by' c (sl b ctx m0 m1) qs"
    and a: "\<And>st ct. interaction_bounded_by' c (\<A>c st ct) qc"
  shows "interaction_bounded_by' c (maft n sl vd bs \<A>c i st ct) (n * (qc + qs))"
proof (induction n arbitrary: i st ct)
  case 0
  show ?case by simp
next
  case (Suc n)
  have m: "interaction_bounded_by' c (mstp sl vd (bs (Suc i)) r (maft n sl vd bs \<A>c (Suc i))) (qs + n * (qc + qs))" for r
    by (rule mstp_bound) (rule s, rule Suc.IH)
  have X: "interaction_bounded_by' c (bind_gpv (\<A>c st ct) (\<lambda>r. mstp sl vd (bs (Suc i)) r (maft n sl vd bs \<A>c (Suc i))))
      (qc + (qs + n * (qc + qs)))"
    by (rule ibb'_bind) (rule a, rule m)
  have e: "Suc n * (qc + qs) = qc + (qs + n * (qc + qs))" by (simp add: algebra_simps)
  show ?case unfolding maft.simps e by (rule X)
qed

lemma madv_bound:
  assumes s: "\<And>b ctx m0 m1. interaction_bounded_by' c (sl b ctx m0 m1) qs"
    and a: "\<And>st ct. interaction_bounded_by' c (\<A>c st ct) qc"
  shows "interaction_bounded_by' c (madv m sl vd bs \<A>c i r) (m * (qs + qc))"
proof (induction m arbitrary: i r)
  case 0
  show ?case by simp
next
  case (Suc m)
  obtain ctx m0 m1 st where r: "r = (ctx, m0, m1, st)" by (cases r) auto
  have 1: "interaction_bounded_by' c (bind_gpv (\<A>c st ct) (madv m sl vd bs \<A>c (Suc i))) (qc + m * (qs + qc))" for ct
    by (rule ibb'_bind) (rule a, rule Suc.IH)
  have 2: "interaction_bounded_by' c (bind_gpv (sl (bs i) ctx m0 m1) (\<lambda>ct. bind_gpv (\<A>c st ct) (madv m sl vd bs \<A>c (Suc i))))
      (qs + (qc + m * (qs + qc)))"
    by (rule ibb'_bind) (rule s, rule 1)
  have e: "Suc m * (qs + qc) = qs + (qc + m * (qs + qc))" by (simp add: algebra_simps)
  show ?case unfolding r madv_tuple e using 2 by simp
qed

lemma MR0_bound:
  assumes "interaction_bounded_by' c A0 q0" "\<And>b ctx m0 m1. interaction_bounded_by' c (sl b ctx m0 m1) qs"
    and "\<And>st ct. interaction_bounded_by' c (\<A>c st ct) qc"
  shows "interaction_bounded_by' c (MR0 k sl vd bs A0 \<A>c) (q0 + k * (qs + qc))"
  unfolding MR0_def by (rule ibb'_bind) (rule assms(1), rule madv_bound, rule assms(2), rule assms(3))

lemma MR1_bound:
  assumes s: "\<And>b ctx m0 m1. interaction_bounded_by' c (sl b ctx m0 m1) qs"
    and a: "\<And>st ct. interaction_bounded_by' c (\<A>c st ct) qc"
    and f: "\<And>st ct. interaction_bounded_by' c (\<A>1 st ct) q1"
  shows "interaction_bounded_by' c (MR1 m k rf sl vd bs \<A>c \<A>1 st ct) (m * (qc + qs) + q1)"
proof -
  have x: "interaction_bounded_by' c (case x of None \<Rightarrow> Done False | Some (st', ct') \<Rightarrow> \<A>1 st' ct') q1" for x
    by (simp add: f split: option.split prod.split)
  show ?thesis unfolding MR1_def
    by (rule ibb'_bind) (rule flt_bound, rule maft_bound, rule s, rule a, rule x)
qed

text \<open>The same for the forms in which the adversaries appear below: stage 0 passes the keys on
  in its state, stage 1 reads them from the state.\<close>

lemma MR0g_lossless:
  assumes "lossless_gpv \<I>_full A0" "\<And>b ctx m0 m1. lossless_gpv \<I>_full (sl b ctx m0 m1)"
    and "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
  shows "lossless_gpv \<I>_full (map_gpv (\<lambda>(ctx, m0, m1, st). (ctx, m0, m1, g st)) id (MR0 k sl vd bs A0 \<A>c))"
  using MR0_lossless[OF assms] by simp

lemma MR0g_bound:
  assumes "interaction_bounded_by' c A0 q0" "\<And>b ctx m0 m1. interaction_bounded_by' c (sl b ctx m0 m1) qs"
    and "\<And>st ct. interaction_bounded_by' c (\<A>c st ct) qc"
  shows "interaction_bounded_by' c (map_gpv (\<lambda>(ctx, m0, m1, st). (ctx, m0, m1, g st)) id (MR0 k sl vd bs A0 \<A>c))
     (q0 + k * (qs + qc))"
  by (rule interaction_bounded_by_map_gpv_id, rule MR0_bound) (rule assms)+

lemma MR1g_lossless:
  assumes "\<And>Pk b ctx m0 m1. lossless_gpv \<I>_full (sl Pk b ctx m0 m1)" "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
    and "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
  shows "lossless_gpv \<I>_full ((\<lambda>(Pk, st) ct. MR1 m k rf (sl Pk) vd bs \<A>c \<A>1 st ct) st' ct)"
proof -
  obtain Pk st where s: "st' = (Pk, st)" by (cases st')
  show ?thesis unfolding s prod.case by (rule MR1_lossless) (rule assms)+
qed

lemma MR1g_bound:
  assumes "\<And>Pk b ctx m0 m1. interaction_bounded_by' c (sl Pk b ctx m0 m1) qs"
    and "\<And>st ct. interaction_bounded_by' c (\<A>c st ct) qc" "\<And>st ct. interaction_bounded_by' c (\<A>1 st ct) q1"
  shows "interaction_bounded_by' c ((\<lambda>(Pk, st) ct. MR1 m k rf (sl Pk) vd bs \<A>c \<A>1 st ct) st' ct) (m * (qc + qs) + q1)"
proof -
  obtain Pk st where s: "st' = (Pk, st)" by (cases st')
  show ?thesis unfolding s prod.case by (rule MR1_bound) (rule assms)+
qed

section \<open>The oracles with the challenge's points in the tables\<close>

definition unP where "unP r = (case r of RPad y \<Rightarrow> y | _ \<Rightarrow> undefined)"
definition unD where "unD r = (case r of RDer y \<Rightarrow> y | _ \<Rightarrow> undefined)"

lemma unP_RPad [simp]: "unP (RPad y) = y" by (simp add: unP_def)
lemma unD_RDer [simp]: "unD (RDer y) = y" by (simp add: unD_def)

text \<open>The pad queries of a sender: one per listed leaf, at (encapsulated key, digest, leaf).\<close>

primrec apadq where
  "apadq h en [] = Done (\<lambda>_. undefined)"
| "apadq h en (l # xs) = Pause (QPad (snd (en l)) h l) (\<lambda>r. bind_gpv (apadq h en xs) (\<lambda>g. Done (g(l := unP r))))"

text \<open>What those queries return from a table \<open>tp\<close> and fresh values \<open>prs\<close>, and the table after
  them.\<close>

definition psel where
  "psel h en tp xs prs = (\<lambda>l. if l \<in> set xs then tsel tp (snd (en l), h, l) (prs l) else undefined)"

definition pupd where
  "pupd h en tp xs prs = (\<lambda>x. case x of (k, d, l) \<Rightarrow>
     if l \<in> set xs \<and> d = h \<and> k = snd (en l) then Some (tsel tp (k, d, l) (prs l)) else tp x)"

lemma psel_Nil: "psel h en tp [] prs = (\<lambda>_. undefined)"
  by (simp add: psel_def)

lemma pupd_Nil: "pupd h en tp [] prs = tp"
  by (auto simp add: pupd_def fun_eq_iff)

lemma psel_Cons_some:
  assumes "tp (snd (en x), h, x) = Some v"
  shows "psel h en tp (x # xs) (prs(x := y)) = (psel h en tp xs prs)(x := v)"
  using assms by (auto simp add: psel_def tsel_def fun_eq_iff)

lemma pupd_Cons_some:
  assumes "tp (snd (en x), h, x) = Some v"
  shows "pupd h en tp (x # xs) (prs(x := y)) = pupd h en tp xs prs"
  using assms by (auto simp add: pupd_def tsel_def fun_eq_iff)

lemma psel_Cons_none:
  assumes "tp (snd (en x), h, x) = None"
  shows "psel h en tp (x # xs) (prs(x := y)) = (psel h en (tp((snd (en x), h, x) \<mapsto> y)) xs prs)(x := y)"
  using assms by (auto simp add: psel_def tsel_def fun_eq_iff)

lemma pupd_Cons_none:
  assumes "tp (snd (en x), h, x) = None"
  shows "pupd h en tp (x # xs) (prs(x := y)) = pupd h en (tp((snd (en x), h, x) \<mapsto> y)) xs prs"
  using assms by (auto simp add: pupd_def tsel_def fun_eq_iff)

lemma apadq_lossless: "lossless_gpv \<I>_full (apadq h en xs)"
  by (induction xs) simp_all

lemma apadq_pad: "interaction_bounded_by' is_pad (apadq h en xs) (length xs)"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons l xs)
  show ?case unfolding apadq.simps length_Cons
    by (rule ibb'_Pause_cons, simp, rule ibb'_bind0, rule Cons.IH, simp)
qed

lemma apadq_der: "interaction_bounded_by' is_der (apadq h en xs) 0"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons l xs)
  show ?case unfolding apadq.simps
    by (rule ibb'_Pause_skip, simp, rule ibb'_bind0, rule Cons.IH, simp)
qed

context secrecy_adaptive
begin

text \<open>
  The plain oracle: two lazily sampled tables and the opened set. An opening query is refused
  if the atoms it covers would make the opened set satisfy the formula, and answered
  otherwise. There are no challenge parameters and no logs.
\<close>

definition aporc where
  "aporc sd = (\<lambda>(ptab, dtab, S) q. case q of
     QPad k d l \<Rightarrow> map_spmf (\<lambda>(y, t). (RPad y, (t, dtab, S))) (rop ptab (k, d, l))
   | QDer K' d \<Rightarrow> map_spmf (\<lambda>(y, t). (RDer y, (ptab, t, S))) (ro dtab (K', d))
   | QOpen q' \<Rightarrow> if \<not> sat (S \<union> cov q') formula
       then return_spmf (ROpen (Some (sd q')), (ptab, dtab, S \<union> cov q'))
       else return_spmf (ROpen None, (ptab, dtab, S)))"

lemma lossless_aporc: "lossless_spmf (aporc sd s q)"
  by (cases s; cases q) (auto simp add: aporc_def lossless_rop lossless_ro split_def)

lemma orc0_QPad: "orc0 sd (tp, dt) (QPad k d l) = map_spmf (\<lambda>(y, t). (RPad y, (t, dt))) (rop tp (k, d, l))"
  by (simp add: orc0_def)

lemma orc0_QDer: "orc0 sd (tp, dt) (QDer K d) = map_spmf (\<lambda>(y, t). (RDer y, (tp, t))) (ro dt (K, d))"
  by (simp add: orc0_def)

text \<open>The opening queries that only the oracle after the last challenge answers.\<close>

definition orf where
  "orf q = (case q of QOpen q' \<Rightarrow> if cov q' \<subseteq> opened then None else Some (ROpen None) | _ \<Rightarrow> None)"

abbreviation aij where "aij \<equiv> (\<lambda>t. (fst t, snd t, opened))"

lemma forc_aporc:
  "forc orf (aporc sd) (fst t, snd t, opened) q = map_spmf (\<lambda>(r, t'). (r, (fst t', snd t', opened))) (orc0 sd t q)"
  by (cases t; cases q)
     (auto simp add: forc_def orf_def aporc_def orc0_def spmf.map_comp o_def split_def Un_absorb2 unauthorized)

lemma flt_aporc:
  "exec_gpv (aporc sd) (bind_gpv (flt orf M) f) (fst t, snd t, opened)
   = bind_spmf (exec_gpv (orc0 sd) M t) (\<lambda>(x, t'). exec_gpv (aporc sd) (f x) (fst t', snd t', opened))"
proof -
  have "exec_gpv (forc orf (aporc sd)) M (fst t, snd t, opened)
      = map_spmf (\<lambda>(r, t'). (r, (fst t', snd t', opened))) (exec_gpv (orc0 sd) M t)"
    by (rule exec_gpv_proj[where f="\<lambda>t. (fst t, snd t, opened)"]) (rule forc_aporc)
  then show ?thesis by (simp add: exec_gpv_bind exec_flt bind_map_spmf o_def split_def)
qed

subsection \<open>Sealing through the oracles\<close>

text \<open>The ciphertext from the message key, the derived tuple and the pads.\<close>

definition actK where
  "actK b P ctx m0 m1 K \<rho> pr = act b (snd (snd \<rho>)) (header (formula, P) ctx)
     (awr (aenc (fst (snd \<rho>)) P) (\<lambda>l. FS.dist formula K (fst \<rho>) l + pr l)) m0 m1"

text \<open>Sealing as a program: draw the message key, ask the derivation oracle at (key, digest),
  encapsulate with the coins of the answer, ask the pad oracle at each leaf's point, mask.\<close>

definition asealg where
  "asealg b P ctx m0 m1 = bind_gpv (lift_spmf (spmf_of_set UNIV)) (\<lambda>K.
     Pause (QDer K (digest (header (formula, P) ctx))) (\<lambda>r.
       bind_gpv (apadq (digest (header (formula, P) ctx)) (aenc (fst (snd (unD r))) P) ls) (\<lambda>pr.
         Done (actK b P ctx m0 m1 K (unD r) pr))))"

lemma asealg_lossless: "lossless_gpv \<I>_full (asealg b P ctx m0 m1)"
  by (simp add: asealg_def apadq_lossless)

lemma asealg_der: "interaction_bounded_by' is_der (asealg b P ctx m0 m1) (Suc 0)"
  unfolding asealg_def
  by (rule ibb'_lift_bind, rule ibb'_Pause_cons, simp, rule ibb'_bind0, rule apadq_der, simp)

lemma asealg_pad: "interaction_bounded_by' is_pad (asealg b P ctx m0 m1) (length ls)"
  unfolding asealg_def
  by (rule ibb'_lift_bind, rule ibb'_Pause_skip, simp, rule ibb'_bind0, rule apadq_pad, simp)

text \<open>The pad queries against the lazily sampled table: fresh values where the table has no
  entry.\<close>

lemma apadq_exec:
  "exec_gpv (orc0 sd) (bind_gpv (apadq h en xs) g) (tp, dt)
   = bind_spmf (sampf (\<lambda>_. spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)) xs) (\<lambda>prs.
       exec_gpv (orc0 sd) (g (psel h en tp xs prs)) (pupd h en tp xs prs, dt))"
proof (induction xs arbitrary: g tp)
  case Nil
  show ?case by (simp add: psel_Nil pupd_Nil)
next
  case (Cons x xs)
  let ?p = "(snd (en x), h, x)"
  let ?U = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  have L: "exec_gpv (orc0 sd) (bind_gpv (apadq h en (x # xs)) g) (tp, dt)
      = bind_spmf (rop tp ?p) (\<lambda>(y, tp1). bind_spmf (sampf (\<lambda>_. ?U) xs) (\<lambda>prs.
          exec_gpv (orc0 sd) (g ((psel h en tp1 xs prs)(x := y))) (pupd h en tp1 xs prs, dt)))"
    by (simp add: orc0_QPad bind_map_spmf o_def split_def bind_gpv_assoc Cons.IH)
  show ?case
  proof (cases "tp ?p")
    case (Some v)
    have "exec_gpv (orc0 sd) (bind_gpv (apadq h en (x # xs)) g) (tp, dt)
        = bind_spmf (sampf (\<lambda>_. ?U) xs) (\<lambda>prs.
            exec_gpv (orc0 sd) (g ((psel h en tp xs prs)(x := v))) (pupd h en tp xs prs, dt))"
      unfolding L by (simp add: rop_def Some)
    also have "\<dots> = bind_spmf (sampf (\<lambda>_. ?U) (x # xs)) (\<lambda>prs.
            exec_gpv (orc0 sd) (g (psel h en tp (x # xs) prs)) (pupd h en tp (x # xs) prs, dt))"
      by (simp add: psel_Cons_some[where tp=tp and en=en and h=h and x=x, OF Some] pupd_Cons_some[where tp=tp and en=en and h=h and x=x, OF Some] bind_spmf_const lossless_weight_spmfD)
    finally show ?thesis .
  next
    case None
    have "exec_gpv (orc0 sd) (bind_gpv (apadq h en (x # xs)) g) (tp, dt)
        = bind_spmf ?U (\<lambda>y. bind_spmf (sampf (\<lambda>_. ?U) xs) (\<lambda>prs.
            exec_gpv (orc0 sd) (g ((psel h en (tp(?p \<mapsto> y)) xs prs)(x := y))) (pupd h en (tp(?p \<mapsto> y)) xs prs, dt)))"
      unfolding L by (simp add: rop_def None bind_map_spmf o_def)
    also have "\<dots> = bind_spmf (sampf (\<lambda>_. ?U) (x # xs)) (\<lambda>prs.
            exec_gpv (orc0 sd) (g (psel h en tp (x # xs) prs)) (pupd h en tp (x # xs) prs, dt))"
      by (simp add: psel_Cons_none[where tp=tp and en=en and h=h and x=x, OF None] pupd_Cons_none[where tp=tp and en=en and h=h and x=x, OF None])
    finally show ?thesis .
  qed
qed

lemma asealg_exec:
  "exec_gpv (orc0 sd) (asealg b P ctx m0 m1) (tp, dt)
   = bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (ro dt (K, digest (header (formula, P) ctx))) (\<lambda>(\<rho>, dt').
       bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>prs.
         return_spmf (actK b P ctx m0 m1 K \<rho> (psel (digest (header (formula, P) ctx)) (aenc (fst (snd \<rho>)) P) tp ls prs),
           (pupd (digest (header (formula, P) ctx)) (aenc (fst (snd \<rho>)) P) tp ls prs, dt')))))"
  by (simp add: asealg_def exec_gpv_bind_lift_spmf orc0_QDer bind_map_spmf o_def split_def apadq_exec)

subsection \<open>The oracle after the challenge is the plain oracle\<close>

text \<open>The pad table with the challenge's points written in, and the state of the plain oracle
  that corresponds to a state of \<open>orc Real\<close>: the tables with the challenge's points, the
  opened set, no logs.\<close>

definition ovr where
  "ovr h kk pr tp = (\<lambda>x. case x of (k, d, l) \<Rightarrow>
     if l \<in> set ls \<and> d = h \<and> kk l = Some k then Some (pr l) else tp x)"

definition ppj where
  "ppj h kk pr K \<rho> = (\<lambda>(tp, dt, S, fl, nm). (ovr h kk pr tp, dt((K, h) \<mapsto> \<rho>), S))"

lemma orc_aporc:
  "aporc sd (ppj h kk pr K \<rho> s) q
   = map_spmf (\<lambda>(r, s'). (r, ppj h kk pr K \<rho> s')) (orc Real (sd, h, kk, pr, K, \<rho>) s q)"
proof -
  obtain tp dt S fl nm where s: "s = (tp, dt, S, fl, nm)" by (cases s) auto
  show ?thesis
  proof (cases q)
    case (QPad k d l)
    show ?thesis
    proof (cases "d = h \<and> l \<in> set ls \<and> kk l = Some k")
      case True
      then have dh: "d = h" and ll: "l \<in> set ls" and kl: "kk l = Some k" by simp_all
      show ?thesis unfolding s QPad dh
        by (simp add: aporc_def orc_def ppj_def Let_def rop_def ovr_def ll kl)
    next
      case False
      then have c: "(d = h \<and> l \<in> set ls \<and> kk l = Some k) = False" by simp
      from False have o: "ovr h kk pr tp (k, d, l) = tp (k, d, l)"
        and u: "\<And>y. ovr h kk pr (tp((k, d, l) \<mapsto> y)) = (ovr h kk pr tp)((k, d, l) \<mapsto> y)"
        by (auto simp add: ovr_def fun_eq_iff)
      show ?thesis
      proof (cases "tp (k, d, l)")
        case None
        then show ?thesis unfolding s QPad
          by (simp add: aporc_def orc_def ppj_def Let_def rop_def o u c spmf.map_comp o_def split_def)
      next
        case (Some v)
        then show ?thesis unfolding s QPad
          by (simp add: aporc_def orc_def ppj_def Let_def rop_def o u c spmf.map_comp o_def split_def)
      qed
    qed
  next
    case (QDer K' d)
    show ?thesis
    proof (cases "K' = K \<and> d = h")
      case True
      then have e: "K' = K" "d = h" by simp_all
      show ?thesis unfolding s QDer e by (simp add: aporc_def orc_def ppj_def ro_def)
    next
      case False
      then have c: "(K' = K \<and> d = h) = False" by simp
      from False have t: "\<And>y. (dt((K', d) \<mapsto> y))((K, h) \<mapsto> \<rho>) = (dt((K, h) \<mapsto> \<rho>))((K', d) \<mapsto> y)"
        by (auto simp add: fun_eq_iff)
      show ?thesis
      proof (cases "dt (K', d)")
        case None
        then show ?thesis unfolding s QDer
          by (simp add: aporc_def orc_def ppj_def ro_def c t spmf.map_comp o_def split_def)
      next
        case (Some v)
        then show ?thesis unfolding s QDer
          by (simp add: aporc_def orc_def ppj_def ro_def c t spmf.map_comp o_def split_def)
      qed
    qed
  next
    case (QOpen q')
    show ?thesis unfolding s QOpen by (auto simp add: aporc_def orc_def ppj_def)
  qed
qed

lemma ro_sel:
  "ro dt x = bind_spmf rho_gen (\<lambda>\<rho>s. return_spmf (tsel dt x \<rho>s, dt(x \<mapsto> tsel dt x \<rho>s)))"
proof (cases "dt x")
  case None
  then show ?thesis by (simp add: ro_def tsel_def map_spmf_conv_bind_spmf)
next
  case (Some v)
  then have "dt(x \<mapsto> v) = dt" by (auto simp add: fun_eq_iff)
  then show ?thesis using Some
    by (simp add: ro_def tsel_def bind_spmf_const lossless_rho_gen lossless_weight_spmfD)
qed

lemma ovr_pfix:
  "ovr h (\<lambda>l. Some (snd (en l))) (pfix Real h (\<lambda>l. Some (snd (en l))) tp prs) tp = pupd h en tp ls prs"
  by (auto simp add: ovr_def pupd_def pfix_def fun_eq_iff)

lemma awr_pfix:
  "awr en (\<lambda>l. sh l + pfix Real h (\<lambda>l. Some (snd (en l))) tp prs l) = awr en (\<lambda>l. sh l + psel h en tp ls prs l)"
  by (rule awr_cong) (simp add: pfix_def psel_def)

text \<open>
  The challenge of the game, in the order message key, coefficients, coins, body key, fresh
  pads, with any continuation \<open>\<Phi>\<close> of the ciphertext and the plain oracle's state: it is the
  sealing program run against the oracles of stage 0.
\<close>

lemma chal_plain:
  "bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
     bind_spmf bk_gen (\<lambda>bk. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>prs.
       (let h = digest (header (formula, P) ctx); \<rho> = tsel dt (K, h) (cf, cn, bk);
            en = aenc (fst (snd \<rho>)) P; kk = (\<lambda>l. Some (snd (en l))); pr = pfix Real h kk tp prs
        in \<Phi> (act b (snd (snd \<rho>)) (header (formula, P) ctx) (awr en (\<lambda>l. FS.dist formula K (fst \<rho>) l + pr l)) m0 m1)
             (ovr h kk pr tp, dt((K, h) \<mapsto> \<rho>), opened)))))))
   = bind_spmf (exec_gpv (orc0 sd) (asealg b P ctx m0 m1) (tp, dt)) (\<lambda>(ct, t'). \<Phi> ct (fst t', snd t', opened))"
  by (simp add: asealg_exec ro_sel rho_gen_def Let_def split_def bind_spmf_assoc actK_def ovr_pfix awr_pfix)

lemma arunE_fst:
  assumes v: "valid_msgs m0 m1"
  shows "map_spmf fst (arunE Real b \<A>1 bk cn P (\<lambda>cn. aenc cn P) sd ctx m0 m1 st (tp, dt) K cf prs)
       = (let h = digest (header (formula, P) ctx); \<rho> = tsel dt (K, h) (cf, cn, bk);
              en = aenc (fst (snd \<rho>)) P; kk = (\<lambda>l. Some (snd (en l))); pr = pfix Real h kk tp prs
          in map_spmf fst (exec_gpv (aporc sd)
               (\<A>1 st (act b (snd (snd \<rho>)) (header (formula, P) ctx) (awr en (\<lambda>l. FS.dist formula K (fst \<rho>) l + pr l)) m0 m1))
               (ovr h kk pr tp, dt((K, h) \<mapsto> \<rho>), opened)))"
proof -
  have e: "map_spmf fst (exec_gpv (orc Real (sd, h, kk, pr, K, \<rho>)) A s)
      = map_spmf fst (exec_gpv (aporc sd) A (ppj h kk pr K \<rho> s))" for h kk pr K \<rho> A s
  proof -
    have "exec_gpv (aporc sd) A (ppj h kk pr K \<rho> s)
        = map_spmf (\<lambda>(r, s'). (r, ppj h kk pr K \<rho> s')) (exec_gpv (orc Real (sd, h, kk, pr, K, \<rho>)) A s)"
      by (rule exec_gpv_proj[where f="ppj h kk pr K \<rho>"]) (rule orc_aporc)
    then show ?thesis by (simp add: spmf.map_comp o_def split_def)
  qed
  show ?thesis using v
    by (simp add: arunE_def arunC_def rsel_def Let_def spmf.map_comp o_def split_def e ast0_def ppj_def)
qed

text \<open>Sealing with the keys \<open>Pk\<close>: the context names the rogue keys.\<close>

definition asl where "asl Pk = (\<lambda>b ctx. asealg b (ek Pk ctx) ctx)"

lemma asl_lossless: "lossless_gpv \<I>_full (asl Pk b ctx m0 m1)"
  unfolding asl_def by (rule asealg_lossless)

lemma asl_der: "interaction_bounded_by' is_der (asl Pk b ctx m0 m1) (Suc 0)"
  unfolding asl_def by (rule asealg_der)

lemma asl_pad: "interaction_bounded_by' is_pad (asl Pk b ctx m0 m1) (length ls)"
  unfolding asl_def by (rule asealg_pad)

text \<open>The single-challenge game from stage 0 on, for given keys, leak and opening answers, is
  the game \<open>SGg\<close> over the oracle of stage 0 and the plain oracle, on the event that the guess
  is True (an invalid pair ends the first without a result and the second with False).\<close>

lemma abody_plain:
  "spmf (bind_spmf bk_gen (\<lambda>bk. bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
      map_spmf fst (abody Real b \<A>0 \<A>1 bk cn Pk (\<lambda>P cn. aenc cn P) lk sd)))) True
   = spmf (SGg (orc0 sd) (aporc sd) aij (asl Pk) valid_msgs b (\<A>0 Pk lk) \<A>1 (Map.empty, Map.empty)) True"
proof -
  let ?U = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  let ?C = "sampf (\<lambda>_. coin_gen) ls"
  let ?S0 = "exec_gpv (orc0 sd) (\<A>0 Pk lk) (Map.empty, Map.empty)"
  define Y where "Y bk cn z K cf = bind_spmf (sampf (\<lambda>_. ?U) ls) (\<lambda>prs. map_spmf fst
      (arunE Real b \<A>1 bk cn (ek Pk (fst (fst z))) (\<lambda>cn. aenc cn (ek Pk (fst (fst z)))) sd (fst (fst z)) (fst (snd (fst z)))
         (fst (snd (snd (fst z)))) (snd (snd (snd (fst z)))) (snd z) K cf prs))" for bk cn z K cf
  have E: "bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. map_spmf fst (abody Real b \<A>0 \<A>1 bk cn Pk (\<lambda>P cn. aenc cn P) lk sd)))
      = bind_spmf ?S0 (\<lambda>z. bind_spmf ?U (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf ?C (\<lambda>cn. bind_spmf bk_gen (\<lambda>bk. Y bk cn z K cf)))))"
  proof -
    have "bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. map_spmf fst (abody Real b \<A>0 \<A>1 bk cn Pk (\<lambda>P cn. aenc cn P) lk sd)))
        = bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. bind_spmf ?S0 (\<lambda>z. bind_spmf ?U (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. Y bk cn z K cf)))))"
      by (simp add: abody_def Y_def map_bind_spmf o_def split_def)
    also have "\<dots> = bind_spmf ?S0 (\<lambda>z. bind_spmf ?U (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf ?C (\<lambda>cn. bind_spmf bk_gen (\<lambda>bk. Y bk cn z K cf)))))"
      by (rule bind_sink3)
    finally show ?thesis .
  qed
  have Z: "spmf (bind_spmf ?U (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf ?C (\<lambda>cn. bind_spmf bk_gen (\<lambda>bk. Y bk cn z K cf))))) True
      = spmf ((\<lambda>(r, t). case r of (ctx, m0, m1, st) \<Rightarrow> if valid_msgs m0 m1
           then bind_spmf (exec_gpv (orc0 sd) (asl Pk b ctx m0 m1) t)
             (\<lambda>(ct, t'). map_spmf fst (exec_gpv (aporc sd) (\<A>1 st ct) (fst t', snd t', opened)))
           else return_spmf False) z) True" for z
  proof -
    obtain ctx m0 m1 st tp dt where z: "z = ((ctx, m0, m1, st), (tp, dt))" by (cases z) auto
    show ?thesis
    proof (cases "valid_msgs m0 m1")
      case True
      have "bind_spmf ?U (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf ?C (\<lambda>cn. bind_spmf bk_gen (\<lambda>bk. Y bk cn z K cf))))
          = bind_spmf (exec_gpv (orc0 sd) (asealg b (ek Pk ctx) ctx m0 m1) (tp, dt))
              (\<lambda>(ct, t'). map_spmf fst (exec_gpv (aporc sd) (\<A>1 st ct) (fst t', snd t', opened)))"
        unfolding Y_def z fst_conv snd_conv arunE_fst[OF True]
        by (rule chal_plain[where \<Phi>="\<lambda>ct s. map_spmf fst (exec_gpv (aporc sd) (\<A>1 st ct) s)"])
      then show ?thesis using True by (simp add: z asl_def)
    next
      case False
      then show ?thesis by (simp add: Y_def z arunE_def)
    qed
  qed
  show ?thesis unfolding E SGg_def by (rule spmf_bind_cong_T) (rule Z)
qed

lemma agame_plain:
  "spmf (map_spmf fst (agame Real b \<A>0 \<A>1)) True
   = spmf (bind_spmf kst_gen (\<lambda>k. SGg (orc0 (rvf k)) (aporc (rvf k)) aij (asl (pkf (sdf k))) valid_msgs b
       (\<A>0 (pkf (sdf k)) (lkf k)) \<A>1 (Map.empty, Map.empty))) True"
proof -
  have X: "map_spmf fst (agame Real b \<A>0 \<A>1)
      = bind_spmf kst_gen (\<lambda>k. bind_spmf bk_gen (\<lambda>bk. bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
          map_spmf fst (abody Real b \<A>0 \<A>1 bk cn (pkf (sdf k)) (\<lambda>P cn. aenc cn P) (lkf k) (rvf k)))))"
    unfolding agame_def map_bind_spmf o_def by (rule bind_rot3)
  show ?thesis unfolding X by (rule spmf_bind_cong_T) (rule abody_plain)
qed

section \<open>The game with several challenges\<close>

text \<open>
  \<open>mgame n bs\<close>: the key state; stage 0 with the keys and the initial leak, then n + 1
  challenges, challenge i sealed to the left message if \<open>bs i\<close>, with \<open>\<A>c\<close> between them, all
  against the lazily sampled pad and derivation oracles and the opening oracle that answers
  inside the initially opened set (\<open>orc0\<close>); then \<open>\<A>1\<close> with the last ciphertext against the
  plain oracle, whose opening oracle refuses only what would make the opened set satisfy the
  formula.
\<close>

definition mgame where
  "mgame n bs \<A>0 \<A>c \<A>1 = bind_spmf kst_gen (\<lambda>k.
     MGg (orc0 (rvf k)) (aporc (rvf k)) aij (asl (pkf (sdf k))) valid_msgs n bs
       (\<A>0 (pkf (sdf k)) (lkf k)) \<A>c \<A>1 (Map.empty, Map.empty))"

definition multi_adv where
  "multi_adv n \<A>0 \<A>c \<A>1 = \<bar>spmf (mgame n (\<lambda>_. True) \<A>0 \<A>c \<A>1) True - spmf (mgame n (\<lambda>_. False) \<A>0 \<A>c \<A>1) True\<bar>"

text \<open>The adversary of hybrid step k against the single-challenge game. It keeps the keys in
  its state, to seal the later challenges.\<close>

definition mred0 where
  "mred0 k bs \<A>0 \<A>c Pk lk = map_gpv (\<lambda>(ctx, m0, m1, st). (ctx, m0, m1, (Pk, st))) id
     (MR0 k (asl Pk) valid_msgs bs (\<A>0 Pk lk) \<A>c)"

definition mred1 where
  "mred1 m k bs \<A>c \<A>1 = (\<lambda>(Pk, st) ct. MR1 m k orf (asl Pk) valid_msgs bs \<A>c \<A>1 st ct)"

lemma mgame_hyb:
  assumes kn: "k \<le> n"
  shows "spmf (mgame n (bs(k := b)) \<A>0 \<A>c \<A>1) True
       = spmf (map_spmf fst (agame Real b (mred0 k bs \<A>0 \<A>c) (mred1 (n - k) k bs \<A>c \<A>1))) True"
proof -
  have H: "MGg (orc0 sd) (aporc sd) aij (asl Pk) valid_msgs n (bs(k := b)) (\<A>0 Pk lk) \<A>c \<A>1 t0
      = SGg (orc0 sd) (aporc sd) aij (asl Pk) valid_msgs b (mred0 k bs \<A>0 \<A>c Pk lk) (mred1 (n - k) k bs \<A>c \<A>1) t0"
    for sd Pk lk t0
  proof -
    have "MGg (orc0 sd) (aporc sd) aij (asl Pk) valid_msgs n (bs(k := b)) (\<A>0 Pk lk) \<A>c \<A>1 t0
        = SGg (orc0 sd) (aporc sd) aij (asl Pk) valid_msgs b (MR0 k (asl Pk) valid_msgs bs (\<A>0 Pk lk) \<A>c)
            (MR1 (n - k) k orf (asl Pk) valid_msgs bs \<A>c \<A>1) t0"
      by (rule mhyb_gen[OF _ kn]) (rule flt_aporc)
    then show ?thesis by (simp add: mred0_def mred1_def SGg_retag)
  qed
  show ?thesis unfolding agame_plain mgame_def by (simp only: H)
qed

lemma mgame_cong:
  assumes "\<And>i. i \<le> n \<Longrightarrow> bs i = bs' i"
  shows "mgame n bs \<A>0 \<A>c \<A>1 = mgame n bs' \<A>0 \<A>c \<A>1"
proof -
  have a: "maft n sl vd bs \<A>c 0 = maft n sl vd bs' \<A>c 0" for sl vd
    by (rule maft_cong) (rule assms, simp)
  have b: "bs 0 = bs' 0" by (rule assms) simp
  show ?thesis by (simp add: mgame_def MGg_def mpre_def a b)
qed

text \<open>The hybrid: n + 1 challenges cost n + 1 single-challenge advantages. In the adversary of
  step k the earlier challenges carry the left message and the later ones the right.\<close>

theorem multi_hybrid:
  "multi_adv n \<A>0 \<A>c \<A>1
   \<le> (\<Sum>k<Suc n. adaptive_adv (mred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))"
proof -
  let ?H = "\<lambda>k. spmf (mgame n (\<lambda>i. i < k) \<A>0 \<A>c \<A>1) True"
  have top: "mgame n (\<lambda>_. True) \<A>0 \<A>c \<A>1 = mgame n (\<lambda>i. i < Suc n) \<A>0 \<A>c \<A>1"
    by (rule mgame_cong) simp
  have bot: "mgame n (\<lambda>_. False) \<A>0 \<A>c \<A>1 = mgame n (\<lambda>i. i < 0) \<A>0 \<A>c \<A>1" by simp
  have stp: "\<bar>?H k - ?H (Suc k)\<bar>
      = adaptive_adv (mred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1)" if "k \<le> n" for k
  proof -
    have u1: "(\<lambda>i. i < k)(k := True) = (\<lambda>i. i < Suc k)" by (auto simp add: fun_eq_iff)
    have u0: "(\<lambda>i. i < k)(k := False) = (\<lambda>i. i < k)" by (auto simp add: fun_eq_iff)
    have s: "?H (Suc k) = spmf (map_spmf fst (agame Real True (mred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))) True"
      using mgame_hyb[OF that, where bs="\<lambda>i. i < k" and b=True] by (simp only: u1)
    have z: "?H k = spmf (map_spmf fst (agame Real False (mred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))) True"
      using mgame_hyb[OF that, where bs="\<lambda>i. i < k" and b=False] by (simp only: u0)
    show ?thesis unfolding s z adaptive_adv_def by (rule abs_minus_commute)
  qed
  have "multi_adv n \<A>0 \<A>c \<A>1 = \<bar>?H (Suc n) - ?H 0\<bar>"
    by (simp only: multi_adv_def top bot)
  also have "\<dots> = \<bar>?H 0 - ?H (Suc n)\<bar>" by (rule abs_minus_commute)
  also have "\<dots> \<le> (\<Sum>k<Suc n. \<bar>?H k - ?H (Suc k)\<bar>)" by (rule telescope_abs)
  also have "\<dots> = (\<Sum>k<Suc n. adaptive_adv (mred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))"
    by (rule sum.cong[OF refl], rule stp) simp
  finally show ?thesis .
qed

text \<open>
  Secrecy against late corruption for n + 1 challenge ciphertexts. The stages after the first
  are lossless. Stage 0 asks at most \<open>qd0\<close> derivation points and \<open>qp0\<close> pad points, each step
  between two challenges \<open>qdc\<close> and \<open>qpc\<close>, the last stage \<open>qd1\<close> and \<open>qp1\<close>. The bound is the
  bound of \<open>adaptive_secrecy\<close> once per challenge, for the adversary of that hybrid step, with
  the query counts of the whole run: the adversary's own queries and, for each of the n
  challenges the adversary of a step seals, one derivation point and one pad point per leaf.
\<close>

theorem multi_secrecy:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes lc: "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_der (\<A>0 P os) qd0"
    and dc: "\<And>st ct. interaction_bounded_by' is_der (\<A>c st ct) qdc"
    and d1: "\<And>st ct. interaction_bounded_by' is_der (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_pad (\<A>0 P os) qp0"
    and pc: "\<And>st ct. interaction_bounded_by' is_pad (\<A>c st ct) qpc"
    and p1: "\<And>st ct. interaction_bounded_by' is_pad (\<A>1 st ct) qp1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "multi_adv n \<A>0 \<A>c \<A>1
     \<le> (\<Sum>k<Suc n.
          (\<Sum>i<length ls. aleafc (qp0 + n * (length ls + qpc) + qp1) \<delta> i
             (mred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))
          + 2 * (real (qd0 + n * Suc qdc + qd1) / real CARD('m \<Rightarrow> 'f))
          + aead_adv (aead_redA1 (mred0 k (\<lambda>i. i < k) \<A>0 \<A>c)) (aead_redA2 (mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1)))"
proof -
  have "multi_adv n \<A>0 \<A>c \<A>1
      \<le> (\<Sum>k<Suc n. adaptive_adv (mred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))"
    by (rule multi_hybrid)
  also have "\<dots> \<le> (\<Sum>k<Suc n.
          (\<Sum>i<length ls. aleafc (qp0 + n * (length ls + qpc) + qp1) \<delta> i
             (mred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))
          + 2 * (real (qd0 + n * Suc qdc + qd1) / real CARD('m \<Rightarrow> 'f))
          + aead_adv (aead_redA1 (mred0 k (\<lambda>i. i < k) \<A>0 \<A>c)) (aead_redA2 (mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1)))"
  proof (rule sum_mono)
    fix k assume "k \<in> {..<Suc n}"
    then have kn: "k \<le> n" by simp
    let ?B0 = "mred0 k (\<lambda>i. i < k) \<A>0 \<A>c" and ?B1 = "mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1"
    have ed: "qd0 + k * (Suc 0 + qdc) + ((n - k) * (qdc + Suc 0) + qd1) = qd0 + n * Suc qdc + qd1"
    proof -
      have a: "k * (Suc 0 + qdc) = k * Suc qdc" "(n - k) * (qdc + Suc 0) = (n - k) * Suc qdc" by simp_all
      have b: "k * Suc qdc + (n - k) * Suc qdc = n * Suc qdc"
        using kn by (simp add: add_mult_distrib[symmetric])
      show ?thesis unfolding a using b by linarith
    qed
    have ep: "qp0 + k * (length ls + qpc) + ((n - k) * (qpc + length ls) + qp1) = qp0 + n * (length ls + qpc) + qp1"
    proof -
      have a: "(n - k) * (qpc + length ls) = (n - k) * (length ls + qpc)" by (simp add: add.commute)
      have b: "k * (length ls + qpc) + (n - k) * (length ls + qpc) = n * (length ls + qpc)"
        using kn by (simp add: add_mult_distrib[symmetric])
      show ?thesis unfolding a using b by linarith
    qed
    have "adaptive_adv ?B0 ?B1
        \<le> (\<Sum>i<length ls. aleafc (qp0 + k * (length ls + qpc) + ((n - k) * (qpc + length ls) + qp1)) \<delta> i ?B0 ?B1)
          + 2 * (real (qd0 + k * (Suc 0 + qdc) + ((n - k) * (qdc + Suc 0) + qd1)) / real CARD('m \<Rightarrow> 'f))
          + aead_adv (aead_redA1 ?B0) (aead_redA2 ?B1)"
    proof (rule adaptive_secrecy)
      show "lossless_gpv \<I>_full (?B1 st ct)" for st ct
        unfolding mred1_def by (rule MR1g_lossless) (rule asl_lossless lc l1)+
      show "interaction_bounded_by' is_der (?B0 P os) (qd0 + k * (Suc 0 + qdc))" for P os
        unfolding mred0_def by (rule MR0g_bound) (rule d0 asl_der dc)+
      show "interaction_bounded_by' is_der (?B1 st ct) ((n - k) * (qdc + Suc 0) + qd1)" for st ct
        unfolding mred1_def by (rule MR1g_bound) (rule asl_der dc d1)+
      show "interaction_bounded_by' is_pad (?B0 P os) (qp0 + k * (length ls + qpc))" for P os
        unfolding mred0_def by (rule MR0g_bound) (rule p0 asl_pad pc)+
      show "interaction_bounded_by' is_pad (?B1 st ct) ((n - k) * (qpc + length ls) + qp1)" for st ct
        unfolding mred1_def by (rule MR1g_bound) (rule asl_pad pc p1)+
      show "spmf kem_key_gen x \<le> \<delta>" for x by (rule \<delta>)
    qed
    then show "adaptive_adv ?B0 ?B1
        \<le> (\<Sum>i<length ls. aleafc (qp0 + n * (length ls + qpc) + qp1) \<delta> i ?B0 ?B1)
          + 2 * (real (qd0 + n * Suc qdc + qd1) / real CARD('m \<Rightarrow> 'f))
          + aead_adv (aead_redA1 ?B0) (aead_redA2 ?B1)"
      unfolding ed ep .
  qed
  finally show ?thesis .
qed

end

section \<open>Independent seeds\<close>

context secrecy_adaptive_ind
begin

text \<open>With one independent seed per atom: the same, without the terms for the punctured
  view.\<close>

theorem multi_secrecy_ind:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes lc: "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_der (\<A>0 P os) qd0"
    and dc: "\<And>st ct. interaction_bounded_by' is_der (\<A>c st ct) qdc"
    and d1: "\<And>st ct. interaction_bounded_by' is_der (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_pad (\<A>0 P os) qp0"
    and pc: "\<And>st ct. interaction_bounded_by' is_pad (\<A>c st ct) qpc"
    and p1: "\<And>st ct. interaction_bounded_by' is_pad (\<A>1 st ct) qp1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "A.multi_adv n \<A>0 \<A>c \<A>1
     \<le> (\<Sum>k<Suc n.
          (\<Sum>i<length ls. ileaf (qp0 + n * (length ls + qpc) + qp1) \<delta> i
             (A.mred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (A.mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))
          + 2 * (real (qd0 + n * Suc qdc + qd1) / real CARD('m \<Rightarrow> 'f))
          + aead_adv (A.aead_redA1 (A.mred0 k (\<lambda>i. i < k) \<A>0 \<A>c)) (A.aead_redA2 (A.mred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1)))"
proof -
  have e: "A.aleafc q \<delta> i B0 B1 = ileaf q \<delta> i B0 B1" if "i < length ls" for q i B0 B1
    using that atoms_cover[of "ls ! i"] by (simp add: A.aleafc_def ileaf_def punc_zero)
  have S: "(\<Sum>i<length ls. ileaf q \<delta> i B0 B1) = (\<Sum>i<length ls. A.aleafc q \<delta> i B0 B1)" for q B0 B1
    by (rule sum.cong[OF refl]) (simp add: e)
  show ?thesis unfolding S
    by (rule A.multi_secrecy) (rule lc l1 d0 dc d1 p0 pc p1 \<delta>)+
qed

end

end
