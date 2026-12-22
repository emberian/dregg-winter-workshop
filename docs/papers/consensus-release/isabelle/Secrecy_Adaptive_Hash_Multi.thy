theory Secrecy_Adaptive_Hash_Multi
  imports Secrecy_Adaptive_Multi Secrecy_Adaptive_Hash_GGM
begin

text \<open>
  Several challenge ciphertexts under late corruption, in the game with the seed hashes
  published and the hash a random oracle (theory \<open>Secrecy_Adaptive_Hash\<close>), and with
  tree-derived seeds (theory \<open>Secrecy_Adaptive_Hash_GGM\<close>).

  The game is the one of theory \<open>Secrecy_Adaptive_Multi\<close> with the hash oracle beside the
  other oracles at every stage: the adversary gets the labelled keys, then n + 1 challenge
  ciphertexts one after another, each for a context (with rogue labelled keys) and two
  messages of its choice, all sealed left or all right. It queries the hash, the pad oracle
  and the derivation oracle throughout. Until the last challenge an opening is answered if it
  covers only atoms opened from the start; after the last challenge the opening oracle refuses
  only what would make the opened set satisfy the formula. An opening is answered as in
  \<open>hgame\<close>: the value and the seed of every atom the query covers.

  \<open>hgame_plain\<close>: the single-challenge game \<open>hgame\<close> is the sealing program run against the
  lazily sampled oracles, as \<open>agame_plain\<close>. \<open>hmgame_hyb\<close>: the hybrid step as an identity of
  games. \<open>multi_hash_secrecy\<close> and \<open>multi_hash_secrecy_ggm\<close>: the sum over the challenges of
  the bounds of \<open>adaptive_hash_secrecy\<close> and \<open>adaptive_hash_secrecy_ggm\<close>.
\<close>

section \<open>A hash function beside an oracle, and programs that do not ask it\<close>

text \<open>The oracle \<open>cal\<close> with a hash function answered beside it; no bookkeeping.\<close>

definition hpl :: "('x \<Rightarrow> 'l) \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> ('r \<times> 's) spmf) \<Rightarrow> 's \<Rightarrow> 'x + 'w \<Rightarrow> (('l + 'r) \<times> 's) spmf" where
  "hpl F cal s q = (case q of Inl x \<Rightarrow> return_spmf (Inl (F x), s)
     | Inr w \<Rightarrow> map_spmf (\<lambda>(r, s'). (Inr r, s')) (cal s w))"

lemma hpl_Inr: "hpl F cal s (Inr w) = map_spmf (\<lambda>(r, s'). (Inr r, s')) (cal s w)"
  by (simp add: hpl_def)

lemma hpl_proj:
  assumes "\<And>s q. O2 (f s) q = map_spmf (\<lambda>(r, s'). (r, f s')) (O1 s q)"
  shows "hpl F O2 (f s) q = map_spmf (\<lambda>(r, s'). (r, f s')) (hpl F O1 s q)"
  by (cases q) (simp_all add: hpl_def assms spmf.map_comp o_def split_def)

lemma por_hpl: "hpl F cal (snd s) q = map_spmf (\<lambda>(r, s'). (r, snd s')) (por (hor F) cal s q)"
  by (cases q) (simp_all add: hpl_def por_def hor_def spmf.map_comp o_def split_def)

text \<open>A program over the right-hand queries, as a program over both kinds.\<close>

definition rcal :: "unit \<Rightarrow> 'w \<Rightarrow> ('r \<times> unit, 'x + 'w, 'l + 'r) gpv" where
  "rcal u w = Pause (Inr w) (\<lambda>r. Done (projr r, u))"

definition rlift :: "('a, 'w, 'r) gpv \<Rightarrow> ('a, 'x + 'w, 'l + 'r) gpv" where
  "rlift G = map_gpv fst id (inline rcal G ())"

lemma exec_rlift:
  assumes "\<And>s w. cal' s (Inr w) = map_spmf (\<lambda>(r, s'). (Inr r, s')) (cal s w)"
  shows "exec_gpv cal' (rlift G) s = exec_gpv cal G s"
proof -
  define C where "C = (\<lambda>(u :: unit, s') y. map_spmf (\<lambda>((z, u'), s''). (z, u', s'')) (exec_gpv cal' (rcal u y) s'))"
  have C: "C (Pair () s') y = map_spmf (\<lambda>(r, s''). (r, Pair () s'')) (cal s' y)" for s' y
    by (simp add: C_def rcal_def assms map_spmf_conv_bind_spmf split_def)
  have "exec_gpv C G (Pair () s) = map_spmf (\<lambda>(r, s''). (r, Pair () s'')) (exec_gpv cal G s)"
    by (rule exec_gpv_proj[where f="Pair ()"]) (rule C)
  then show ?thesis
    unfolding rlift_def exec_gpv_map_gpv_id exec_gpv_inline C_def[symmetric]
    by (simp add: spmf.map_comp o_def split_def)
qed

lemma rlift_lossless:
  assumes "lossless_gpv \<I>_full G"
  shows "lossless_gpv \<I>_full (rlift G)"
proof -
  have "lossless_gpv \<I>_full (inline rcal G ())"
    by (rule lossless_inline[where \<I>=\<I>_full]) (auto simp add: assms rcal_def)
  then show ?thesis by (simp add: rlift_def)
qed

lemma rlift_bound:
  assumes "interaction_bounded_by' c G n" and c: "\<And>w. c' (Inr w) = c w"
  shows "interaction_bounded_by' c' (rlift G) n"
proof -
  have "interaction_bounded_by c' (inline rcal G ()) (enat n * 1)"
  proof (rule interaction_bounded_by_inline[where consider'=c, OF assms(1)])
    show "interaction_bounded_by c' (rcal s x) 1" if "c x" for s x
      using that by (simp add: rcal_def c)
    show "interaction_bounded_by c' (rcal s x) 0" if "\<not> c x" for s x
      using that by (simp add: rcal_def c)
  qed
  then have "interaction_bounded_by' c' (inline rcal G ()) n" by simp
  then show ?thesis unfolding rlift_def by (rule interaction_bounded_by_map_gpv_id)
qed

lemma apadq_none: "interaction_bounded_by' (\<lambda>_. False) (apadq h en xs) 0"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons l xs)
  show ?case unfolding apadq.simps
    by (rule ibb'_Pause_skip, simp, rule ibb'_bind0, rule Cons.IH, simp)
qed

text \<open>The counts of the two stages of the adversary of a hybrid step add up to the counts
  of the whole run.\<close>

lemma hyb_count:
  fixes q0 :: nat
  assumes kn: "k \<le> n"
  shows "q0 + k * (qs + qc) + ((n - k) * (qc + qs) + q1) = q0 + n * (qs + qc) + q1"
proof -
  have a: "(n - k) * (qc + qs) = (n - k) * (qs + qc)" by (simp add: add.commute)
  have b: "k * (qs + qc) + (n - k) * (qs + qc) = n * (qs + qc)"
    using kn by (simp add: add_mult_distrib[symmetric])
  show ?thesis unfolding a using b by linarith
qed

context secrecy_adaptive
begin

lemma asealg_none: "interaction_bounded_by' (\<lambda>_. False) (asealg b P ctx m0 m1) 0"
  unfolding asealg_def
  by (rule ibb'_lift_bind, rule ibb'_Pause_skip, simp, rule ibb'_bind0, rule apadq_none, simp)

text \<open>\<open>chal_plain\<close> for a header given by an equation.\<close>

lemma chal_plain_h:
  assumes h: "hdr = header (formula, P) ctx"
  shows "bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
     bind_spmf bk_gen (\<lambda>bk. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) ls) (\<lambda>prs.
       (let h = digest hdr; \<rho> = tsel dt (K, h) (cf, cn, bk);
            en = aenc (fst (snd \<rho>)) P; kk = (\<lambda>l. Some (snd (en l))); pr = pfix Real h kk tp prs
        in \<Phi> (act b (snd (snd \<rho>)) hdr (awr en (\<lambda>l. FS.dist formula K (fst \<rho>) l + pr l)) m0 m1)
             (ovr h kk pr tp, dt((K, h) \<mapsto> \<rho>), opened)))))))
   = bind_spmf (exec_gpv (orc0 sd) (asealg b P ctx m0 m1) (tp, dt)) (\<lambda>(ct, t'). \<Phi> ct (fst t', snd t', opened))"
  unfolding h by (rule chal_plain)

end

section \<open>The single-challenge game with the hash, as a program against the plain oracles\<close>

context secrecy_adaptive_hash
begin

lemma horc_hpl: "hpl F cal (snd s) q = map_spmf (\<lambda>(r, s'). (r, snd s')) (horc (\<lambda>_. False) (\<lambda>_. F) cal s q)"
  by (cases s; cases q) (simp_all add: hpl_def horc_def spmf.map_comp o_def split_def)

text \<open>The opening queries that are refused until the last challenge, among all queries.\<close>

definition hrf where
  "hrf q = (case q of Inl x \<Rightarrow> None | Inr w \<Rightarrow> map_option Inr (P.orf w))"

lemma forc_hpl_Inr:
  "forc hrf (hpl F cal) s (Inr w) = map_spmf (\<lambda>(r, s'). (Inr r, s')) (forc P.orf cal s w)"
  by (cases w) (simp_all add: forc_def hrf_def hpl_def P.orf_def o_def)

lemma flt_hpl:
  "exec_gpv (hpl F (P.aporc sd)) (bind_gpv (flt hrf M) f) (fst t, snd t, opened)
   = bind_spmf (exec_gpv (hpl F (P.orc0 sd)) M t)
       (\<lambda>(x, t'). exec_gpv (hpl F (P.aporc sd)) (f x) (fst t', snd t', opened))"
proof -
  have o: "forc hrf (hpl F (P.aporc sd)) (fst t, snd t, opened) q
      = map_spmf (\<lambda>(r, t'). (r, (fst t', snd t', opened))) (hpl F (P.orc0 sd) t q)" for t q
  proof (cases q)
    case (Inl x)
    then show ?thesis by (simp add: forc_def hrf_def hpl_def)
  next
    case (Inr w)
    show ?thesis unfolding Inr forc_hpl_Inr P.forc_aporc hpl_Inr
      by (simp add: spmf.map_comp o_def split_def)
  qed
  have "exec_gpv (forc hrf (hpl F (P.aporc sd))) M (fst t, snd t, opened)
      = map_spmf (\<lambda>(r, t'). (r, (fst t', snd t', opened))) (exec_gpv (hpl F (P.orc0 sd)) M t)"
    by (rule exec_gpv_proj[where f="\<lambda>t. (fst t, snd t, opened)"]) (rule o)
  then show ?thesis by (simp add: exec_gpv_bind exec_flt bind_map_spmf o_def split_def)
qed

text \<open>Sealing with the labelled keys \<open>Pl\<close>: the sealing program of the game without labels, for
  the encapsulation keys and the context that carries the labels; it asks no hash query.\<close>

definition hsl where
  "hsl Pl = (\<lambda>b ctx m0 m1. rlift (P.asealg b (Q.ek (\<lambda>a. fst (Pl a)) (ctx, \<lambda>a. snd (Pl a))) (ctx, \<lambda>a. snd (Pl a)) m0 m1))"

lemma hsl_lossless: "lossless_gpv \<I>_full (hsl Pl b ctx m0 m1)"
  unfolding hsl_def by (rule rlift_lossless) (rule P.asealg_lossless)

lemma hsl_der: "interaction_bounded_by' is_hder (hsl Pl b ctx m0 m1) (Suc 0)"
  unfolding hsl_def by (rule rlift_bound[OF P.asealg_der]) simp

lemma hsl_pad: "interaction_bounded_by' is_hpad (hsl Pl b ctx m0 m1) (length (leaf_paths formula))"
  unfolding hsl_def by (rule rlift_bound[OF P.asealg_pad]) simp

lemma hsl_hsh: "interaction_bounded_by' is_hsh (hsl Pl b ctx m0 m1) 0"
  unfolding hsl_def by (rule rlift_bound[OF P.asealg_none]) simp

lemma hrun1_fst:
  assumes v: "valid_msgs m0 m1"
  shows "map_spmf fst (hrun1 False (horc (\<lambda>_. False) (\<lambda>_. F)) b \<A>1 bk cn Pe sd cu m0 m1 st hl0 (tp, dt) K cf prs)
       = (let h = digest (hdrL Pe cu); \<rho> = tsel dt (K, h) (cf, cn, bk);
              en = P.aenc (fst (snd \<rho>)) Pe; kk = (\<lambda>l. Some (snd (en l))); pr = P.pfix Real h kk tp prs
          in map_spmf fst (exec_gpv (hpl F (P.aporc sd))
               (\<A>1 st (P.act b (snd (snd \<rho>)) (hdrL Pe cu) (P.awr en (\<lambda>l. Q.FS.dist formula K (fst \<rho>) l + pr l)) m0 m1))
               (P.ovr h kk pr tp, dt((K, h) \<mapsto> \<rho>), opened)))"
proof -
  have e: "map_spmf fst (exec_gpv (horc (\<lambda>_. False) (\<lambda>_. F) (P.orc Real (sd, h, kk, pr, K, \<rho>))) A (cs, s))
      = map_spmf fst (exec_gpv (hpl F (P.aporc sd)) A (P.ppj h kk pr K \<rho> s))" for h kk pr K \<rho> A cs s
  proof -
    have 1: "exec_gpv (hpl F (P.orc Real (sd, h, kk, pr, K, \<rho>))) A (snd (cs, s))
        = map_spmf (\<lambda>(r, s'). (r, snd s')) (exec_gpv (horc (\<lambda>_. False) (\<lambda>_. F) (P.orc Real (sd, h, kk, pr, K, \<rho>))) A (cs, s))"
      by (rule exec_gpv_proj[where f=snd]) (rule horc_hpl)
    have 2: "exec_gpv (hpl F (P.aporc sd)) A (P.ppj h kk pr K \<rho> s)
        = map_spmf (\<lambda>(r, s'). (r, P.ppj h kk pr K \<rho> s')) (exec_gpv (hpl F (P.orc Real (sd, h, kk, pr, K, \<rho>))) A s)"
      by (rule exec_gpv_proj[where f="P.ppj h kk pr K \<rho>"]) (rule hpl_proj, rule P.orc_aporc)
    show ?thesis using 1 by (simp add: 2 spmf.map_comp o_def split_def)
  qed
  show ?thesis using v
    by (simp add: hrun1_def P.rsel_def Let_def spmf.map_comp o_def split_def e P.ast0_def P.ppj_def)
qed

lemma hbody_plain:
  "spmf (bind_spmf bk_gen (\<lambda>bk. bind_spmf (sampf (\<lambda>_. coin_gen) (leaf_paths formula)) (\<lambda>cn.
      map_spmf fst (hbody False (hor F) (horc (\<lambda>_. False) (\<lambda>_. F)) b \<A>0 \<A>1 bk cn Pk u lk sd)))) True
   = spmf (SGg (hpl F (P.orc0 sd)) (hpl F (P.aporc sd)) (\<lambda>t. (fst t, snd t, opened)) (hsl (\<lambda>a. (Pk a, u a))) valid_msgs b
       (\<A>0 (\<lambda>a. (Pk a, u a)) lk) \<A>1 (Map.empty, Map.empty)) True"
proof -
  let ?U = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  let ?C = "sampf (\<lambda>_. coin_gen) (leaf_paths formula)"
  let ?S0 = "exec_gpv (por (hor F) (P.orc0 sd)) (\<A>0 (\<lambda>a. (Pk a, u a)) lk) ({}, Map.empty, Map.empty)"
  define Y where "Y bk cn z K cf = bind_spmf (sampf (\<lambda>_. ?U) (leaf_paths formula)) (\<lambda>prs. map_spmf fst
      (hrun1 False (horc (\<lambda>_. False) (\<lambda>_. F)) b \<A>1 bk cn (Q.ek Pk (fst (fst z), u)) sd (fst (fst z), u)
         (fst (snd (fst z))) (fst (snd (snd (fst z)))) (snd (snd (snd (fst z)))) (fst (snd z)) (snd (snd z)) K cf prs))"
    for bk cn z K cf
  have E: "bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn.
        map_spmf fst (hbody False (hor F) (horc (\<lambda>_. False) (\<lambda>_. F)) b \<A>0 \<A>1 bk cn Pk u lk sd)))
      = bind_spmf ?S0 (\<lambda>z. bind_spmf ?U (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf ?C (\<lambda>cn. bind_spmf bk_gen (\<lambda>bk. Y bk cn z K cf)))))"
  proof -
    have "bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn.
          map_spmf fst (hbody False (hor F) (horc (\<lambda>_. False) (\<lambda>_. F)) b \<A>0 \<A>1 bk cn Pk u lk sd)))
        = bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. bind_spmf ?S0 (\<lambda>z. bind_spmf ?U (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. Y bk cn z K cf)))))"
      by (simp add: hbody_def Y_def map_bind_spmf o_def)
    also have "\<dots> = bind_spmf ?S0 (\<lambda>z. bind_spmf ?U (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf ?C (\<lambda>cn. bind_spmf bk_gen (\<lambda>bk. Y bk cn z K cf)))))"
      by (rule bind_sink3)
    finally show ?thesis .
  qed
  have S0: "exec_gpv (hpl F (P.orc0 sd)) (\<A>0 (\<lambda>a. (Pk a, u a)) lk) (Map.empty, Map.empty)
      = map_spmf (\<lambda>(r, s'). (r, snd s')) ?S0"
  proof -
    have "exec_gpv (hpl F (P.orc0 sd)) (\<A>0 (\<lambda>a. (Pk a, u a)) lk) (snd s0)
        = map_spmf (\<lambda>(r, s'). (r, snd s')) (exec_gpv (por (hor F) (P.orc0 sd)) (\<A>0 (\<lambda>a. (Pk a, u a)) lk) s0)" for s0
      by (rule exec_gpv_proj[where f=snd]) (rule por_hpl)
    from this[of "({}, Map.empty, Map.empty)"] show ?thesis by simp
  qed
  have Z: "spmf (bind_spmf ?U (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf ?C (\<lambda>cn. bind_spmf bk_gen (\<lambda>bk. Y bk cn z K cf))))) True
      = spmf ((\<lambda>(r, t). case r of (ctx, m0, m1, st) \<Rightarrow> if valid_msgs m0 m1
           then bind_spmf (exec_gpv (hpl F (P.orc0 sd)) (hsl (\<lambda>a. (Pk a, u a)) b ctx m0 m1) t)
             (\<lambda>(ct, t'). map_spmf fst (exec_gpv (hpl F (P.aporc sd)) (\<A>1 st ct) (fst t', snd t', opened)))
           else return_spmf False) ((\<lambda>(r, s'). (r, snd s')) z)) True" for z
  proof -
    obtain ctx m0 m1 st hl0 tp dt where z: "z = ((ctx, m0, m1, st), (hl0, (tp, dt)))" by (cases z) auto
    have sle: "exec_gpv (hpl F (P.orc0 sd)) (hsl (\<lambda>a. (Pk a, u a)) b ctx m0 m1) (tp, dt)
        = exec_gpv (P.orc0 sd) (P.asealg b (Q.ek Pk (ctx, u)) (ctx, u) m0 m1) (tp, dt)"
      unfolding hsl_def fst_conv snd_conv by (rule exec_rlift) (rule hpl_Inr)
    show ?thesis
    proof (cases "valid_msgs m0 m1")
      case True
      have "bind_spmf ?U (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf ?C (\<lambda>cn. bind_spmf bk_gen (\<lambda>bk. Y bk cn z K cf))))
          = bind_spmf (exec_gpv (P.orc0 sd) (P.asealg b (Q.ek Pk (ctx, u)) (ctx, u) m0 m1) (tp, dt))
              (\<lambda>(ct, t'). map_spmf fst (exec_gpv (hpl F (P.aporc sd)) (\<A>1 st ct) (fst t', snd t', opened)))"
        unfolding Y_def z fst_conv snd_conv hrun1_fst[OF True]
        by (rule P.chal_plain_h[where \<Phi>="\<lambda>ct s. map_spmf fst (exec_gpv (hpl F (P.aporc sd)) (\<A>1 st ct) s)"])
           (simp add: hdrL_def cong: if_cong)
      then show ?thesis using True by (simp add: z sle)
    next
      case False
      then show ?thesis by (simp add: Y_def z hrun1_def)
    qed
  qed
  show ?thesis unfolding E SGg_def S0 bind_map_spmf o_def by (rule spmf_bind_cong_T) (rule Z)
qed

lemma hgame_plain:
  "spmf (hgame b \<A>0 \<A>1) True
   = spmf (bind_spmf kst_gen (\<lambda>k. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
       SGg (hpl F (P.orc0 (prv k))) (hpl F (P.aporc (prv k))) (\<lambda>t. (fst t, snd t, opened))
         (hsl (\<lambda>a. (Q.pkf (sdf k) a, lab (sdf k) F a))) valid_msgs b
         (\<A>0 (\<lambda>a. (Q.pkf (sdf k) a, lab (sdf k) F a)) (plk k)) \<A>1 (Map.empty, Map.empty)))) True"
proof -
  let ?C = "sampf (\<lambda>_. coin_gen) (leaf_paths formula)"
  let ?U = "spmf_of_set (UNIV :: ('tw \<times> 'dd \<times> 'z \<Rightarrow> 'l) set)"
  let ?B = "\<lambda>k F bk cn. map_spmf fst (hbody False (hor F) (horc (\<lambda>_. False) (\<lambda>_. F)) b \<A>0 \<A>1 bk cn
      (Q.pkf (sdf k)) (lab (sdf k) F) (plk k) (prv k))"
  have "hgame b \<A>0 \<A>1 = bind_spmf kst_gen (\<lambda>k. bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. bind_spmf ?U (\<lambda>F. ?B k F bk cn))))"
    unfolding hgame_def by (rule bind_rot3)
  also have "\<dots> = bind_spmf kst_gen (\<lambda>k. bind_spmf ?U (\<lambda>F. bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. ?B k F bk cn))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_rot3)
  finally have X: "hgame b \<A>0 \<A>1
      = bind_spmf kst_gen (\<lambda>k. bind_spmf ?U (\<lambda>F. bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. ?B k F bk cn))))" .
  show ?thesis unfolding X by (rule spmf_bind_cong_T, rule spmf_bind_cong_T, rule hbody_plain)
qed

section \<open>The game with several challenges and the hash\<close>

text \<open>
  \<open>hmgame n bs\<close>: the key state and a uniformly random hash function F. Stage 0 gets the
  labelled keys and the initial leak with the seeds of the initially opened set. It and the
  steps between the n + 1 challenges run against F, the lazily sampled pad and derivation
  oracles and the opening oracle that answers inside the initially opened set. Challenge i is
  sealed to the left message if \<open>bs i\<close>. The last stage runs against F and the plain oracle,
  whose opening oracle refuses only what would make the opened set satisfy the formula.
\<close>

definition hmgame where
  "hmgame n bs \<A>0 \<A>c \<A>1 = bind_spmf kst_gen (\<lambda>k. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
     MGg (hpl F (P.orc0 (prv k))) (hpl F (P.aporc (prv k))) (\<lambda>t. (fst t, snd t, opened))
       (hsl (\<lambda>a. (Q.pkf (sdf k) a, lab (sdf k) F a))) valid_msgs n bs
       (\<A>0 (\<lambda>a. (Q.pkf (sdf k) a, lab (sdf k) F a)) (plk k)) \<A>c \<A>1 (Map.empty, Map.empty)))"

definition hmadv where
  "hmadv n \<A>0 \<A>c \<A>1 = \<bar>spmf (hmgame n (\<lambda>_. True) \<A>0 \<A>c \<A>1) True - spmf (hmgame n (\<lambda>_. False) \<A>0 \<A>c \<A>1) True\<bar>"

text \<open>The adversary of hybrid step k against \<open>hgame\<close>.\<close>

definition hred0 where
  "hred0 k bs \<A>0 \<A>c Pl lk = map_gpv (\<lambda>(ctx, m0, m1, st). (ctx, m0, m1, (Pl, st))) id
     (MR0 k (hsl Pl) valid_msgs bs (\<A>0 Pl lk) \<A>c)"

definition hred1 where
  "hred1 m k bs \<A>c \<A>1 = (\<lambda>(Pl, st) ct. MR1 m k hrf (hsl Pl) valid_msgs bs \<A>c \<A>1 st ct)"

lemma hmgame_hyb:
  assumes kn: "k \<le> n"
  shows "spmf (hmgame n (bs(k := b)) \<A>0 \<A>c \<A>1) True
       = spmf (hgame b (hred0 k bs \<A>0 \<A>c) (hred1 (n - k) k bs \<A>c \<A>1)) True"
proof -
  have H: "MGg (hpl F (P.orc0 sd)) (hpl F (P.aporc sd)) (\<lambda>t. (fst t, snd t, opened)) (hsl Pl) valid_msgs n (bs(k := b)) (\<A>0 Pl lk) \<A>c \<A>1 t0
      = SGg (hpl F (P.orc0 sd)) (hpl F (P.aporc sd)) (\<lambda>t. (fst t, snd t, opened)) (hsl Pl) valid_msgs b
          (hred0 k bs \<A>0 \<A>c Pl lk) (hred1 (n - k) k bs \<A>c \<A>1) t0" for F sd Pl lk t0
  proof -
    have "MGg (hpl F (P.orc0 sd)) (hpl F (P.aporc sd)) (\<lambda>t. (fst t, snd t, opened)) (hsl Pl) valid_msgs n (bs(k := b)) (\<A>0 Pl lk) \<A>c \<A>1 t0
        = SGg (hpl F (P.orc0 sd)) (hpl F (P.aporc sd)) (\<lambda>t. (fst t, snd t, opened)) (hsl Pl) valid_msgs b
            (MR0 k (hsl Pl) valid_msgs bs (\<A>0 Pl lk) \<A>c) (MR1 (n - k) k hrf (hsl Pl) valid_msgs bs \<A>c \<A>1) t0"
      by (rule mhyb_gen[OF _ kn]) (rule flt_hpl)
    then show ?thesis by (simp add: hred0_def hred1_def SGg_retag)
  qed
  show ?thesis unfolding hgame_plain hmgame_def by (simp only: H)
qed

lemma hmgame_cong:
  assumes "\<And>i. i \<le> n \<Longrightarrow> bs i = bs' i"
  shows "hmgame n bs \<A>0 \<A>c \<A>1 = hmgame n bs' \<A>0 \<A>c \<A>1"
proof -
  have a: "maft n sl vd bs \<A>c 0 = maft n sl vd bs' \<A>c 0" for sl vd
    by (rule maft_cong) (rule assms, simp)
  have b: "bs 0 = bs' 0" by (rule assms) simp
  show ?thesis by (simp add: hmgame_def MGg_def mpre_def a b)
qed

theorem hmulti_hybrid:
  "hmadv n \<A>0 \<A>c \<A>1
   \<le> (\<Sum>k<Suc n. hadv (hred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (hred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))"
proof -
  let ?H = "\<lambda>k. spmf (hmgame n (\<lambda>i. i < k) \<A>0 \<A>c \<A>1) True"
  have top: "hmgame n (\<lambda>_. True) \<A>0 \<A>c \<A>1 = hmgame n (\<lambda>i. i < Suc n) \<A>0 \<A>c \<A>1"
    by (rule hmgame_cong) simp
  have bot: "hmgame n (\<lambda>_. False) \<A>0 \<A>c \<A>1 = hmgame n (\<lambda>i. i < 0) \<A>0 \<A>c \<A>1" by simp
  have stp: "\<bar>?H k - ?H (Suc k)\<bar>
      = hadv (hred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (hred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1)" if "k \<le> n" for k
  proof -
    have u1: "(\<lambda>i. i < k)(k := True) = (\<lambda>i. i < Suc k)" by (auto simp add: fun_eq_iff)
    have u0: "(\<lambda>i. i < k)(k := False) = (\<lambda>i. i < k)" by (auto simp add: fun_eq_iff)
    have s: "?H (Suc k) = spmf (hgame True (hred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (hred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1)) True"
      using hmgame_hyb[OF that, where bs="\<lambda>i. i < k" and b=True] by (simp only: u1)
    have z: "?H k = spmf (hgame False (hred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (hred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1)) True"
      using hmgame_hyb[OF that, where bs="\<lambda>i. i < k" and b=False] by (simp only: u0)
    show ?thesis unfolding s z hadv_def by (rule abs_minus_commute)
  qed
  have "hmadv n \<A>0 \<A>c \<A>1 = \<bar>?H (Suc n) - ?H 0\<bar>"
    by (simp only: hmadv_def top bot)
  also have "\<dots> = \<bar>?H 0 - ?H (Suc n)\<bar>" by (rule abs_minus_commute)
  also have "\<dots> \<le> (\<Sum>k<Suc n. \<bar>?H k - ?H (Suc k)\<bar>)" by (rule telescope_abs)
  also have "\<dots> = (\<Sum>k<Suc n. hadv (hred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (hred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))"
    by (rule sum.cong[OF refl], rule stp) simp
  finally show ?thesis .
qed

text \<open>
  From a bound for \<open>hgame\<close> to a bound for the game with n + 1 challenges. \<open>Bnd qp qd qh\<close> is any
  bound on \<open>hadv\<close> in terms of the numbers of pad, derivation and hash queries of the two
  stages together. The result is that bound once per challenge, for the adversary of that
  hybrid step and the query counts of the whole run: per challenge that the adversary of a
  step seals, one derivation point and one pad point per leaf more, and no hash point.
\<close>

lemma hmulti_transfer:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes single: "\<And>B0 B1 qd0 qd1 qp0 qp1 qh0 qh1.
      (\<And>P os. lossless_gpv \<I>_full (B0 P os)) \<Longrightarrow> (\<And>st ct. lossless_gpv \<I>_full (B1 st ct))
      \<Longrightarrow> (\<And>P os. interaction_bounded_by' is_hder (B0 P os) qd0) \<Longrightarrow> (\<And>st ct. interaction_bounded_by' is_hder (B1 st ct) qd1)
      \<Longrightarrow> (\<And>P os. interaction_bounded_by' is_hpad (B0 P os) qp0) \<Longrightarrow> (\<And>st ct. interaction_bounded_by' is_hpad (B1 st ct) qp1)
      \<Longrightarrow> (\<And>P os. interaction_bounded_by' is_hsh (B0 P os) qh0) \<Longrightarrow> (\<And>st ct. interaction_bounded_by' is_hsh (B1 st ct) qh1)
      \<Longrightarrow> hadv B0 B1 \<le> Bnd (qp0 + qp1) (qd0 + qd1) (qh0 + qh1) B0 B1"
    and l0: "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)"
    and lc: "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_hder (\<A>0 P os) qd0"
    and dc: "\<And>st ct. interaction_bounded_by' is_hder (\<A>c st ct) qdc"
    and d1: "\<And>st ct. interaction_bounded_by' is_hder (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_hpad (\<A>0 P os) qp0"
    and pc: "\<And>st ct. interaction_bounded_by' is_hpad (\<A>c st ct) qpc"
    and p1: "\<And>st ct. interaction_bounded_by' is_hpad (\<A>1 st ct) qp1"
    and h0: "\<And>P os. interaction_bounded_by' is_hsh (\<A>0 P os) qh0"
    and hc: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>c st ct) qhc"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
  shows "hmadv n \<A>0 \<A>c \<A>1
     \<le> (\<Sum>k<Suc n. Bnd (qp0 + n * (length (leaf_paths formula) + qpc) + qp1) (qd0 + n * Suc qdc + qd1) (qh0 + n * qhc + qh1)
          (hred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (hred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))"
proof -
  have "hmadv n \<A>0 \<A>c \<A>1
      \<le> (\<Sum>k<Suc n. hadv (hred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (hred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))"
    by (rule hmulti_hybrid)
  also have "\<dots> \<le> (\<Sum>k<Suc n. Bnd (qp0 + n * (length (leaf_paths formula) + qpc) + qp1) (qd0 + n * Suc qdc + qd1) (qh0 + n * qhc + qh1)
          (hred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (hred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))"
  proof (rule sum_mono)
    fix k assume "k \<in> {..<Suc n}"
    then have kn: "k \<le> n" by simp
    let ?B0 = "hred0 k (\<lambda>i. i < k) \<A>0 \<A>c" and ?B1 = "hred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1"
    let ?L = "length (leaf_paths formula)"
    have e1: "Suc 0 + qdc = Suc qdc" and e2: "0 + qhc = qhc" by simp_all
    have "hadv ?B0 ?B1 \<le> Bnd (qp0 + k * (?L + qpc) + ((n - k) * (qpc + ?L) + qp1))
        (qd0 + k * (Suc 0 + qdc) + ((n - k) * (qdc + Suc 0) + qd1))
        (qh0 + k * (0 + qhc) + ((n - k) * (qhc + 0) + qh1)) ?B0 ?B1"
    proof (rule single)
      show "lossless_gpv \<I>_full (?B0 P os)" for P os
        unfolding hred0_def by (rule MR0g_lossless) (rule l0 hsl_lossless lc)+
      show "lossless_gpv \<I>_full (?B1 st ct)" for st ct
        unfolding hred1_def by (rule MR1g_lossless) (rule hsl_lossless lc l1)+
      show "interaction_bounded_by' is_hder (?B0 P os) (qd0 + k * (Suc 0 + qdc))" for P os
        unfolding hred0_def by (rule MR0g_bound) (rule d0 hsl_der dc)+
      show "interaction_bounded_by' is_hder (?B1 st ct) ((n - k) * (qdc + Suc 0) + qd1)" for st ct
        unfolding hred1_def by (rule MR1g_bound) (rule hsl_der dc d1)+
      show "interaction_bounded_by' is_hpad (?B0 P os) (qp0 + k * (?L + qpc))" for P os
        unfolding hred0_def by (rule MR0g_bound) (rule p0 hsl_pad pc)+
      show "interaction_bounded_by' is_hpad (?B1 st ct) ((n - k) * (qpc + ?L) + qp1)" for st ct
        unfolding hred1_def by (rule MR1g_bound) (rule hsl_pad pc p1)+
      show "interaction_bounded_by' is_hsh (?B0 P os) (qh0 + k * (0 + qhc))" for P os
        unfolding hred0_def by (rule MR0g_bound) (rule h0 hsl_hsh hc)+
      show "interaction_bounded_by' is_hsh (?B1 st ct) ((n - k) * (qhc + 0) + qh1)" for st ct
        unfolding hred1_def by (rule MR1g_bound) (rule hsl_hsh hc h1)+
    qed
    from this[unfolded hyb_count[OF kn]]
    show "hadv ?B0 ?B1 \<le> Bnd (qp0 + n * (?L + qpc) + qp1) (qd0 + n * Suc qdc + qd1) (qh0 + n * qhc + qh1) ?B0 ?B1"
      unfolding e1 e2 .
  qed
  finally show ?thesis .
qed

text \<open>
  Secrecy against late corruption for n + 1 challenge ciphertexts, with the seed hashes
  published and the hash a random oracle. All stages are lossless; stage 0 asks at most
  \<open>qd0\<close>, \<open>qp0\<close>, \<open>qh0\<close> derivation, pad and hash points, each step between two challenges
  \<open>qdc\<close>, \<open>qpc\<close>, \<open>qhc\<close>, the last stage \<open>qd1\<close>, \<open>qp1\<close>, \<open>qh1\<close>. The bound is that of
  \<open>adaptive_hash_secrecy\<close>, once per challenge.
\<close>

theorem multi_hash_secrecy:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes l0: "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)"
    and lc: "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_hder (\<A>0 P os) qd0"
    and dc: "\<And>st ct. interaction_bounded_by' is_hder (\<A>c st ct) qdc"
    and d1: "\<And>st ct. interaction_bounded_by' is_hder (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_hpad (\<A>0 P os) qp0"
    and pc: "\<And>st ct. interaction_bounded_by' is_hpad (\<A>c st ct) qpc"
    and p1: "\<And>st ct. interaction_bounded_by' is_hpad (\<A>1 st ct) qp1"
    and h0: "\<And>P os. interaction_bounded_by' is_hsh (\<A>0 P os) qh0"
    and hc: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>c st ct) qhc"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "hmadv n \<A>0 \<A>c \<A>1
     \<le> (\<Sum>k<Suc n. (\<lambda>qp qd qh B0 B1.
            (\<Sum>i<length (leaf_paths formula). P.aleafc qp \<delta> i (W0 B0) (W1 B1))
            + 2 * (real qd / real CARD('m \<Rightarrow> 'f))
            + Q.aead_adv (P.aead_redA1 (W0 B0)) (P.aead_redA2 (W1 B1))
            + (\<Sum>i<length hs. hleaf qh i B0 B1))
          (qp0 + n * (length (leaf_paths formula) + qpc) + qp1) (qd0 + n * Suc qdc + qd1) (qh0 + n * qhc + qh1)
          (hred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (hred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))"
  by (rule hmulti_transfer[where Bnd="\<lambda>qp qd qh B0 B1.
            (\<Sum>i<length (leaf_paths formula). P.aleafc qp \<delta> i (W0 B0) (W1 B1))
            + 2 * (real qd / real CARD('m \<Rightarrow> 'f))
            + Q.aead_adv (P.aead_redA1 (W0 B0)) (P.aead_redA2 (W1 B1))
            + (\<Sum>i<length hs. hleaf qh i B0 B1)"], rule adaptive_hash_secrecy[OF _ _ _ _ _ _ _ _ \<delta>])
     (simp_all add: l0 lc l1 d0 dc d1 p0 pc p1 h0 hc h1)

end

section \<open>Tree-derived seeds\<close>

context secrecy_adaptive_hash_ggm
begin

text \<open>
  The same with tree-derived seeds and corruption of members' states: the bound of
  \<open>adaptive_hash_secrecy_ggm\<close>, once per challenge. This is the game closest to the code:
  committed keys with published seed hashes, seeds from the members' puncturable trees,
  openings by seed or by tree node.
\<close>

theorem multi_hash_secrecy_ggm:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes l0: "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)"
    and lc: "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_hder (\<A>0 P os) qd0"
    and dc: "\<And>st ct. interaction_bounded_by' is_hder (\<A>c st ct) qdc"
    and d1: "\<And>st ct. interaction_bounded_by' is_hder (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_hpad (\<A>0 P os) qp0"
    and pc: "\<And>st ct. interaction_bounded_by' is_hpad (\<A>c st ct) qpc"
    and p1: "\<And>st ct. interaction_bounded_by' is_hpad (\<A>1 st ct) qp1"
    and h0: "\<And>P os. interaction_bounded_by' is_hsh (\<A>0 P os) qh0"
    and hc: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>c st ct) qhc"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "H.hmadv n \<A>0 \<A>c \<A>1
     \<le> (\<Sum>k<Suc n. (\<lambda>qp qd qh B0 B1.
            (\<Sum>i<length (leaf_paths formula). hgleaf qp \<delta> i B0 B1)
            + 2 * (real qd / real CARD('m \<Rightarrow> 'f))
            + GG.aead_adv (H.P.aead_redA1 (H.W0 B0)) (H.P.aead_redA2 (H.W1 B1))
            + (\<Sum>i<length H.hs. hgterm qh i B0 B1))
          (qp0 + n * (length (leaf_paths formula) + qpc) + qp1) (qd0 + n * Suc qdc + qd1) (qh0 + n * qhc + qh1)
          (H.hred0 k (\<lambda>i. i < k) \<A>0 \<A>c) (H.hred1 (n - k) k (\<lambda>i. i < k) \<A>c \<A>1))"
  by (rule H.hmulti_transfer[where Bnd="\<lambda>qp qd qh B0 B1.
            (\<Sum>i<length (leaf_paths formula). hgleaf qp \<delta> i B0 B1)
            + 2 * (real qd / real CARD('m \<Rightarrow> 'f))
            + GG.aead_adv (H.P.aead_redA1 (H.W0 B0)) (H.P.aead_redA2 (H.W1 B1))
            + (\<Sum>i<length H.hs. hgterm qh i B0 B1)"], rule adaptive_hash_secrecy_ggm[OF _ _ _ _ _ _ _ _ \<delta>])
     (simp_all add: l0 lc l1 d0 dc d1 p0 pc p1 h0 hc h1)

end

end
