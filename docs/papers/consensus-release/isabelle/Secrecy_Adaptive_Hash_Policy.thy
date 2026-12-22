theory Secrecy_Adaptive_Hash_Policy
  imports Secrecy_Adaptive_Hash Tickets_Adaptive
begin

text \<open>
  The policy chosen after the keys are seen, in the game of theory \<open>Secrecy_Adaptive_Hash\<close>.

  A sender picks the access structure when it seals, and by then every key is published. Here
  stage 0 of the adversary, which has seen the labelled keys and has queried the oracles,
  names the policy together with the context and the messages: an index j below n into a
  family \<open>fm\<close> of formulas over the atoms. The formulas of the family have one shape (the same
  gates and leaf positions; they differ in which atom sits at which leaf), so that the
  derivation oracle, whose answer holds coefficients per gate and coins per leaf, is one
  oracle for all of them. None is satisfied by the initial opened set.

  Theorem \<open>policy_secrecy\<close>: the advantage is at most the sum, over the n policies of the
  family, of the bound of \<open>adaptive_hash_secrecy\<close> for that policy. The events "stage 0 named
  policy j" partition the runs, and the term for j is the advantage of the adversary that
  plays on when the policy is j and gives up otherwise; nothing is guessed. The cost is a sum
  over the policies the sender may choose from, not over the keys in scope: for a bound that
  counts each honest key once whatever the number of policies, the reductions of theory
  \<open>Secrecy_Adaptive\<close> would have to embed their challenge key before the policy is known,
  one reduction per key and occurrence. That proof is not here.
\<close>

lemma spmf_bind_zero:
  assumes "\<And>x. spmf (f x) y = 0"
  shows "spmf (bind_spmf p f) y = 0"
proof -
  have "spmf (bind_spmf p f) y \<le> 0" by (rule spmf_bind_le_const) (simp_all add: assms)
  then show ?thesis using pmf_nonneg[of "bind_spmf p f" "Some y"] by linarith
qed

locale secrecy_adaptive_hash_pol =
  H0: secrecy_adaptive_hash pt N d_gen ekf skf coin_gen encaps_det decaps kem_key_gen "fm 0" atoms opened rogue
    rkeys header digest aead_enc bk_gen valid_msgs kst_gen sdf lkf cov rvf pv pvi sdp lkp rvp tw
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and d_gen :: "'dd::finite spmf"
    and ekf :: "'dd \<Rightarrow> 'ek"
    and skf :: "'dd \<times> 'z::finite \<Rightarrow> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'ek \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and fm :: "nat \<Rightarrow> 'a formula"
    and atoms :: "'a list"
    and opened :: "'a set"
    and rogue :: "'a set"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'ek \<times> 'l::finite"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'ek \<times> 'l) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> ('m::finite \<Rightarrow> 'f)) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and kst_gen :: "'kst spmf"
    and sdf :: "'kst \<Rightarrow> 'a \<Rightarrow> 'dd \<times> 'z"
    and lkf :: "'kst \<Rightarrow> 'lk"
    and cov :: "'q \<Rightarrow> 'a set"
    and rvf :: "'kst \<Rightarrow> 'q \<Rightarrow> 'x"
    and pv :: "'a \<Rightarrow> 'kst \<Rightarrow> 'pv"
    and pvi :: "'a \<Rightarrow> 'pv spmf"
    and sdp :: "'a \<Rightarrow> 'pv \<Rightarrow> 'a \<Rightarrow> 'dd \<times> 'z"
    and lkp :: "'a \<Rightarrow> 'pv \<Rightarrow> 'lk"
    and rvp :: "'a \<Rightarrow> 'pv \<Rightarrow> 'q \<Rightarrow> 'x"
    and tw :: "'a \<Rightarrow> 'tw::finite"
  +
  fixes n :: nat
  assumes wf_fm: "H0.Q.FS.wf (fm j)"
    and unauth_fm: "\<not> sat opened (fm j)"
    and cover_fm: "l \<in> set (leaf_paths (fm j)) \<Longrightarrow> atom_at (fm j) l \<in> set atoms"
    and shape_fm: "leaf_paths (fm j) = leaf_paths (fm 0)"
    and coef_fm: "rcoef (fm j) = (rcoef (fm 0) :: (nat list \<Rightarrow> ('m \<Rightarrow> 'f) list) spmf)"
begin

sublocale S: secrecy_adaptive_hash pt N d_gen ekf skf coin_gen encaps_det decaps kem_key_gen "fm j" atoms opened rogue
    rkeys header digest aead_enc bk_gen valid_msgs kst_gen sdf lkf cov rvf pv pvi sdp lkp rvp tw
  for j
proof unfold_locales
  show "H0.Q.FS.wf (fm j)" by (rule wf_fm)
  show "\<not> sat opened (fm j)" by (rule unauth_fm)
  show "atom_at (fm j) l \<in> set atoms" if "l \<in> set (leaf_paths (fm j))" for l using that by (rule cover_fm)
qed (rule H0.Q.lossless_seed_gen H0.Q.lossless_coin_gen H0.Q.lossless_kem_key_gen H0.Q.rogue_opened
       H0.Q.lossless_bk_gen H0.Q.pv_sd H0.Q.pv_lk H0.Q.pv_rv | assumption)+

text \<open>The oracles before the challenge are one oracle for every policy of the family.\<close>

lemma rho_agree: "S.Q.rho_gen j = S.Q.rho_gen 0"
  unfolding S.Q.rho_gen_def by (simp add: shape_fm[of j] coef_fm[of j])

lemma ro_agree: "S.Q.ro j = S.Q.ro 0"
  by (intro ext) (simp only: S.Q.ro_def rho_agree[of j])

lemma orc0_agree: "S.P.orc0 j = S.P.orc0 0"
proof (rule ext)
  fix rv
  show "S.P.orc0 j rv = S.P.orc0 0 rv" unfolding S.P.orc0_def ro_agree[of j] ..
qed

text \<open>The challenge and stage 1 under policy j, after stage 0 has ended with the hash points
  \<open>hl0\<close> and the tables \<open>t0\<close>.\<close>

definition pcont where
  "pcont j b \<A>1 bk cn k F ctx m0 m1 st hl0 t0 =
     bind_spmf (spmf_of_set UNIV) (\<lambda>K.
     bind_spmf (rcoef (fm j)) (\<lambda>cf.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) (leaf_paths (fm j))) (\<lambda>prs.
       map_spmf fst (S.hrun1 j False (H0.horc (\<lambda>_. False) (\<lambda>_. F)) b \<A>1 bk cn
         (H0.Q.ek (H0.Q.pkf (sdf k)) (ctx, H0.lab (sdf k) F)) (H0.prv k) (ctx, H0.lab (sdf k) F) m0 m1 st hl0 t0 K cf prs))))"

text \<open>
  The game. As \<open>hgame\<close>, except that stage 0 also outputs the index of the policy; the
  challenge is sealed to that policy and the opening oracle of stage 1 refuses what would
  satisfy that policy. An index outside the family is a loss.
\<close>

definition hpgame where
  "hpgame b \<A>0 \<A>1 =
     bind_spmf bk_gen (\<lambda>bk.
     bind_spmf (sampf (\<lambda>_. coin_gen) (leaf_paths (fm 0))) (\<lambda>cn.
     bind_spmf kst_gen (\<lambda>k.
     bind_spmf (spmf_of_set UNIV) (\<lambda>F.
     bind_spmf (exec_gpv (por (hor F) (S.P.orc0 0 (H0.prv k)))
         (\<A>0 (\<lambda>a. (H0.Q.pkf (sdf k) a, H0.lab (sdf k) F a)) (H0.plk k)) ({}, Map.empty, Map.empty)) (\<lambda>z.
       if fst (fst z) < n then
         pcont (fst (fst z)) b \<A>1 bk cn k F (fst (snd (fst z))) (fst (snd (snd (fst z)))) (fst (snd (snd (snd (fst z)))))
           (snd (snd (snd (snd (fst z))))) (fst (snd z)) (snd (snd z))
       else return_spmf False)))))"

definition hpadv where
  "hpadv \<A>0 \<A>1 = \<bar>spmf (hpgame True \<A>0 \<A>1) True - spmf (hpgame False \<A>0 \<A>1) True\<bar>"

text \<open>The adversary for policy j: it plays on if stage 0 named j, and otherwise submits one
  message twice and answers False.\<close>

definition R0 where
  "R0 j \<A>0 Pk lk = map_gpv (\<lambda>r. if fst r = j then (fst (snd r), fst (snd (snd r)), fst (snd (snd (snd r))), Some (snd (snd (snd (snd r)))))
      else (fst (snd r), fst (snd (snd r)), fst (snd (snd r)), None)) id (\<A>0 Pk lk)"

definition R1 where
  "R1 \<A>1 st ct = (case st of Some s \<Rightarrow> \<A>1 s ct | None \<Rightarrow> Done False)"

lemma hrun1_R_none:
  "spmf (map_spmf fst (S.hrun1 j False O1 b (R1 \<A>1) bk cn Pe sd cu m0 m0 None hl0 t0 K cf prs)) True = 0"
  unfolding S.hrun1_def Let_def by (simp add: R1_def spmf.map_comp o_def split_def)

lemma hrun1_R_some:
  "S.hrun1 j False O1 b (R1 \<A>1) bk cn Pe sd cu m0 m1 (Some st) hl0 t0 K cf prs
   = S.hrun1 j False O1 b \<A>1 bk cn Pe sd cu m0 m1 st hl0 t0 K cf prs"
  by (simp add: S.hrun1_def R1_def)

lemma tail_R_none:
  "spmf (bind_spmf KK (\<lambda>K. bind_spmf CF (\<lambda>cf. bind_spmf PR (\<lambda>prs.
     map_spmf fst (S.hrun1 j False O1 b (R1 \<A>1) bk cn Pe sd cu m0 m0 None hl0 t0 K cf prs))))) True = 0"
  by (intro spmf_bind_zero hrun1_R_none)

lemma hbody_R:
  "spmf (map_spmf fst (S.hbody j False Hh O1 b (R0 j \<A>0) (R1 \<A>1) bk cn Pk u lk sd)) True
   = spmf (bind_spmf (exec_gpv (por Hh (S.P.orc0 j sd)) (\<A>0 (\<lambda>a. (Pk a, u a)) lk) ({}, Map.empty, Map.empty)) (\<lambda>z.
       if fst (fst z) = j then
         bind_spmf (spmf_of_set UNIV) (\<lambda>K.
         bind_spmf (rcoef (fm j)) (\<lambda>cf.
         bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) (leaf_paths (fm j))) (\<lambda>prs.
           map_spmf fst (S.hrun1 j False O1 b \<A>1 bk cn (H0.Q.ek Pk (fst (snd (fst z)), u)) sd (fst (snd (fst z)), u)
             (fst (snd (snd (fst z)))) (fst (snd (snd (snd (fst z))))) (snd (snd (snd (snd (fst z))))) (fst (snd z)) (snd (snd z)) K cf prs))))
       else return_spmf False)) True"
proof -
  let ?f = "\<lambda>r :: nat \<times> 'ctx \<times> 'msg \<times> 'msg \<times> _. if fst r = j then (fst (snd r), fst (snd (snd r)), fst (snd (snd (snd r))), Some (snd (snd (snd (snd r)))))
      else (fst (snd r), fst (snd (snd r)), fst (snd (snd r)), None)"
  have e: "exec_gpv (por Hh (S.P.orc0 j sd)) (R0 j \<A>0 (\<lambda>a. (Pk a, u a)) lk) s0
      = map_spmf (apfst ?f) (exec_gpv (por Hh (S.P.orc0 j sd)) (\<A>0 (\<lambda>a. (Pk a, u a)) lk) s0)" for s0
    by (simp add: R0_def exec_gpv_map_gpv_id)
  show ?thesis
    unfolding S.hbody_def e map_bind_spmf bind_map_spmf o_def
  proof (rule spmf_bind_cong_True)
    fix z
    show "spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (rcoef (fm j)) (\<lambda>cf.
            bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) (leaf_paths (fm j))) (\<lambda>prs.
              map_spmf fst (S.hrun1 j False O1 b (R1 \<A>1) bk cn (H0.Q.ek Pk (fst (fst (apfst ?f z)), u)) sd (fst (fst (apfst ?f z)), u)
                (fst (snd (fst (apfst ?f z)))) (fst (snd (snd (fst (apfst ?f z))))) (snd (snd (snd (fst (apfst ?f z)))))
                (fst (snd (apfst ?f z))) (snd (snd (apfst ?f z))) K cf prs))))) True
        = spmf (if fst (fst z) = j then
             bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (rcoef (fm j)) (\<lambda>cf.
               bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) (leaf_paths (fm j))) (\<lambda>prs.
                 map_spmf fst (S.hrun1 j False O1 b \<A>1 bk cn (H0.Q.ek Pk (fst (snd (fst z)), u)) sd (fst (snd (fst z)), u)
                   (fst (snd (snd (fst z)))) (fst (snd (snd (snd (fst z))))) (snd (snd (snd (snd (fst z))))) (fst (snd z)) (snd (snd z)) K cf prs))))
           else return_spmf False) True"
    proof (cases "fst (fst z) = j")
      case True
      then show ?thesis by (simp add: hrun1_R_some)
    next
      case False
      then show ?thesis by (simp add: tail_R_none)
    qed
  qed
qed

lemma hgame_R:
  "spmf (S.hgame j b (R0 j \<A>0) (R1 \<A>1)) True
   = spmf (bind_spmf bk_gen (\<lambda>bk.
     bind_spmf (sampf (\<lambda>_. coin_gen) (leaf_paths (fm 0))) (\<lambda>cn.
     bind_spmf kst_gen (\<lambda>k.
     bind_spmf (spmf_of_set UNIV) (\<lambda>F.
     bind_spmf (exec_gpv (por (hor F) (S.P.orc0 0 (H0.prv k)))
         (\<A>0 (\<lambda>a. (H0.Q.pkf (sdf k) a, H0.lab (sdf k) F a)) (H0.plk k)) ({}, Map.empty, Map.empty)) (\<lambda>z.
       if fst (fst z) = j then
         pcont j b \<A>1 bk cn k F (fst (snd (fst z))) (fst (snd (snd (fst z)))) (fst (snd (snd (snd (fst z)))))
           (snd (snd (snd (snd (fst z))))) (fst (snd z)) (snd (snd z))
       else return_spmf False)))))) True"
  unfolding S.hgame_def shape_fm[of j]
  by (intro spmf_bind_cong_True) (simp add: hbody_R pcont_def orc0_agree[of j] shape_fm[of j] cong: if_cong)

lemma hp_split:
  "spmf (hpgame b \<A>0 \<A>1) True = (\<Sum>j<n. spmf (S.hgame j b (R0 j \<A>0) (R1 \<A>1)) True)"
  unfolding hgame_R hpgame_def
proof (rule spmf_bind_sum, rule spmf_bind_sum, rule spmf_bind_sum, rule spmf_bind_sum, goal_cases)
  case (1 bk cn k F)
  show ?case
    by (rule spmf_bind_split_index[where idx="\<lambda>z. fst (fst z)"
          and F="\<lambda>j z. pcont j b \<A>1 bk cn k F (fst (snd (fst z))) (fst (snd (snd (fst z)))) (fst (snd (snd (snd (fst z)))))
           (snd (snd (snd (snd (fst z))))) (fst (snd z)) (snd (snd z))"])
qed

text \<open>The bound of \<open>adaptive_hash_secrecy\<close> for policy j.\<close>

definition pbound where
  "pbound j qp qd qh \<delta> \<A>0 \<A>1 =
     (\<Sum>i<length (leaf_paths (fm j)). S.P.aleafc j qp \<delta> i (H0.W0 \<A>0) (H0.W1 \<A>1))
     + 2 * (real qd / real CARD('m \<Rightarrow> 'f))
     + H0.Q.aead_adv (S.P.aead_redA1 j (H0.W0 \<A>0)) (S.P.aead_redA2 j (H0.W1 \<A>1))
     + (\<Sum>i<length H0.hs. S.hleaf j qh i \<A>0 \<A>1)"

lemma R1_cases:
  assumes "\<And>st ct. P (\<A>1 st ct)" "P (Done False)"
  shows "P (R1 \<A>1 st' ct)"
  using assms by (cases st') (simp_all add: R1_def)

text \<open>
  Secrecy with the policy chosen after the keys, from a family of n policies of one shape,
  against late corruption, with the seed hashes published. The premises are those of
  \<open>adaptive_hash_secrecy\<close>. The bound is the sum over the family of that theorem's bound for
  each policy.
\<close>

theorem policy_secrecy:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes l0: "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_hder (\<A>0 P os) qd0"
    and d1: "\<And>st ct. interaction_bounded_by' is_hder (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_hpad (\<A>0 P os) qp0"
    and p1: "\<And>st ct. interaction_bounded_by' is_hpad (\<A>1 st ct) qp1"
    and h0: "\<And>P os. interaction_bounded_by' is_hsh (\<A>0 P os) qh0"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "hpadv \<A>0 \<A>1 \<le> (\<Sum>j<n. pbound j (qp0 + qp1) (qd0 + qd1) (qh0 + qh1) \<delta> (R0 j \<A>0) (R1 \<A>1))"
proof -
  have "hpadv \<A>0 \<A>1 = \<bar>\<Sum>j<n. (spmf (S.hgame j True (R0 j \<A>0) (R1 \<A>1)) True - spmf (S.hgame j False (R0 j \<A>0) (R1 \<A>1)) True)\<bar>"
    by (simp add: hpadv_def hp_split sum_subtractf)
  also have "\<dots> \<le> (\<Sum>j<n. \<bar>spmf (S.hgame j True (R0 j \<A>0) (R1 \<A>1)) True - spmf (S.hgame j False (R0 j \<A>0) (R1 \<A>1)) True\<bar>)"
    by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>j<n. pbound j (qp0 + qp1) (qd0 + qd1) (qh0 + qh1) \<delta> (R0 j \<A>0) (R1 \<A>1))"
  proof (rule sum_mono)
    fix j
    have "S.hadv j (R0 j \<A>0) (R1 \<A>1) \<le> pbound j (qp0 + qp1) (qd0 + qd1) (qh0 + qh1) \<delta> (R0 j \<A>0) (R1 \<A>1)"
      unfolding pbound_def
    proof (rule S.adaptive_hash_secrecy)
      show "lossless_gpv \<I>_full (R0 j \<A>0 P os)" for P os by (simp add: R0_def l0)
      show "lossless_gpv \<I>_full (R1 \<A>1 st ct)" for st ct by (rule R1_cases[where P="lossless_gpv \<I>_full"]) (simp_all add: l1)
      show "interaction_bounded_by' is_hder (R0 j \<A>0 P os) qd0" for P os
        unfolding R0_def by (rule interaction_bounded_by_map_gpv_id) (rule d0)
      show "interaction_bounded_by' is_hder (R1 \<A>1 st ct) qd1" for st ct
        by (rule R1_cases[where P="\<lambda>g. interaction_bounded_by' is_hder g qd1"]) (simp_all add: d1)
      show "interaction_bounded_by' is_hpad (R0 j \<A>0 P os) qp0" for P os
        unfolding R0_def by (rule interaction_bounded_by_map_gpv_id) (rule p0)
      show "interaction_bounded_by' is_hpad (R1 \<A>1 st ct) qp1" for st ct
        by (rule R1_cases[where P="\<lambda>g. interaction_bounded_by' is_hpad g qp1"]) (simp_all add: p1)
      show "interaction_bounded_by' is_hsh (R0 j \<A>0 P os) qh0" for P os
        unfolding R0_def by (rule interaction_bounded_by_map_gpv_id) (rule h0)
      show "interaction_bounded_by' is_hsh (R1 \<A>1 st ct) qh1" for st ct
        by (rule R1_cases[where P="\<lambda>g. interaction_bounded_by' is_hsh g qh1"]) (simp_all add: h1)
      show "spmf kem_key_gen k \<le> \<delta>" for k by (rule \<delta>)
    qed
    then show "\<bar>spmf (S.hgame j True (R0 j \<A>0) (R1 \<A>1)) True - spmf (S.hgame j False (R0 j \<A>0) (R1 \<A>1)) True\<bar>
        \<le> pbound j (qp0 + qp1) (qd0 + qd1) (qh0 + qh1) \<delta> (R0 j \<A>0) (R1 \<A>1)"
      by (simp add: S.hadv_def)
  qed
  finally show ?thesis .
qed

end

section \<open>An instance\<close>

text \<open>
  Two atoms with independent seeds, nothing opened at the start, and a family of two
  two-of-two policies of one shape that differ in which atom sits at which leaf. The
  adversary below names the second policy after its queries; stage 1 opens one atom and
  hashes the seed it gets.
\<close>

type_synonym polq = "(unit \<times> unit \<times> bool) + (unit, unit, unit \<Rightarrow> gf3329, bool) aquery"
type_synonym polr = "unit + (unit \<Rightarrow> gf3329, (nat list \<Rightarrow> (unit \<Rightarrow> gf3329) list) \<times> (nat list \<Rightarrow> unit) \<times> unit,
    (unit \<times> bool) \<times> (bool \<Rightarrow> (unit \<times> bool) option)) aresp"

lemma pol_shape: "leaf_paths (Gate k [Atom True, Atom False]) = leaf_paths (Gate k [Atom False, Atom True])"
  using leaf_paths_map_formula[of Not "Gate k [Atom False, Atom True]"] by simp

interpretation ex_pol: secrecy_adaptive_hash_pol "\<lambda>i. abs_gf (int i + 1)" 3328
  "return_spmf ()" "\<lambda>_. ()" "\<lambda>(_ :: unit \<times> bool). ()" "return_spmf ()" "\<lambda>_ _. ((), ())" "\<lambda>_ _. ()" "return_spmf ()"
  "\<lambda>j. if j = (1::nat) then Gate 2 [Atom True, Atom False] else Gate 2 [Atom False, Atom True]"
  "[False, True]" "{}" "{}" "\<lambda>(_ :: unit) (_ :: bool). ((), ())"
  "\<lambda>(_ :: bool formula \<times> (bool \<Rightarrow> unit \<times> unit)) (_ :: unit). ()" "\<lambda>_. ()"
  "\<lambda>(_ :: unit) (_ :: unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list) (m :: unit). m" "return_spmf ()" "\<lambda>_ _. True"
  "sampf (\<lambda>_. pair_spmf (return_spmf ()) (spmf_of_set UNIV)) [False, True]" "\<lambda>sd. sd"
  "\<lambda>(_ :: bool \<Rightarrow> unit \<times> bool) (_ :: bool). (None :: (unit \<times> bool) option)" "\<lambda>a. {a}" "\<lambda>sd a. sd a"
  "\<lambda>a sd. sd(a := undefined)"
  "\<lambda>a. map_spmf (\<lambda>sd. sd(a := undefined)) (sampf (\<lambda>_. pair_spmf (return_spmf ()) (spmf_of_set UNIV)) [False, True])"
  "\<lambda>a p. p" "\<lambda>a (_ :: bool \<Rightarrow> unit \<times> bool) (_ :: bool). (None :: (unit \<times> bool) option)" "\<lambda>a p q. p q"
  "\<lambda>(_ :: bool). ()" 2
  by unfold_locales (auto simp add: sat_Gate leaf_paths_Gate numeral_2_eq_2 pair_spmf_alt_def pol_shape)

definition pol_A0 :: "(bool \<Rightarrow> unit \<times> unit) \<Rightarrow> (bool \<Rightarrow> (unit \<times> bool) option) \<times> (bool \<Rightarrow> (unit \<times> bool) option)
    \<Rightarrow> (nat \<times> unit \<times> unit \<times> unit \<times> unit, polq, polr) gpv" where
  "pol_A0 P os = Pause (Inl ((), (), False)) (\<lambda>_. Pause (Inr (QDer (\<lambda>_. 0) ())) (\<lambda>_.
     Pause (Inr (QPad () () [0])) (\<lambda>_. Done (1, (), (), (), ()))))"

definition pol_A1 :: "unit \<Rightarrow> unit \<times> (unit \<times> (unit \<Rightarrow> gf3329)) list \<times> unit \<Rightarrow> (bool, polq, polr) gpv" where
  "pol_A1 st ct = Pause (Inr (QOpen True)) (\<lambda>r.
     Pause (Inl ((), case r of Inr (ROpen (Some v)) \<Rightarrow> fst v | _ \<Rightarrow> ((), False))) (\<lambda>_. Done True))"

lemma pol_premises:
  "lossless_gpv \<I>_full (pol_A0 P os)" "lossless_gpv \<I>_full (pol_A1 st ct)"
  "interaction_bounded_by' is_hder (pol_A0 P os) 1" "interaction_bounded_by' is_hder (pol_A1 st ct) 0"
  "interaction_bounded_by' is_hpad (pol_A0 P os) 1" "interaction_bounded_by' is_hpad (pol_A1 st ct) 0"
  "interaction_bounded_by' is_hsh (pol_A0 P os) 1" "interaction_bounded_by' is_hsh (pol_A1 st ct) 1"
  "spmf (return_spmf ()) k \<le> 1"
  by (simp_all add: pol_A0_def pol_A1_def one_enat_def zero_enat_def)

text \<open>The theorem applied to them.\<close>

lemmas pol_bound = ex_pol.policy_secrecy[where ?\<A>0.0=pol_A0 and ?\<A>1.0=pol_A1, OF pol_premises]

end
