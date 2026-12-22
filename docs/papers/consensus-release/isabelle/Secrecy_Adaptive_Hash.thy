theory Secrecy_Adaptive_Hash
  imports Secrecy_Adaptive Leaf_Hiding
begin

text \<open>
  Late corruption with the seed hashes in the game.

  pqtr-sched publishes with every key a hash of its seed (src/master.rs: \<open>keccak(seed)\<close> in the
  committed leaf; src/tickets.rs: \<open>keccak("pqtr/v2/ticket-seed-leaf", j, seed)\<close>). Theory
  \<open>Leaf_Hiding\<close> puts that hash, as a random oracle the adversary queries, into the static
  secrecy game. This theory puts it into the game of theory \<open>Secrecy_Adaptive\<close>, where the
  adversary opens atoms after it has seen the ciphertext.

  The seed is a pair (d, z), the encapsulation key is a function of d alone (FIPS 203,
  Algorithm 16; see theory \<open>Leaf_Hiding\<close>), and the public key of atom a is the pair of its
  encapsulation key and the label \<open>F (tw a, seed a)\<close> for a uniformly random function F. Both
  stages of the adversary query F beside the pad and derivation oracles. An opening returns
  the seeds of the atoms it covers, so the adversary recomputes their labels itself.

  Theorem \<open>adaptive_hash_hop\<close>: the game with the labels and the hash oracle is as hard as the
  game of theory \<open>Secrecy_Adaptive\<close> for the KEM whose public key is the encapsulation key
  alone, up to, for each atom that is not opened from the start and each challenge bit, the
  number of atoms plus the number of hash queries over the number of values of z, and the
  advantage against that atom's punctured view. Theorem \<open>adaptive_hash_secrecy\<close> then
  substitutes \<open>adaptive_secrecy\<close>.
\<close>

section \<open>Runs that agree until a bad state, under an invariant\<close>

lemma exec_gpv_inv_cong:
  fixes Q1 Q2 :: "'s \<Rightarrow> 'c \<Rightarrow> ('r \<times> 's) spmf"
  assumes eq: "\<And>s x. I s \<Longrightarrow> Q1 s x = Q2 s x"
    and inv: "\<And>s x y s'. I s \<Longrightarrow> (y, s') \<in> set_spmf (Q1 s x) \<Longrightarrow> I s'"
    and I: "I s"
  shows "exec_gpv Q1 A s = exec_gpv Q2 A s"
proof -
  let ?R = "\<lambda>(a :: 'r, s1' :: 's) (b :: 'r, s2' :: 's). a = b \<and> (s1' = s2' \<and> I s1')"
  let ?R' = "\<lambda>(a :: 'a, s1' :: 's) (b :: 'a, s2' :: 's). a = b \<and> (s1' = s2' \<and> I s1')"
  have "rel_spmf ?R' (exec_gpv Q1 A s) (exec_gpv Q2 A s)"
  proof (rule exec_gpv_oracle_bisim'[where X="\<lambda>s1 s2. s1 = s2 \<and> I s1"])
    show "s = s \<and> I s" using I by simp
    fix s1 s2 :: 's and x
    assume "s1 = s2 \<and> I s1"
    then have e: "s2 = s1" and i: "I s1" by blast+
    have "rel_spmf ?R (Q1 s1 x) (Q1 s1 x)"
      by (rule rel_spmf_reflI) (auto intro: inv[OF i])
    then show "rel_spmf ?R (Q1 s1 x) (Q2 s2 x)" by (simp add: e eq[OF i])
  qed
  then have "rel_spmf (=) (exec_gpv Q1 A s) (exec_gpv Q2 A s)"
    by (rule rel_spmf_mono) auto
  then show ?thesis by (simp add: spmf_rel_eq)
qed

lemma exec_gpv_bad_none:
  fixes Q :: "'s \<Rightarrow> 'c \<Rightarrow> ('r \<times> 's) spmf"
  assumes st: "\<And>s x y s'. bad s \<Longrightarrow> (y, s') \<in> set_spmf (Q s x) \<Longrightarrow> bad s'" and b: "bad s"
  shows "bind_spmf (exec_gpv Q A s) (keep (\<lambda>(a, s'). \<not> bad s')) = return_pmf None"
proof -
  interpret inv: callee_invariant_on Q bad \<I>_full
    by unfold_locales (auto intro: st)
  have "bind_spmf (exec_gpv Q A s) (keep (\<lambda>(a, s'). \<not> bad s')) = bind_spmf (exec_gpv Q A s) (\<lambda>_. return_pmf None)"
  proof (rule bind_spmf_cong[OF refl])
    fix r assume "r \<in> set_spmf (exec_gpv Q A s)"
    then have "(fst r, snd r) \<in> set_spmf (exec_gpv Q A s)" by simp
    then have "bad (snd r)" by (rule inv.exec_gpv_invariant) (simp_all add: b)
    then show "keep (\<lambda>(a, s'). \<not> bad s') r = return_pmf None" by (simp add: keep_def split_def)
  qed
  then show ?thesis by simp
qed

lemma exec_gpv_until_inv:
  fixes Q1 Q2 :: "'s \<Rightarrow> 'c \<Rightarrow> ('r \<times> 's) spmf"
  assumes step: "\<And>s x. I s \<Longrightarrow> \<not> bad s \<Longrightarrow> bind_spmf (Q1 s x) (keep (\<lambda>(y, s'). \<not> bad s')) = bind_spmf (Q2 s x) (keep (\<lambda>(y, s'). \<not> bad s'))"
    and st1: "\<And>s x y s'. bad s \<Longrightarrow> (y, s') \<in> set_spmf (Q1 s x) \<Longrightarrow> bad s'"
    and st2: "\<And>s x y s'. bad s \<Longrightarrow> (y, s') \<in> set_spmf (Q2 s x) \<Longrightarrow> bad s'"
    and inv: "\<And>s x y s'. I s \<Longrightarrow> (y, s') \<in> set_spmf (Q2 s x) \<Longrightarrow> I s'"
    and I: "I s"
  shows "bind_spmf (exec_gpv Q1 A s) (keep (\<lambda>(a, s'). \<not> bad s')) = bind_spmf (exec_gpv Q2 A s) (keep (\<lambda>(a, s'). \<not> bad s'))"
proof (cases "bad s")
  case True
  have 1: "bind_spmf (exec_gpv Q1 A s) (keep (\<lambda>(a, s'). \<not> bad s')) = return_pmf None"
    by (rule exec_gpv_bad_none[where bad=bad]) (auto intro: st1 True)
  have 2: "bind_spmf (exec_gpv Q2 A s) (keep (\<lambda>(a, s'). \<not> bad s')) = return_pmf None"
    by (rule exec_gpv_bad_none[where bad=bad]) (auto intro: st2 True)
  show ?thesis unfolding 1 2 ..
next
  case False
  define Q2' where "Q2' s x = (if I s then Q2 s x else Q1 s x)" for s x
  have e: "exec_gpv Q2' A s = exec_gpv Q2 A s"
  proof (rule exec_gpv_inv_cong[where I=I])
    show "Q2' s x = Q2 s x" if "I s" for s x using that by (simp add: Q2'_def)
    show "I s'" if "I s" "(y, s') \<in> set_spmf (Q2' s x)" for s x y s'
      using that inv[of s y s' x] by (simp add: Q2'_def)
    show "I s" by (rule I)
  qed
  have "bind_spmf (exec_gpv Q1 A s) (keep (\<lambda>(a, s'). \<not> bad s')) = bind_spmf (exec_gpv Q2' A s) (keep (\<lambda>(a, s'). \<not> bad s'))"
  proof (rule exec_gpv_until[where bad=bad])
    show "bind_spmf (Q1 s x) (keep (\<lambda>(y, s'). \<not> bad s')) = bind_spmf (Q2' s x) (keep (\<lambda>(y, s'). \<not> bad s'))" if "\<not> bad s" for s x
      using step[of s x] that by (simp add: Q2'_def)
    show "bad s'" if "bad s" "(y, s') \<in> set_spmf (Q1 s x)" for s x y s' using that by (rule st1)
    show "bad s'" if "bad s" "(y, s') \<in> set_spmf (Q2' s x)" for s x y s'
      using that st1[of s y s' x] st2[of s y s' x] by (simp add: Q2'_def split: if_split_asm)
    show "\<not> bad s" by (rule False)
  qed
  then show ?thesis by (simp add: e)
qed

text \<open>Two lossless runs that agree until a bad state reach it with the same probability.\<close>

lemma bad_prob_eq:
  fixes p q :: "('r \<times> 's) spmf"
  assumes eq: "bind_spmf p (keep (\<lambda>(a, s'). \<not> bad s')) = bind_spmf q (keep (\<lambda>(a, s'). \<not> bad s'))"
    and lp: "lossless_spmf p" and lq: "lossless_spmf q"
  shows "spmf (map_spmf (\<lambda>r. bad (snd r)) p) True = spmf (map_spmf (\<lambda>r. bad (snd r)) q) True"
  using compl_eq[OF eq lp lq] by (simp add: split_def)

lemma spmf_bind_le_sum:
  fixes n :: nat
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) y \<le> (\<Sum>i<n. spmf (g i x) y)"
  shows "spmf (bind_spmf p f) y \<le> (\<Sum>i<n. spmf (bind_spmf p (g i)) y)"
proof -
  have "spmf (bind_spmf p f) y = (\<integral>x. spmf (f x) y \<partial>measure_spmf p)" by (simp add: spmf_bind)
  also have "\<dots> \<le> (\<integral>x. (\<Sum>i<n. spmf (g i x) y) \<partial>measure_spmf p)"
    by (rule integral_mono_AE)
       (auto simp add: AE_measure_spmf_iff integrable_spmf_fun assms intro!: Bochner_Integration.integrable_sum)
  also have "\<dots> = (\<Sum>i<n. spmf (bind_spmf p (g i)) y)"
    by (simp add: spmf_bind integrable_spmf_fun Bochner_Integration.integral_sum)
  finally show ?thesis .
qed

lemma abs_bind_le_sum:
  fixes n :: nat
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<bar>spmf (f x) True - spmf (g x) True\<bar> \<le> (\<Sum>i<n. spmf (e i x) True)"
  shows "\<bar>spmf (bind_spmf p f) True - spmf (bind_spmf p g) True\<bar> \<le> (\<Sum>i<n. spmf (bind_spmf p (e i)) True)"
proof -
  have s: "(\<Sum>i<n. spmf (bind_spmf p (e i)) True) = (\<integral>x. (\<Sum>i<n. spmf (e i x) True) \<partial>measure_spmf p)"
    by (simp add: spmf_bind integrable_spmf_fun Bochner_Integration.integral_sum)
  have i: "integrable (measure_spmf p) (\<lambda>x. \<Sum>i<n. spmf (e i x) True)"
    by (intro Bochner_Integration.integrable_sum integrable_spmf_fun)
  have 1: "spmf (bind_spmf p f) True - spmf (bind_spmf p g) True \<le> (\<Sum>i<n. spmf (bind_spmf p (e i)) True)"
  proof -
    have "spmf (bind_spmf p f) True - spmf (bind_spmf p g) True = (\<integral>x. spmf (f x) True - spmf (g x) True \<partial>measure_spmf p)"
      by (simp add: spmf_bind Bochner_Integration.integral_diff integrable_spmf_fun)
    also have "\<dots> \<le> (\<integral>x. (\<Sum>i<n. spmf (e i x) True) \<partial>measure_spmf p)"
    proof (rule integral_mono_AE)
      show "AE x in measure_spmf p. spmf (f x) True - spmf (g x) True \<le> (\<Sum>i<n. spmf (e i x) True)"
        unfolding AE_measure_spmf_iff using assms by (auto simp add: abs_le_iff)
    qed (intro Bochner_Integration.integrable_diff integrable_spmf_fun i)+
    finally show ?thesis by (simp only: s)
  qed
  have 2: "spmf (bind_spmf p g) True - spmf (bind_spmf p f) True \<le> (\<Sum>i<n. spmf (bind_spmf p (e i)) True)"
  proof -
    have "spmf (bind_spmf p g) True - spmf (bind_spmf p f) True = (\<integral>x. spmf (g x) True - spmf (f x) True \<partial>measure_spmf p)"
      by (simp add: spmf_bind Bochner_Integration.integral_diff integrable_spmf_fun)
    also have "\<dots> \<le> (\<integral>x. (\<Sum>i<n. spmf (e i x) True) \<partial>measure_spmf p)"
    proof (rule integral_mono_AE)
      show "AE x in measure_spmf p. spmf (g x) True - spmf (f x) True \<le> (\<Sum>i<n. spmf (e i x) True)"
        unfolding AE_measure_spmf_iff using assms by (auto simp add: abs_le_iff)
    qed (intro Bochner_Integration.integrable_diff integrable_spmf_fun i)+
    finally show ?thesis by (simp only: s)
  qed
  from 1 2 show ?thesis by linarith
qed

lemma keep_proj:
  "bind_spmf (map_spmf (\<lambda>(g, cs, s). (g, cs)) E) (keep (\<lambda>r. P (snd r)))
   = map_spmf (\<lambda>(g, cs, s). (g, cs)) (bind_spmf E (keep (\<lambda>(g, s'). P (fst s'))))"
  by (simp add: bind_map_spmf map_bind_spmf o_def keep_def split_def map_spmf_if cong: if_cong)

section \<open>Queries of the adversary with the hash oracle\<close>

text \<open>A query is a hash point (left) or a query of theory \<open>Secrecy_Adaptive\<close> (right).\<close>

fun is_hsh :: "'x + 'w \<Rightarrow> bool" where
  "is_hsh (Inl x) = True" | "is_hsh (Inr w) = False"

fun is_hder :: "'x + ('k, 'd, 's, 'q) aquery \<Rightarrow> bool" where
  "is_hder (Inl x) = False" | "is_hder (Inr w) = is_der w"

fun is_hpad :: "'x + ('k, 'd, 's, 'q) aquery \<Rightarrow> bool" where
  "is_hpad (Inl x) = False" | "is_hpad (Inr w) = is_pad w"

fun is_opn :: "('k, 'd, 's, 'q) aquery \<Rightarrow> bool" where
  "is_opn (QOpen q) = True" | "is_opn (QPad k d l) = False" | "is_opn (QDer K d) = False"

text \<open>What the bookkeeping beside the hash oracle holds: the seeds learnt from openings, and
  for each honest atom the hash points asked while its seed was not among them. An opening
  answers with a value and the seeds of the atoms it covers; \<open>kupd\<close> records the seeds.\<close>

definition kupd :: "('a \<rightharpoonup> 'sd) \<times> 'hl \<Rightarrow> ('k, 'd, 's, 'q) aquery \<Rightarrow> ('p, 'r, 'x \<times> ('a \<rightharpoonup> 'sd)) aresp \<Rightarrow> ('a \<rightharpoonup> 'sd) \<times> 'hl" where
  "kupd cs w r = (if is_opn w then (case r of ROpen (Some v) \<Rightarrow> (fst cs ++ snd v, snd cs) | _ \<Rightarrow> cs) else cs)"

lemma kupd_snd [simp]: "snd (kupd cs w r) = snd cs"
  by (simp add: kupd_def split: aresp.split option.split)

lemma kupd_dom: "dom (fst cs) \<subseteq> dom (fst (kupd cs w r))"
  by (auto simp add: kupd_def split: aresp.split option.split)

lemma kupd_not_opn [simp]: "\<not> is_opn w \<Longrightarrow> kupd cs w r = cs"
  by (simp add: kupd_def)

section \<open>The game\<close>

locale secrecy_adaptive_hash =
  Q: secrecy_adaptive pt N "pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))" "\<lambda>\<sigma>. (ekf (fst \<sigma>), skf \<sigma>)"
    coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue
    "\<lambda>cu a. fst (rkeys (fst cu) a)"
    "\<lambda>fP cu. header (fst fP, \<lambda>a. if a \<in> rogue then rkeys (fst cu) a else (snd fP a, snd cu a)) (fst cu)"
    digest aead_enc bk_gen valid_msgs kst_gen sdf lkf cov rvf pv pvi sdp lkp rvp
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and d_gen :: "'dd::finite spmf"
    and ekf :: "'dd \<Rightarrow> 'ek"
    and skf :: "'dd \<times> 'z::finite \<Rightarrow> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'ek \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and formula :: "'a formula"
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
  +
  fixes tw :: "'a \<Rightarrow> 'tw::finite"
begin

text \<open>
  \<open>Q\<close> is the key material of theory \<open>Secrecy_Adaptive\<close> for the KEM without labels: key state,
  seeds, initial leak, opening queries, punctured views. Its context type is the adversary's
  context together with the labels, so its header is the header over labelled keys.

  The game below answers an opening with the value of \<open>Q\<close> together with the seed of every
  atom the query covers, and gives stage 0 the seeds of the initial opened set beside the
  initial leak. For a released seed and for a node above the atoms it derives that is what the
  adversary computes anyway; where \<open>Q\<close> counts an atom as covered that the value does not
  derive, the adversary gets more. \<open>P\<close> is \<open>Q\<close> with those answers.
\<close>

definition plk :: "'kst \<Rightarrow> 'lk \<times> ('a \<Rightarrow> ('dd \<times> 'z) option)" where
  "plk k = (lkf k, Q.osd (sdf k))"

definition prv :: "'kst \<Rightarrow> 'q \<Rightarrow> 'x \<times> ('a \<Rightarrow> ('dd \<times> 'z) option)" where
  "prv k q = (rvf k q, (\<lambda>a. if a \<in> cov q then Some (sdf k a) else None))"

definition plkp :: "'a \<Rightarrow> 'pv \<Rightarrow> 'lk \<times> ('a \<Rightarrow> ('dd \<times> 'z) option)" where
  "plkp a p = (lkp a p, Q.osd (sdp a p))"

definition prvp :: "'a \<Rightarrow> 'pv \<Rightarrow> 'q \<Rightarrow> 'x \<times> ('a \<Rightarrow> ('dd \<times> 'z) option)" where
  "prvp a p q = (rvp a p q, (\<lambda>a'. if a' \<in> cov q then Some (sdp a p a') else None))"

lemma dom_prv [simp]: "dom (snd (prv k q)) = cov q"
  by (auto simp add: prv_def split: if_split_asm)

lemma dom_prvp [simp]: "dom (snd (prvp a p q)) = cov q"
  by (auto simp add: prvp_def split: if_split_asm)

sublocale P: secrecy_adaptive pt N "pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))" "\<lambda>\<sigma>. (ekf (fst \<sigma>), skf \<sigma>)"
    coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue
    "\<lambda>cu a. fst (rkeys (fst cu) a)"
    "\<lambda>fP cu. header (fst fP, \<lambda>a. if a \<in> rogue then rkeys (fst cu) a else (snd fP a, snd cu a)) (fst cu)"
    digest aead_enc bk_gen valid_msgs kst_gen sdf plk cov prv pv pvi sdp plkp prvp
proof unfold_locales
  show "sdf k a' = sdp a (pv a k) a'" if "a \<notin> opened" "a' \<noteq> a" for a a' k
    using that by (rule Q.pv_sd)
  show "plk k = plkp a (pv a k)" if "a \<notin> opened" for a k
  proof -
    have "sdf k x = sdp a (pv a k) x" if "x \<in> opened" for x
      by (rule Q.pv_sd[OF \<open>a \<notin> opened\<close>]) (use that \<open>a \<notin> opened\<close> in auto)
    then have "Q.osd (sdf k) = Q.osd (sdp a (pv a k))"
      by (auto simp add: Q.osd_def fun_eq_iff)
    then show ?thesis using Q.pv_lk[OF that, of k] by (simp add: plk_def plkp_def)
  qed
  show "prv k q = prvp a (pv a k) q" if "a \<notin> opened" "a \<notin> cov q" for a q k
  proof -
    have "sdf k a' = sdp a (pv a k) a'" if "a' \<in> cov q" for a'
      by (rule Q.pv_sd) (use that \<open>a \<notin> opened\<close> \<open>a \<notin> cov q\<close> in auto)
    then show ?thesis using Q.pv_rv[OF that, of k] by (auto simp add: prv_def prvp_def fun_eq_iff)
  qed
qed

text \<open>The atoms that are not opened from the start, each once; the hash point of an atom; the
  label of an atom under a hash function.\<close>

definition hs :: "'a list" where "hs = remdups (filter (\<lambda>a. a \<notin> opened) atoms)"

lemma hs_iff: "a \<in> set hs \<longleftrightarrow> a \<in> set atoms \<and> a \<notin> opened" by (auto simp add: hs_def)

lemma distinct_hs: "distinct hs" by (simp add: hs_def)

definition hp :: "('a \<Rightarrow> 'dd \<times> 'z) \<Rightarrow> 'a \<Rightarrow> 'tw \<times> 'dd \<times> 'z" where "hp sd a = (tw a, sd a)"

definition lab :: "('a \<Rightarrow> 'dd \<times> 'z) \<Rightarrow> ('tw \<times> 'dd \<times> 'z \<Rightarrow> 'l) \<Rightarrow> 'a \<Rightarrow> 'l" where
  "lab sd F a = (if a \<in> set atoms then F (hp sd a) else undefined)"

text \<open>The header over labelled keys.\<close>

definition hdrL :: "('a \<Rightarrow> 'ek) \<Rightarrow> 'ctx \<times> ('a \<Rightarrow> 'l) \<Rightarrow> 'hdr" where
  "hdrL Pe cu = header (formula, \<lambda>a. if a \<in> rogue then rkeys (fst cu) a else (Pe a, snd cu a)) (fst cu)"

text \<open>
  The oracle after the challenge: the hash beside the oracle of theory \<open>Secrecy_Adaptive\<close>.
  A hash query at x is answered \<open>ans kn x\<close>, where \<open>kn\<close> holds the seeds learnt from openings;
  in the game \<open>ans kn x = F x\<close>. The state also carries the bookkeeping, which the adversary
  does not see. \<open>rf\<close> makes the oracle refuse openings in some states; in the game it never
  does.
\<close>

definition hlog :: "('a \<rightharpoonup> 'dd \<times> 'z) \<times> ('a \<times> 'tw \<times> 'dd \<times> 'z) set \<Rightarrow> 'tw \<times> 'dd \<times> 'z
    \<Rightarrow> ('a \<rightharpoonup> 'dd \<times> 'z) \<times> ('a \<times> 'tw \<times> 'dd \<times> 'z) set" where
  "hlog cs x = (fst cs, snd cs \<union> (\<lambda>a. (a, x)) ` {a \<in> set hs. a \<notin> dom (fst cs)})"

definition horc where
  "horc rf ans orc1 = (\<lambda>(cs, s) q. case q of
       Inl x \<Rightarrow> return_spmf (Inl (ans (fst cs) x), (hlog cs x, s))
     | Inr w \<Rightarrow> if is_opn w \<and> rf cs then return_spmf (Inr (ROpen None), (cs, s))
               else map_spmf (\<lambda>(r, s'). (Inr r, (kupd cs w r, s'))) (orc1 s w))"

definition hconv where
  "hconv rf ans cs q = (case q of
       Inl x \<Rightarrow> Done (Inl (ans (fst cs) x), hlog cs x)
     | Inr w \<Rightarrow> if is_opn w \<and> rf cs then Done (Inr (ROpen None), cs)
               else Pause w (\<lambda>r. Done (Inr r, kupd cs w r)))"

lemma exec_hconv:
  "exec_gpv orc1 (inline (hconv rf ans) A cs) s
     = map_spmf (\<lambda>(r, cs', s'). ((r, cs'), s')) (exec_gpv (horc rf ans orc1) A (cs, s))"
proof -
  have o: "(\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv orc1 (hconv rf ans s' y) s)) = horc rf ans orc1"
    by (auto simp add: fun_eq_iff horc_def hconv_def map_spmf_conv_bind_spmf split_def split: sum.split)
  show ?thesis unfolding exec_gpv_inline o by (simp add: split_def)
qed

lemma lossless_horc:
  assumes "\<And>s w. lossless_spmf (orc1 s w)"
  shows "lossless_spmf (horc rf ans orc1 s q)"
  using assms by (cases s; cases q) (simp_all add: horc_def)

lemma horc_mono:
  assumes "(r, s') \<in> set_spmf (horc rf ans orc1 s q)"
  shows "snd (fst s) \<subseteq> snd (fst s')" and "dom (fst (fst s)) \<subseteq> dom (fst (fst s'))"
proof -
  obtain cs os where s: "s = (cs, os)" by (cases s)
  have "snd (fst s) \<subseteq> snd (fst s') \<and> dom (fst (fst s)) \<subseteq> dom (fst (fst s'))"
  proof (cases q)
    case (Inl x)
    then show ?thesis using assms by (auto simp add: horc_def s hlog_def)
  next
    case (Inr w)
    show ?thesis
    proof (cases "is_opn w \<and> rf cs")
      case True
      then show ?thesis using assms by (auto simp add: horc_def s Inr)
    next
      case False
      with assms have "\<exists>r0 os'. (r0, os') \<in> set_spmf (orc1 os w) \<and> s' = (kupd cs w r0, os')" by (auto simp add: horc_def s Inr)
      then obtain r0 os' where "(r0, os') \<in> set_spmf (orc1 os w)" "s' = (kupd cs w r0, os')" by blast
      then show ?thesis using kupd_dom[of cs w r0] by (simp add: s)
    qed
  qed
  then show "snd (fst s) \<subseteq> snd (fst s')" and "dom (fst (fst s)) \<subseteq> dom (fst (fst s'))" by simp_all
qed

text \<open>The bookkeeping at the start of stage 1, from the hash points \<open>hl0\<close> that stage 0 asked.\<close>

definition cs0 :: "('tw \<times> 'dd \<times> 'z) set \<Rightarrow> ('a \<rightharpoonup> 'dd \<times> 'z) \<times> ('a \<times> 'tw \<times> 'dd \<times> 'z) set" where
  "cs0 hl0 = (Map.empty, {(a, x). a \<in> set hs \<and> x \<in> hl0})"

text \<open>
  The challenge and stage 1, as in \<open>arunE\<close> of theory \<open>Secrecy_Adaptive\<close> in mode \<open>Real\<close>: the
  sender takes the derivation oracle's value at (K, h) and the pad oracle's values at the
  leaves' points, and stage 1 runs with the ciphertext against \<open>O1\<close> of the oracle of that
  theory. The result is the guess and the bookkeeping. With \<open>tot\<close> an invalid message pair
  ends with the guess False instead of no result.
\<close>

definition hrun1 where
  "hrun1 tot O1 b \<A>1 bk cn Pe sd cu m0 m1 st hl0 t0 K cf prs =
     (if valid_msgs m0 m1 then
        (let hdr = hdrL Pe cu; h = digest hdr; \<rho> = P.rsel Real t0 K h (cf, cn, bk);
             en = P.aenc (fst (snd \<rho>)) Pe; kk = (\<lambda>l. Some (snd (en l)));
             pr = P.pfix Real h kk (fst t0) prs in
         map_spmf (\<lambda>(g, cs, s). (g, cs))
           (exec_gpv (O1 (P.orc Real (sd, h, kk, pr, K, \<rho>)))
              (\<A>1 st (P.act b (snd (snd \<rho>)) hdr (P.awr en (\<lambda>l. Q.FS.dist formula K (fst \<rho>) l + pr l)) m0 m1))
              (cs0 hl0, P.ast0 h t0)))
      else if tot then return_spmf (False, cs0 hl0) else return_pmf None)"

text \<open>Stage 0 with the hash oracle \<open>H0\<close> beside the two oracles and the opening queries inside
  the initial opened set, then the challenge and stage 1. Stage 0 gets the labelled keys
  (encapsulation key and label u of every atom) and the initial leak.\<close>

definition hbody where
  "hbody tot H0 O1 b \<A>0 \<A>1 bk cn Pk u lk sd =
     bind_spmf (exec_gpv (por H0 (P.orc0 sd)) (\<A>0 (\<lambda>a. (Pk a, u a)) lk) ({}, Map.empty, Map.empty)) (\<lambda>z.
     bind_spmf (spmf_of_set UNIV) (\<lambda>K.
     bind_spmf (rcoef formula) (\<lambda>cf.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) (leaf_paths formula)) (\<lambda>prs.
       hrun1 tot O1 b \<A>1 bk cn (Q.ek Pk (fst (fst z), u)) sd (fst (fst z), u)
         (fst (snd (fst z))) (fst (snd (snd (fst z)))) (snd (snd (snd (fst z)))) (fst (snd z)) (snd (snd z)) K cf prs))))"

text \<open>
  The game. The key state and a uniformly random hash function F are drawn; the label of
  every listed atom is F at the atom's point. Stage 0 gets the labelled keys, the initial
  leak with the seeds of the initial opened set, and the oracles: F, the pad and derivation
  oracles, openings inside the initial opened set. It names the context (with the rogue
  keys, which are labelled keys too) and two messages. Stage 1 gets the ciphertext and F, the
  pad and derivation oracles, and the opening oracle, which refuses only what would make the
  opened set satisfy the formula.
\<close>

definition hgame where
  "hgame b \<A>0 \<A>1 =
     bind_spmf bk_gen (\<lambda>bk.
     bind_spmf (sampf (\<lambda>_. coin_gen) (leaf_paths formula)) (\<lambda>cn.
     bind_spmf kst_gen (\<lambda>k.
     bind_spmf (spmf_of_set UNIV) (\<lambda>F.
       map_spmf fst (hbody False (hor F) (horc (\<lambda>_. False) (\<lambda>_. F)) b \<A>0 \<A>1 bk cn (Q.pkf (sdf k)) (lab (sdf k) F) (plk k) (prv k))))))"

definition hadv where
  "hadv \<A>0 \<A>1 = \<bar>spmf (hgame True \<A>0 \<A>1) True - spmf (hgame False \<A>0 \<A>1) True\<bar>"

text \<open>The oracle of the game after the challenge, spelt out: a hash query is answered with F.\<close>

lemma horc_game:
  "horc (\<lambda>_. False) (\<lambda>_. F) orc1 (cs, s) (Inl x) = return_spmf (Inl (F x), (hlog cs x, s))"
  "horc (\<lambda>_. False) (\<lambda>_. F) orc1 (cs, s) (Inr w) = map_spmf (\<lambda>(r, s'). (Inr r, (kupd cs w r, s'))) (orc1 s w)"
  by (simp_all add: horc_def)

subsection \<open>Losslessness and totality\<close>

lemma lossless_orc0: "lossless_spmf (P.orc0 rv s q)"
  by (cases s; cases q) (simp_all add: P.orc0_def lossless_rop Q.lossless_ro split_def)

lemma lossless_stage0:
  assumes "lossless_gpv \<I>_full A"
  shows "lossless_spmf (exec_gpv (por (hor F) (P.orc0 rv)) A s)"
  by (rule lossless_exec_gpv[where \<I>=\<I>_full])
     (simp_all add: assms por_def hor_def lossless_orc0 split: sum.split)

lemma lossless_stage1:
  assumes "lossless_gpv \<I>_full A"
  shows "lossless_spmf (exec_gpv (horc rf ans (P.orc md par)) A s)"
  by (rule lossless_exec_gpv[where \<I>=\<I>_full]) (simp_all add: assms lossless_horc P.lossless_orc)

lemma lossless_hrun1:
  assumes "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
  shows "lossless_spmf (hrun1 True (horc rf ans) b \<A>1 bk cn Pe sd cu m0 m1 st hl0 t0 K cf prs)"
  unfolding hrun1_def Let_def by (simp add: lossless_stage1 assms)

lemma lossless_hbody:
  assumes "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)" "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
  shows "lossless_spmf (hbody True (hor F) (horc rf ans) b \<A>0 \<A>1 bk cn Pk u lk sd)"
  unfolding hbody_def by (simp add: lossless_stage0 lossless_hrun1 assms lossless_rcoef lossless_sampf)

lemma hbody_tot:
  "spmf (map_spmf fst (hbody False H0 O1 b \<A>0 \<A>1 bk cn Pk u lk sd)) True
   = spmf (map_spmf fst (hbody True H0 O1 b \<A>0 \<A>1 bk cn Pk u lk sd)) True"
  unfolding hbody_def hrun1_def map_bind_spmf o_def
  by (intro spmf_bind_cong_True) simp

section \<open>The hash oracle that needs no unopened seed\<close>

text \<open>
  The honest atoms get independent labels y. The hash oracle answers with the label of an
  atom at the atom's point once the atom's seed has been learnt from an opening, and with an
  independent random function everywhere else. It is computed from the adversary's own view.
\<close>

definition hans :: "('a \<Rightarrow> 'l) \<Rightarrow> ('tw \<times> 'dd \<times> 'z \<Rightarrow> 'l) \<Rightarrow> ('a \<rightharpoonup> 'dd \<times> 'z) \<Rightarrow> 'tw \<times> 'dd \<times> 'z \<Rightarrow> 'l" where
  "hans y F kn x = (case filter (\<lambda>a. kn a = Some (snd x) \<and> tw a = fst x) hs of [] \<Rightarrow> F x | a # _ \<Rightarrow> y a)"

definition ulab :: "('a \<Rightarrow> ('dd \<times> 'z) option) \<Rightarrow> ('tw \<times> 'dd \<times> 'z \<Rightarrow> 'l) \<Rightarrow> ('a \<Rightarrow> 'l) \<Rightarrow> 'a \<Rightarrow> 'l" where
  "ulab os F y a = (if a \<in> set hs then y a else if a \<in> set atoms then F (tw a, the (os a)) else undefined)"

text \<open>Bad: the hash was asked at the point of an honest atom whose seed had not been learnt.
  \<open>KI\<close>: every learnt seed is the atom's seed. \<open>Dist\<close>: the honest atoms have distinct points,
  none of them the point of another listed atom.\<close>

definition Bad :: "('a \<Rightarrow> 'tw \<times> 'dd \<times> 'z) \<Rightarrow> ('a \<rightharpoonup> 'dd \<times> 'z) \<times> ('a \<times> 'tw \<times> 'dd \<times> 'z) set \<Rightarrow> bool" where
  "Bad hpk cs \<longleftrightarrow> (\<exists>a\<in>set hs. (a, hpk a) \<in> snd cs)"

definition KI :: "('a \<Rightarrow> 'dd \<times> 'z) \<Rightarrow> ('a \<rightharpoonup> 'dd \<times> 'z) \<times> ('a \<times> 'tw \<times> 'dd \<times> 'z) set \<Rightarrow> bool" where
  "KI sd cs \<longleftrightarrow> (\<forall>a \<sigma>. fst cs a = Some \<sigma> \<longrightarrow> \<sigma> = sd a)"

definition Dist :: "('a \<Rightarrow> 'dd \<times> 'z) \<Rightarrow> bool" where
  "Dist sd \<longleftrightarrow> inj_on (hp sd) (set hs) \<and> (\<forall>a\<in>set hs. \<forall>c\<in>set atoms. c \<notin> set hs \<longrightarrow> hp sd a \<noteq> hp sd c)"

lemma lab_resampled:
  assumes "Dist sd"
  shows "lab sd (updF F (hp sd) y hs) = ulab (Q.osd sd) F y"
proof (rule ext)
  fix a
  show "lab sd (updF F (hp sd) y hs) a = ulab (Q.osd sd) F y a"
  proof (cases "a \<in> set hs")
    case True
    then have "a \<in> set atoms" by (simp add: hs_iff)
    moreover have "updF F (hp sd) y hs (hp sd a) = y a"
      by (rule updF_in) (use assms True in \<open>simp_all add: Dist_def\<close>)
    ultimately show ?thesis using True by (simp add: lab_def ulab_def)
  next
    case False
    show ?thesis
    proof (cases "a \<in> set atoms")
      case True
      then have op: "a \<in> opened" using False by (simp add: hs_iff)
      have "hp sd a \<notin> hp sd ` set hs"
      proof
        assume "hp sd a \<in> hp sd ` set hs"
        then obtain x where x: "x \<in> set hs" "hp sd a = hp sd x" by auto
        from assms x(1) True False have "hp sd x \<noteq> hp sd a" by (simp add: Dist_def)
        with x(2) show False by simp
      qed
      then have "updF F (hp sd) y hs (hp sd a) = F (hp sd a)" by (rule updF_notin)
      then show ?thesis using True False op by (simp add: lab_def ulab_def Q.osd_def hp_def)
    next
      case F2: False
      then show ?thesis using False by (simp add: lab_def ulab_def)
    qed
  qed
qed

lemma hans_updF:
  assumes D: "Dist sd" and K: "KI sd cs" and nb: "\<not> Bad (hp sd) (hlog cs x)"
  shows "hans y F (fst cs) x = updF F (hp sd) y hs x"
proof -
  let ?P = "\<lambda>a. fst cs a = Some (snd x) \<and> tw a = fst x"
  have known: "a \<in> dom (fst cs)" if "a \<in> set hs" "hp sd a = x" for a
  proof (rule ccontr)
    assume "a \<notin> dom (fst cs)"
    with that have "(a, hp sd a) \<in> snd (hlog cs x)" by (auto simp add: hlog_def)
    with that(1) nb show False by (auto simp add: Bad_def)
  qed
  have pt: "hp sd a = x" if "?P a" for a
  proof -
    from that K have "snd x = sd a" unfolding KI_def by blast
    with that show ?thesis by (simp add: hp_def prod_eq_iff)
  qed
  show ?thesis
  proof (cases "x \<in> hp sd ` set hs")
    case True
    then obtain a where a: "a \<in> set hs" "x = hp sd a" by auto
    from known[OF a(1)] a(2) obtain \<sigma> where s: "fst cs a = Some \<sigma>" by auto
    with K have "\<sigma> = sd a" unfolding KI_def by blast
    with s a(2) have Pa: "?P a" by (simp add: hp_def)
    with a(1) have "a \<in> set (filter ?P hs)" by simp
    then obtain a' as where f: "filter ?P hs = a' # as" by (cases "filter ?P hs") auto
    then have "a' \<in> set (filter ?P hs)" by simp
    then have a': "a' \<in> set hs" "?P a'" by simp_all
    from pt[OF a'(2)] a(2) have "hp sd a' = hp sd a" by simp
    with D a'(1) a(1) have "a' = a" by (auto simp add: Dist_def inj_on_def)
    then have "hans y F (fst cs) x = y a" using f by (simp add: hans_def)
    moreover have "updF F (hp sd) y hs (hp sd a) = y a"
      by (rule updF_in) (use D a(1) in \<open>simp_all add: Dist_def\<close>)
    ultimately show ?thesis using a(2) by simp
  next
    case False
    have "filter ?P hs = []"
    proof (rule ccontr)
      assume "filter ?P hs \<noteq> []"
      then obtain a' where "a' \<in> set (filter ?P hs)" by (cases "filter ?P hs") auto
      then have "a' \<in> set hs" "?P a'" by simp_all
      with pt[of a'] False show False by auto
    qed
    then have "hans y F (fst cs) x = F x" by (simp add: hans_def)
    moreover have "updF F (hp sd) y hs x = F x" using False by (rule updF_notin)
    ultimately show ?thesis by simp
  qed
qed

subsection \<open>Stage 1: the game's hash and the simulated hash agree until bad\<close>

lemma horc_Bad:
  assumes "Bad hpk (fst s)" "(r, s') \<in> set_spmf (horc rf ans orc1 s q)"
  shows "Bad hpk (fst s')"
  using assms(1) horc_mono(1)[OF assms(2)] by (auto simp add: Bad_def)

lemma orc_open_resp:
  assumes "(ROpen (Some v), s') \<in> set_spmf (P.orc md (sd, h, kk, pr, K, \<rho>) s w)"
  shows "\<exists>q. w = QOpen q \<and> v = sd q"
  using assms
  by (cases s; cases w) (auto simp add: P.orc_def Let_def split: if_split_asm)

lemma horc_KI:
  assumes K: "KI (sdf k) (fst s)" and r: "(r, s') \<in> set_spmf (horc rf ans (P.orc md (prv k, h, kk, pr, K', \<rho>)) s q)"
  shows "KI (sdf k) (fst s')"
proof -
  obtain cs os where Pair: "s = (cs, os)" by (cases s) auto
  show ?thesis
  proof (cases q)
    case (Inl x)
    then show ?thesis using K r by (auto simp add: horc_def Pair KI_def hlog_def)
  next
    case (Inr w)
    show ?thesis
    proof (cases "is_opn w \<and> rf cs")
      case True
      then show ?thesis using K r by (auto simp add: horc_def Pair Inr)
    next
      case False
      with r obtain r0 os' where o: "(r0, os') \<in> set_spmf (P.orc md (prv k, h, kk, pr, K', \<rho>) os w)"
        and s': "s' = (kupd cs w r0, os')"
        by (auto simp add: horc_def Pair Inr)
      have "KI (sdf k) (kupd cs w r0)"
      proof (cases "\<exists>v. is_opn w \<and> r0 = ROpen (Some v)")
        case True
        then obtain v where v: "is_opn w" "r0 = ROpen (Some v)" by auto
        from orc_open_resp[OF o[unfolded v(2)]] obtain q0 where "v = prv k q0" by auto
        then have "snd v a = Some \<sigma> \<Longrightarrow> \<sigma> = sdf k a" for a \<sigma>
          by (auto simp add: prv_def split: if_split_asm)
        then show ?thesis using K v by (auto simp add: KI_def kupd_def Pair)
      next
        case F2: False
        then have "kupd cs w r0 = cs" by (auto simp add: kupd_def split: aresp.split option.split)
        then show ?thesis using K by (simp add: Pair)
      qed
      then show ?thesis by (simp add: s')
    qed
  qed
qed

lemma horc_step_RI:
  assumes D: "Dist sd" and K: "KI sd (fst s)"
  shows "bind_spmf (horc rf (\<lambda>_. updF F (hp sd) y hs) orc1 s q) (keep (\<lambda>(r, s'). \<not> Bad (hp sd) (fst s')))
       = bind_spmf (horc rf (hans y F) orc1 s q) (keep (\<lambda>(r, s'). \<not> Bad (hp sd) (fst s')))"
proof -
  obtain cs os where Pair: "s = (cs, os)" by (cases s) auto
  show ?thesis
  proof (cases q)
    case (Inl x)
    show ?thesis
    proof (cases "Bad (hp sd) (hlog cs x)")
      case True
      then show ?thesis by (simp add: horc_def Pair Inl keep_def)
    next
      case False
      have "hans y F (fst cs) x = updF F (hp sd) y hs x"
        by (rule hans_updF[OF D _ False]) (use K in \<open>simp add: Pair\<close>)
      then show ?thesis by (simp add: horc_def Pair Inl)
    qed
  next
    case (Inr w)
    then show ?thesis by (simp add: horc_def Pair)
  qed
qed

lemma hrun1_keep:
  assumes D: "Dist (sdf k)"
  shows "bind_spmf (hrun1 True (horc (\<lambda>_. False) (\<lambda>_. updF F (hp (sdf k)) y hs)) b \<A>1 bk cn Pe (prv k) cu m0 m1 st hl0 t0 K cf prs)
           (keep (\<lambda>r. \<not> Bad (hp (sdf k)) (snd r)))
       = bind_spmf (hrun1 True (horc (\<lambda>_. False) (hans y F)) b \<A>1 bk cn Pe (prv k) cu m0 m1 st hl0 t0 K cf prs)
           (keep (\<lambda>r. \<not> Bad (hp (sdf k)) (snd r)))"
proof (cases "valid_msgs m0 m1")
  case False
  then show ?thesis by (simp add: hrun1_def)
next
  case True
  have e: "bind_spmf (exec_gpv (horc (\<lambda>_. False) (\<lambda>_. updF F (hp (sdf k)) y hs) (P.orc Real (prv k, h, kk, pr, K', \<rho>))) A (cs0 hl0, s0))
             (keep (\<lambda>(g, s'). \<not> Bad (hp (sdf k)) (fst s')))
         = bind_spmf (exec_gpv (horc (\<lambda>_. False) (hans y F) (P.orc Real (prv k, h, kk, pr, K', \<rho>))) A (cs0 hl0, s0))
             (keep (\<lambda>(g, s'). \<not> Bad (hp (sdf k)) (fst s')))" for h kk pr K' \<rho> s0 and A :: "(bool, _, _) gpv"
  proof (rule exec_gpv_until_inv[where I="\<lambda>s. KI (sdf k) (fst s)" and bad="\<lambda>s. Bad (hp (sdf k)) (fst s)"])
    show "bind_spmf (horc (\<lambda>_. False) (\<lambda>_. updF F (hp (sdf k)) y hs) (P.orc Real (prv k, h, kk, pr, K', \<rho>)) s x)
            (keep (\<lambda>(y, s'). \<not> Bad (hp (sdf k)) (fst s')))
        = bind_spmf (horc (\<lambda>_. False) (hans y F) (P.orc Real (prv k, h, kk, pr, K', \<rho>)) s x)
            (keep (\<lambda>(y, s'). \<not> Bad (hp (sdf k)) (fst s')))" if "KI (sdf k) (fst s)" for s x
      by (rule horc_step_RI[OF D that])
    show "Bad (hp (sdf k)) (fst s')"
      if "Bad (hp (sdf k)) (fst s)" "(r, s') \<in> set_spmf (horc (\<lambda>_. False) (\<lambda>_. updF F (hp (sdf k)) y hs) (P.orc Real (prv k, h, kk, pr, K', \<rho>)) s x)"
      for s x r s' using that by (rule horc_Bad)
    show "Bad (hp (sdf k)) (fst s')"
      if "Bad (hp (sdf k)) (fst s)" "(r, s') \<in> set_spmf (horc (\<lambda>_. False) (hans y F) (P.orc Real (prv k, h, kk, pr, K', \<rho>)) s x)"
      for s x r s' using that by (rule horc_Bad)
    show "KI (sdf k) (fst s')"
      if "KI (sdf k) (fst s)" "(r, s') \<in> set_spmf (horc (\<lambda>_. False) (hans y F) (P.orc Real (prv k, h, kk, pr, K', \<rho>)) s x)"
      for s x r s' using that by (rule horc_KI)
    show "KI (sdf k) (fst (cs0 hl0, s0))" by (simp add: KI_def cs0_def)
  qed
  show ?thesis unfolding hrun1_def Let_def
    by (simp only: True if_True keep_proj[where P="\<lambda>cs. \<not> Bad (hp (sdf k)) cs"] e)
qed

lemma cs0_Bad:
  assumes "hit (hpk ` set hs) (hl0, t0)"
  shows "Bad hpk (cs0 hl0)"
  using assms by (auto simp add: hit_def Bad_def cs0_def)

lemma hrun1_bad_none:
  assumes "Bad hpk (cs0 hl0)"
  shows "bind_spmf (hrun1 True (horc rf ans) b \<A>1 bk cn Pe sd cu m0 m1 st hl0 t0 K cf prs) (keep (\<lambda>r. \<not> Bad hpk (snd r)))
       = return_pmf None"
proof (cases "valid_msgs m0 m1")
  case False
  then show ?thesis using assms by (simp add: hrun1_def keep_def)
next
  case True
  have e: "bind_spmf (exec_gpv (horc rf ans orc1) A (cs0 hl0, s0)) (keep (\<lambda>(g, s'). \<not> Bad hpk (fst s'))) = return_pmf None"
    for orc1 s0 and A :: "(bool, _, _) gpv"
    by (rule exec_gpv_bad_none[where bad="\<lambda>s. Bad hpk (fst s)"]) (auto intro: horc_Bad assms)
  show ?thesis unfolding hrun1_def Let_def
    by (simp only: True if_True keep_proj[where P="\<lambda>cs. \<not> Bad hpk cs"] e) simp
qed

subsection \<open>Both stages\<close>

lemma hbody_keep:
  assumes D: "Dist (sdf k)"
  shows "bind_spmf (hbody True (hor (updF F (hp (sdf k)) y hs)) (horc (\<lambda>_. False) (\<lambda>_. updF F (hp (sdf k)) y hs)) b \<A>0 \<A>1 bk cn Pk u lk (prv k))
           (keep (\<lambda>r. \<not> Bad (hp (sdf k)) (snd r)))
       = bind_spmf (hbody True (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn Pk u lk (prv k))
           (keep (\<lambda>r. \<not> Bad (hp (sdf k)) (snd r)))"
proof -
  let ?F' = "updF F (hp (sdf k)) y hs"
  let ?HS = "hp (sdf k) ` set hs"
  let ?g = "keep (\<lambda>r :: bool \<times> _. \<not> Bad (hp (sdf k)) (snd r))"
  define A where "A = \<A>0 (\<lambda>a. (Pk a, u a)) lk"
  define T where "T O1 z = bind_spmf (spmf_of_set UNIV) (\<lambda>K.
     bind_spmf (rcoef formula) (\<lambda>cf.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) (leaf_paths formula)) (\<lambda>prs.
       hrun1 True O1 b \<A>1 bk cn (Q.ek Pk (fst (fst z), u)) (prv k) (fst (fst z), u)
         (fst (snd (fst z))) (fst (snd (snd (fst z)))) (snd (snd (snd (fst z)))) (fst (snd z)) (snd (snd z)) K cf prs)))"
    for O1 z
  let ?E = "\<lambda>H. exec_gpv (por H (P.orc0 (prv k))) A ({}, Map.empty, Map.empty)"
  have hb: "hbody True H O1 b \<A>0 \<A>1 bk cn Pk u lk (prv k) = bind_spmf (?E H) (T O1)" for H O1
    by (simp add: hbody_def T_def[abs_def] A_def)
  have t2: "bind_spmf (T (horc (\<lambda>_. False) (\<lambda>_. ?F')) z) ?g = bind_spmf (T (horc (\<lambda>_. False) (hans y F)) z) ?g" for z
    unfolding T_def bind_spmf_assoc by (intro bind_spmf_cong refl hrun1_keep[OF D])
  have t1: "bind_spmf (T (horc (\<lambda>_. False) (hans y F)) z) ?g = return_pmf None" if "hit ?HS (snd z)" for z
  proof -
    have "Bad (hp (sdf k)) (cs0 (fst (snd z)))" by (rule cs0_Bad[where ?t0.0="snd (snd z)"]) (use that in simp)
    then show ?thesis unfolding T_def bind_spmf_assoc by (simp add: hrun1_bad_none)
  qed
  have stop: "bind_spmf (?E (hor G)) (\<lambda>z. bind_spmf (T (horc (\<lambda>_. False) (hans y F)) z) ?g)
      = bind_spmf (exec_gpv (por (hor_stop ?HS G) (P.orc0 (prv k))) A ({}, Map.empty, Map.empty))
          (\<lambda>z. bind_spmf (T (horc (\<lambda>_. False) (hans y F)) z) ?g)" for G
  proof -
    have "bind_spmf (?E (hor G)) (\<lambda>z. bind_spmf (T (horc (\<lambda>_. False) (hans y F)) z) ?g)
        = bind_spmf (?E (hor G)) (\<lambda>z. bind_spmf (keep (\<lambda>(a, s'). \<not> hit ?HS s') z) (\<lambda>z. bind_spmf (T (horc (\<lambda>_. False) (hans y F)) z) ?g))"
      by (rule bind_spmf_cong[OF refl]) (simp add: keep_def split_def t1)
    also have "\<dots> = bind_spmf (bind_spmf (?E (hor G)) (keep (\<lambda>(a, s'). \<not> hit ?HS s'))) (\<lambda>z. bind_spmf (T (horc (\<lambda>_. False) (hans y F)) z) ?g)"
      by (simp add: bind_spmf_assoc)
    also have "bind_spmf (?E (hor G)) (keep (\<lambda>(a, s'). \<not> hit ?HS s')) = exec_gpv (por (hor_stop ?HS G) (P.orc0 (prv k))) A ({}, Map.empty, Map.empty)"
      by (rule exec_hor_stop[symmetric]) simp
    finally show ?thesis .
  qed
  have hc: "hor_stop ?HS ?F' = hor_stop ?HS F"
    by (rule hor_stop_cong) (rule updF_notin)
  have "bind_spmf (hbody True (hor ?F') (horc (\<lambda>_. False) (\<lambda>_. ?F')) b \<A>0 \<A>1 bk cn Pk u lk (prv k)) ?g
      = bind_spmf (?E (hor ?F')) (\<lambda>z. bind_spmf (T (horc (\<lambda>_. False) (hans y F)) z) ?g)"
    by (simp add: hb bind_spmf_assoc t2)
  also have "\<dots> = bind_spmf (?E (hor F)) (\<lambda>z. bind_spmf (T (horc (\<lambda>_. False) (hans y F)) z) ?g)"
    unfolding stop hc ..
  also have "\<dots> = bind_spmf (hbody True (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn Pk u lk (prv k)) ?g"
    by (simp add: hb bind_spmf_assoc)
  finally show ?thesis .
qed

text \<open>For a key state with distinct points: the game with the hash function resampled at the
  honest atoms' points and the run with the simulated hash differ, on the guess, by at most
  the probability that the latter is bad.\<close>

lemma hop_fixed:
  assumes l0: "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and D: "Dist (sdf k)"
  shows "\<bar>spmf (map_spmf fst (hbody False (hor (updF F (hp (sdf k)) y hs)) (horc (\<lambda>_. False) (\<lambda>_. updF F (hp (sdf k)) y hs)) b \<A>0 \<A>1 bk cn Pk u lk (prv k))) True
          - spmf (map_spmf fst (hbody False (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn Pk u lk (prv k))) True\<bar>
       \<le> spmf (map_spmf (\<lambda>r. Bad (hp (sdf k)) (snd r)) (hbody True (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn Pk u lk (prv k))) True"
proof -
  let ?p = "hbody True (hor (updF F (hp (sdf k)) y hs)) (horc (\<lambda>_. False) (\<lambda>_. updF F (hp (sdf k)) y hs)) b \<A>0 \<A>1 bk cn Pk u lk (prv k)"
  let ?q = "hbody True (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn Pk u lk (prv k)"
  have "\<bar>spmf (map_spmf fst ?p) True - spmf (map_spmf fst ?q) True\<bar>
      \<le> spmf (map_spmf (\<lambda>r. \<not> \<not> Bad (hp (sdf k)) (snd r)) ?q) True"
    by (rule until_bad[OF hbody_keep[OF D]]) (rule lossless_hbody[OF l0 l1])+
  then show ?thesis by (simp add: hbody_tot)
qed

section \<open>One honest atom's point\<close>

text \<open>
  The event for atom a and a point x: x is among the hash points asked while the seed of a
  had not been learnt. With an oracle that refuses every opening once the event has
  happened, the event implies that the seed of a is never learnt; and the refusal changes
  nothing before the event.
\<close>

lemma exec_rf_eq:
  fixes A :: "(bool, _, _) gpv"
  assumes lA: "lossless_gpv \<I>_full A" and lo: "\<And>s w. lossless_spmf (orc1 s w)"
  shows "spmf (map_spmf (\<lambda>r. (a, x) \<in> snd (fst (snd r))) (exec_gpv (horc (\<lambda>_. False) ans orc1) A s0)) True
       = spmf (map_spmf (\<lambda>r. (a, x) \<in> snd (fst (snd r))) (exec_gpv (horc (\<lambda>cs. (a, x) \<in> snd cs) ans orc1) A s0)) True"
proof (rule bad_prob_eq[where bad="\<lambda>s. (a, x) \<in> snd (fst s)"])
  show "bind_spmf (exec_gpv (horc (\<lambda>_. False) ans orc1) A s0) (keep (\<lambda>(g, s'). (a, x) \<notin> snd (fst s')))
      = bind_spmf (exec_gpv (horc (\<lambda>cs. (a, x) \<in> snd cs) ans orc1) A s0) (keep (\<lambda>(g, s'). (a, x) \<notin> snd (fst s')))"
  proof (rule exec_gpv_until_inv[where I="\<lambda>_. True" and bad="\<lambda>s. (a, x) \<in> snd (fst s)"])
    show "bind_spmf (horc (\<lambda>_. False) ans orc1 s q) (keep (\<lambda>(y, s'). (a, x) \<notin> snd (fst s')))
        = bind_spmf (horc (\<lambda>cs. (a, x) \<in> snd cs) ans orc1 s q) (keep (\<lambda>(y, s'). (a, x) \<notin> snd (fst s')))"
      if "(a, x) \<notin> snd (fst s)" for s q
    proof -
      have "horc (\<lambda>_. False) ans orc1 s q = horc (\<lambda>cs. (a, x) \<in> snd cs) ans orc1 s q"
        using that by (cases s; cases q) (simp_all add: horc_def)
      then show ?thesis by simp
    qed
    show "(a, x) \<in> snd (fst s')" if "(a, x) \<in> snd (fst s)" "(r, s') \<in> set_spmf (horc rf ans orc1 s q)" for s q r s' rf
      using that(1) horc_mono(1)[OF that(2)] by auto
    then show "(a, x) \<in> snd (fst s')" if "(a, x) \<in> snd (fst s)" "(r, s') \<in> set_spmf (horc (\<lambda>cs. (a, x) \<in> snd cs) ans orc1 s q)" for s q r s'
      using that by blast
  qed simp_all
  show "lossless_spmf (exec_gpv (horc (\<lambda>_. False) ans orc1) A s0)"
    by (rule lossless_exec_gpv[where \<I>=\<I>_full]) (simp_all add: lA lossless_horc lo)
  show "lossless_spmf (exec_gpv (horc (\<lambda>cs. (a, x) \<in> snd cs) ans orc1) A s0)"
    by (rule lossless_exec_gpv[where \<I>=\<I>_full]) (simp_all add: lA lossless_horc lo)
qed

lemma orc_sd_cong:
  assumes "\<And>q. w = QOpen q \<Longrightarrow> sd' q = sd q"
  shows "P.orc md (sd', h, kk, pr, K, \<rho>) s w = P.orc md (sd, h, kk, pr, K, \<rho>) s w"
  using assms by (cases s; cases w) (simp_all add: P.orc_def)

lemma horc_seed_until:
  assumes na: "a \<notin> dom (fst (fst s))"
    and rv: "\<And>q. a \<notin> cov q \<Longrightarrow> sd' q = sd q"
    and d: "\<And>q. dom (snd (sd q)) = cov q" and d': "\<And>q. dom (snd (sd' q)) = cov q"
  shows "bind_spmf (horc rf ans (P.orc md (sd, h, kk, pr, K, \<rho>)) s q) (keep (\<lambda>(y, s'). a \<notin> dom (fst (fst s'))))
       = bind_spmf (horc rf ans (P.orc md (sd', h, kk, pr, K, \<rho>)) s q) (keep (\<lambda>(y, s'). a \<notin> dom (fst (fst s'))))"
proof -
  obtain cs os where Pair: "s = (cs, os)" by (cases s) auto
  show ?thesis
  proof (cases q)
    case (Inl x)
    then show ?thesis by (simp add: horc_def Pair)
  next
    case (Inr w)
    show ?thesis
    proof (cases "\<exists>q0. w = QOpen q0 \<and> a \<in> cov q0")
      case False
      have "P.orc md (sd', h, kk, pr, K, \<rho>) os w = P.orc md (sd, h, kk, pr, K, \<rho>) os w"
        by (rule orc_sd_cong) (use False rv in auto)
      then show ?thesis by (simp add: horc_def Pair Inr)
    next
      case True
      then obtain q0 where w: "w = QOpen q0" and a: "a \<in> cov q0" by auto
      obtain ptab dtab S fl nm where os: "os = (ptab, dtab, S, fl, nm)" by (cases os) auto
      have k: "a \<in> dom (fst (kupd cs (QOpen q0) (ROpen (Some (sd q0)))))" "a \<in> dom (fst (kupd cs (QOpen q0) (ROpen (Some (sd' q0)))))"
        using a d[of q0] d'[of q0] by (auto simp add: kupd_def)
      show ?thesis using k
        by (auto simp add: horc_def Pair Inr w os P.orc_def keep_def)
    qed
  qed
qed

lemma horc_flag_inv:
  assumes i: "(a, x) \<in> snd (fst s) \<longrightarrow> a \<notin> dom (fst (fst s))"
    and r: "(r, s') \<in> set_spmf (horc (\<lambda>cs. (a, x) \<in> snd cs) ans orc1 s q)"
  shows "(a, x) \<in> snd (fst s') \<longrightarrow> a \<notin> dom (fst (fst s'))"
proof -
  obtain cs os where Pair: "s = (cs, os)" by (cases s) auto
  show ?thesis
  proof (cases q)
    case (Inl x')
    then show ?thesis using i r by (auto simp add: horc_def Pair hlog_def)
  next
    case (Inr w)
    show ?thesis
    proof (cases "is_opn w")
      case True
      then show ?thesis using i r by (auto simp add: horc_def Pair Inr split: if_split_asm)
    next
      case False
      then show ?thesis using i r by (auto simp add: horc_def Pair Inr)
    qed
  qed
qed

text \<open>The event for atom a does not become less likely when the answers to the openings that
  cover a are replaced.\<close>

lemma exec_leaf:
  fixes A :: "(bool, _, _) gpv"
  assumes lA: "lossless_gpv \<I>_full A"
    and rv: "\<And>q. a \<notin> cov q \<Longrightarrow> sd' q = sd q"
    and d: "\<And>q. dom (snd (sd q)) = cov q" and d': "\<And>q. dom (snd (sd' q)) = cov q"
    and na: "a \<notin> dom (fst cs)"
  shows "spmf (map_spmf (\<lambda>r. (a, x) \<in> snd (fst (snd r))) (exec_gpv (horc (\<lambda>_. False) ans (P.orc md (sd, h, kk, pr, K, \<rho>))) A (cs, s))) True
       \<le> spmf (map_spmf (\<lambda>r. (a, x) \<in> snd (fst (snd r))) (exec_gpv (horc (\<lambda>_. False) ans (P.orc md (sd', h, kk, pr, K, \<rho>))) A (cs, s))) True"
proof -
  let ?rf = "\<lambda>cs :: ('a \<rightharpoonup> 'dd \<times> 'z) \<times> ('a \<times> 'tw \<times> 'dd \<times> 'z) set. (a, x) \<in> snd cs"
  define p where "p = exec_gpv (horc ?rf ans (P.orc md (sd, h, kk, pr, K, \<rho>))) A (cs, s)"
  define q where "q = exec_gpv (horc ?rf ans (P.orc md (sd', h, kk, pr, K, \<rho>))) A (cs, s)"
  let ?E = "\<lambda>r :: bool \<times> (('a \<rightharpoonup> 'dd \<times> 'z) \<times> ('a \<times> 'tw \<times> 'dd \<times> 'z) set) \<times> _. (a, x) \<in> snd (fst (snd r))"
  let ?G = "\<lambda>(g :: bool, s' :: (('a \<rightharpoonup> 'dd \<times> 'z) \<times> ('a \<times> 'tw \<times> 'dd \<times> 'z) set) \<times> _). a \<notin> dom (fst (fst s'))"
  have eq: "bind_spmf p (keep (\<lambda>(g, s'). \<not> a \<in> dom (fst (fst s')))) = bind_spmf q (keep (\<lambda>(g, s'). \<not> a \<in> dom (fst (fst s'))))"
    unfolding p_def q_def
  proof (rule exec_gpv_until[where bad="\<lambda>s. a \<in> dom (fst (fst s))"])
    show "horc ?rf ans (P.orc md (sd, h, kk, pr, K, \<rho>)) s x \<bind> keep (\<lambda>(y, s'). \<not> a \<in> dom (fst (fst s')))
        = horc ?rf ans (P.orc md (sd', h, kk, pr, K, \<rho>)) s x \<bind> keep (\<lambda>(y, s'). \<not> a \<in> dom (fst (fst s')))"
      if "\<not> a \<in> dom (fst (fst s))" for s x
      using horc_seed_until[OF that rv d d'] by simp
    show "a \<in> dom (fst (fst s'))" if "a \<in> dom (fst (fst s))" "(y, s') \<in> set_spmf (horc ?rf ans (P.orc md (sd, h, kk, pr, K, \<rho>)) s x)" for s x y s'
      using that(1) horc_mono(2)[OF that(2)] by auto
    show "a \<in> dom (fst (fst s'))" if "a \<in> dom (fst (fst s))" "(y, s') \<in> set_spmf (horc ?rf ans (P.orc md (sd', h, kk, pr, K, \<rho>)) s x)" for s x y s'
      using that(1) horc_mono(2)[OF that(2)] by auto
    show "\<not> a \<in> dom (fst (fst (cs, s)))" using na by simp
  qed
  have inv: "?E r \<longrightarrow> ?G r" if "r \<in> set_spmf p" for r
  proof -
    interpret ci: callee_invariant_on "horc ?rf ans (P.orc md (sd, h, kk, pr, K, \<rho>))"
      "\<lambda>s. (a, x) \<in> snd (fst s) \<longrightarrow> a \<notin> dom (fst (fst s))" \<I>_full
      by unfold_locales (use horc_flag_inv in blast, simp)
    from that have "(fst r, snd r) \<in> set_spmf (exec_gpv (horc ?rf ans (P.orc md (sd, h, kk, pr, K, \<rho>))) A (cs, s))"
      by (simp add: p_def)
    then have "(a, x) \<in> snd (fst (snd r)) \<longrightarrow> a \<notin> dom (fst (fst (snd r)))"
      by (rule ci.exec_gpv_invariant) (simp_all add: na)
    then show ?thesis by (simp add: split_def)
  qed
  have "spmf (map_spmf ?E p) True = spmf (map_spmf (\<lambda>r. ?E r \<and> ?G r) p) True"
    by (rule arg_cong[where f="\<lambda>p. spmf p True"], rule map_spmf_cong[OF refl]) (use inv in blast)
  also have "\<dots> = spmf (map_spmf ?E (bind_spmf p (keep ?G))) True" by (rule Q.spmf_conj_keep)
  also have "\<dots> = spmf (map_spmf ?E (bind_spmf q (keep ?G))) True" using eq by simp
  also have "\<dots> = spmf (map_spmf (\<lambda>r. ?E r \<and> ?G r) q) True" by (rule Q.spmf_conj_keep[symmetric])
  also have "\<dots> \<le> spmf (map_spmf ?E q) True" by (rule spmf_map_pred_mono) simp
  finally have m: "spmf (map_spmf ?E p) True \<le> spmf (map_spmf ?E q) True" .
  have 1: "spmf (map_spmf ?E (exec_gpv (horc (\<lambda>_. False) ans (P.orc md (sd, h, kk, pr, K, \<rho>))) A (cs, s))) True = spmf (map_spmf ?E p) True"
    unfolding p_def by (rule exec_rf_eq[OF lA]) (rule P.lossless_orc)
  have 2: "spmf (map_spmf ?E (exec_gpv (horc (\<lambda>_. False) ans (P.orc md (sd', h, kk, pr, K, \<rho>))) A (cs, s))) True = spmf (map_spmf ?E q) True"
    unfolding q_def by (rule exec_rf_eq[OF lA]) (rule P.lossless_orc)
  show ?thesis unfolding 1 2 by (rule m)
qed

lemma hrun1_leaf:
  assumes l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and rv: "\<And>q. a \<notin> cov q \<Longrightarrow> sd' q = sd q"
    and d: "\<And>q. dom (snd (sd q)) = cov q" and d': "\<And>q. dom (snd (sd' q)) = cov q"
  shows "spmf (map_spmf (\<lambda>r. (a, x) \<in> snd (snd r)) (hrun1 True (horc (\<lambda>_. False) ans) b \<A>1 bk cn Pe sd cu m0 m1 st hl0 t0 K cf prs)) True
       \<le> spmf (map_spmf (\<lambda>r. (a, x) \<in> snd (snd r)) (hrun1 True (horc (\<lambda>_. False) ans) b \<A>1 bk cn Pe sd' cu m0 m1 st hl0 t0 K cf prs)) True"
proof (cases "valid_msgs m0 m1")
  case False
  then show ?thesis by (simp add: hrun1_def)
next
  case True
  have na: "a \<notin> dom (fst (cs0 hl0))" by (simp add: cs0_def)
  show ?thesis using True unfolding hrun1_def Let_def
    by (simp add: spmf.map_comp o_def split_def exec_leaf[OF l1 rv d d' na])
qed

lemma hbody_leaf:
  assumes l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)" and ao: "a \<notin> opened"
    and rv: "\<And>q. a \<notin> cov q \<Longrightarrow> sd' q = sd q"
    and d: "\<And>q. dom (snd (sd q)) = cov q" and d': "\<And>q. dom (snd (sd' q)) = cov q"
  shows "spmf (map_spmf (\<lambda>r. (a, x) \<in> snd (snd r)) (hbody True H0 (horc (\<lambda>_. False) ans) b \<A>0 \<A>1 bk cn Pk u lk sd)) True
       \<le> spmf (map_spmf (\<lambda>r. (a, x) \<in> snd (snd r)) (hbody True H0 (horc (\<lambda>_. False) ans) b \<A>0 \<A>1 bk cn Pk u lk sd')) True"
proof -
  have o0: "P.orc0 sd' = P.orc0 sd"
    by (rule P.orc0_cong, rule rv) (use ao in auto)
  show ?thesis unfolding hbody_def o0 map_bind_spmf o_def
    by (intro spmf_bind_mono hrun1_leaf[OF l1 rv d d'])
qed

section \<open>Counting hash queries\<close>

lemma stage0_count:
  assumes run: "(z, t) \<in> set_spmf (exec_gpv (por (hor F) orc0') A s0)"
    and h: "interaction_bounded_by' is_hsh A qh" and f0: "finite (fst s0)"
  shows "finite (fst t) \<and> card (fst t) \<le> qh + card (fst s0)"
proof -
  interpret ci: callee_invariant_on "por (hor F) orc0'" "\<lambda>s. finite (fst s)" \<I>_full
    by unfold_locales (auto simp add: por_def hor_def split: sum.split_asm)
  have fin: "finite (fst t)" using ci.exec_gpv_invariant[OF run] f0 by simp
  have "card (fst t) \<le> qh + card (fst s0)"
  proof (rule ci.interaction_bounded_by'_exec_gpv_count[OF h run, where count="\<lambda>s. card (fst s)"], goal_cases)
    case (1 s x y s')
    then show ?case by (cases x) (auto simp add: por_def hor_def card_insert_if)
  next
    case (2 s x y s')
    then show ?case by (cases x) (auto simp add: por_def hor_def)
  qed (simp_all add: f0)
  with fin show ?thesis by simp
qed

lemma horc_slice:
  assumes "(r, s') \<in> set_spmf (horc rf ans orc1 s q)"
  shows "{x. (a, x) \<in> snd (fst s')} \<subseteq> (case q of Inl x \<Rightarrow> insert x {x. (a, x) \<in> snd (fst s)} | Inr w \<Rightarrow> {x. (a, x) \<in> snd (fst s)})"
  using assms by (cases s; cases q) (auto simp add: horc_def hlog_def split: if_split_asm)

lemma stage1_count:
  assumes run: "(g, t) \<in> set_spmf (exec_gpv (horc rf ans orc1) A s0)"
    and h: "interaction_bounded_by' is_hsh A qh"
    and fin: "finite {x. (a, x) \<in> snd (fst s0)}"
  shows "finite {x. (a, x) \<in> snd (fst t)} \<and> card {x. (a, x) \<in> snd (fst t)} \<le> qh + card {x. (a, x) \<in> snd (fst s0)}"
proof -
  let ?sl = "\<lambda>s :: (('a \<rightharpoonup> 'dd \<times> 'z) \<times> ('a \<times> 'tw \<times> 'dd \<times> 'z) set) \<times> _. {x. (a, x) \<in> snd (fst s)}"
  have step: "finite (?sl s') \<and> card (?sl s') \<le> (if is_hsh q then Suc (card (?sl s)) else card (?sl s))"
    if "(r, s') \<in> set_spmf (horc rf ans orc1 s q)" "finite (?sl s)" for r s' s q
  proof (cases q)
    case (Inl x)
    from horc_slice[OF that(1), of a] have sub: "?sl s' \<subseteq> insert x (?sl s)" by (simp add: Inl)
    have f: "finite (insert x (?sl s))" using that(2) by simp
    have "card (?sl s') \<le> card (insert x (?sl s))" by (rule card_mono[OF f sub])
    also have "\<dots> \<le> Suc (card (?sl s))" using that(2) by (simp add: card_insert_if)
    finally show ?thesis using finite_subset[OF sub f] by (simp add: Inl)
  next
    case (Inr w)
    from horc_slice[OF that(1), of a] have sub: "?sl s' \<subseteq> ?sl s" by (simp add: Inr)
    show ?thesis using card_mono[OF that(2) sub] finite_subset[OF sub that(2)] by (simp add: Inr)
  qed
  interpret ci: callee_invariant_on "horc rf ans orc1" "\<lambda>s. finite (?sl s)" \<I>_full
  proof (unfold_locales, goal_cases)
    case (1 s x y s')
    then show ?case using step[of y s' s x] by simp
  next
    case 2
    show ?case by simp
  qed
  have f: "finite (?sl t)" using ci.exec_gpv_invariant[OF run] fin by simp
  have "card (?sl t) \<le> qh + card (?sl s0)"
  proof (rule ci.interaction_bounded_by'_exec_gpv_count[OF h run, where count="\<lambda>s. card (?sl s)"], goal_cases)
    case (1 s x y s')
    then show ?case using step[of y s' s x] by simp
  next
    case (2 s x y s')
    then show ?case using step[of y s' s x] by simp
  qed (simp_all add: fin)
  with f show ?thesis by simp
qed

lemma hrun1_count:
  assumes r: "r \<in> set_spmf (hrun1 True (horc rf ans) b \<A>1 bk cn Pe sd cu m0 m1 st hl0 t0 K cf prs)"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
    and f: "finite hl0"
  shows "finite {x. (a, x) \<in> snd (snd r)} \<and> card {x. (a, x) \<in> snd (snd r)} \<le> qh1 + card hl0"
proof -
  have sub0: "{x. (a, x) \<in> snd (cs0 hl0)} \<subseteq> hl0" by (auto simp add: cs0_def)
  have f0: "finite {x. (a, x) \<in> snd (cs0 hl0)}" by (rule finite_subset[OF sub0 f])
  have k0: "card {x. (a, x) \<in> snd (cs0 hl0)} \<le> card hl0" by (rule card_mono[OF f sub0])
  have gen: "finite {x. (a, x) \<in> snd (snd r)} \<and> card {x. (a, x) \<in> snd (snd r)} \<le> qh1 + card hl0"
    if "r \<in> set_spmf (map_spmf (\<lambda>(g, cs, s). (g, cs)) (exec_gpv (horc rf ans orc1) A (cs0 hl0, s0)))"
      "interaction_bounded_by' is_hsh A qh1" for orc1 s0 and A :: "(bool, _, _) gpv"
  proof -
    from that(1) obtain x where x: "x \<in> set_spmf (exec_gpv (horc rf ans orc1) A (cs0 hl0, s0))" and rr: "r = (fst x, fst (snd x))"
      by (auto simp add: split_def)
    from x have "(fst x, snd x) \<in> set_spmf (exec_gpv (horc rf ans orc1) A (cs0 hl0, s0))" by simp
    from stage1_count[OF this that(2), of a] f0 k0 show ?thesis by (simp add: rr)
  qed
  show ?thesis
  proof (cases "valid_msgs m0 m1")
    case False
    with r have "r = (False, cs0 hl0)" by (simp add: hrun1_def)
    then show ?thesis using f0 k0 by simp
  next
    case True
    show ?thesis using r unfolding hrun1_def Let_def
      by (simp only: True if_True) (erule gen, rule h1)
  qed
qed

lemma hbody_count:
  assumes r: "r \<in> set_spmf (hbody True (hor F) (horc rf ans) b \<A>0 \<A>1 bk cn Pk u lk sd)"
    and h0: "\<And>P os. interaction_bounded_by' is_hsh (\<A>0 P os) qh0"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
  shows "finite {x. (a, x) \<in> snd (snd r)} \<and> card {x. (a, x) \<in> snd (snd r)} \<le> qh0 + qh1"
proof -
  from r obtain z K cf prs where z: "z \<in> set_spmf (exec_gpv (por (hor F) (P.orc0 sd)) (\<A>0 (\<lambda>a. (Pk a, u a)) lk) ({}, Map.empty, Map.empty))"
    and r1: "r \<in> set_spmf (hrun1 True (horc rf ans) b \<A>1 bk cn (Q.ek Pk (fst (fst z), u)) sd (fst (fst z), u)
         (fst (snd (fst z))) (fst (snd (snd (fst z)))) (snd (snd (snd (fst z)))) (fst (snd z)) (snd (snd z)) K cf prs)"
    by (auto simp add: hbody_def)
  from z have "(fst z, snd z) \<in> set_spmf (exec_gpv (por (hor F) (P.orc0 sd)) (\<A>0 (\<lambda>a. (Pk a, u a)) lk) ({}, Map.empty, Map.empty))" by simp
  from stage0_count[OF this h0] have c0: "finite (fst (snd z))" "card (fst (snd z)) \<le> qh0" by simp_all
  from hrun1_count[OF r1 h1 c0(1), of a] c0(2) show ?thesis by simp
qed

section \<open>The run on a punctured view\<close>

text \<open>
  \<open>DH a b \<A>0 \<A>1 p \<sigma>\<close>: the experiment behind the term of atom a, as a function of a punctured
  view p of a and a seed \<open>\<sigma>\<close> for a. It outputs True if the point of a is the point of another
  listed atom; otherwise it runs the game with the simulated hash, every seed but that of a
  computed from p, the key of a generated from \<open>\<sigma>\<close>, and reports whether the hash was asked
  at the point of a while its seed had not been learnt.
\<close>

definition Coll :: "'a \<Rightarrow> ('a \<Rightarrow> 'dd \<times> 'z) \<Rightarrow> bool" where
  "Coll a sd \<longleftrightarrow> (\<exists>c\<in>set atoms. c \<noteq> a \<and> hp sd c = hp sd a)"

definition hcoll :: "'a \<Rightarrow> 'pv \<Rightarrow> 'dd \<times> 'z \<Rightarrow> bool" where
  "hcoll a p \<sigma> \<longleftrightarrow> (\<exists>c\<in>set atoms. c \<noteq> a \<and> (tw c, sdp a p c) = (tw a, \<sigma>))"

definition DH where
  "DH a b \<A>0 \<A>1 p \<sigma> = (if hcoll a p \<sigma> then return_spmf True else
     bind_spmf bk_gen (\<lambda>bk.
     bind_spmf (sampf (\<lambda>_. coin_gen) (leaf_paths formula)) (\<lambda>cn.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hs) (\<lambda>y.
     bind_spmf (spmf_of_set UNIV) (\<lambda>F.
       map_spmf (\<lambda>r. (a, (tw a, \<sigma>)) \<in> snd (snd r))
         (hbody True (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn ((Q.pkf (sdp a p))(a := ekf (fst \<sigma>)))
            (ulab (Q.osd (sdp a p)) F y) (plkp a p) (prvp a p)))))))"

definition CE where
  "CE a b \<A>0 \<A>1 bk cn k = (if Coll a (sdf k) then return_spmf True else
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hs) (\<lambda>y.
     bind_spmf (spmf_of_set UNIV) (\<lambda>F.
       map_spmf (\<lambda>r. (a, hp (sdf k) a) \<in> snd (snd r))
         (hbody True (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn (Q.pkf (sdf k))
            (ulab (Q.osd (sdf k)) F y) (plk k) (prv k)))))"

lemma not_Dist:
  assumes "\<not> Dist sd"
  shows "\<exists>a\<in>set hs. Coll a sd"
proof -
  from assms consider (inj) "\<not> inj_on (hp sd) (set hs)" | (out) a c where "a \<in> set hs" "c \<in> set atoms" "c \<notin> set hs" "hp sd a = hp sd c"
    by (auto simp add: Dist_def)
  then show ?thesis
  proof cases
    case inj
    then obtain a c where "a \<in> set hs" "c \<in> set hs" "a \<noteq> c" "hp sd a = hp sd c" by (auto simp add: inj_on_def)
    then show ?thesis unfolding Coll_def by (metis hs_iff)
  next
    case out
    then have "c \<noteq> a" by auto
    with out show ?thesis unfolding Coll_def by metis
  qed
qed

lemma leaf_view:
  assumes l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)" and a: "a \<in> set hs"
  shows "spmf (bind_spmf bk_gen (\<lambda>bk. bind_spmf (sampf (\<lambda>_. coin_gen) (leaf_paths formula)) (\<lambda>cn.
            bind_spmf kst_gen (\<lambda>k. CE a b \<A>0 \<A>1 bk cn k)))) True
       \<le> spmf (bind_spmf kst_gen (\<lambda>k. DH a b \<A>0 \<A>1 (pv a k) (sdf k a))) True"
proof -
  have ao: "a \<notin> opened" using a by (simp add: hs_iff)
  have sd: "sdf k c = sdp a (pv a k) c" if "c \<noteq> a" for k c using ao that by (rule Q.pv_sd)
  have co: "hcoll a (pv a k) (sdf k a) = Coll a (sdf k)" for k
    by (auto simp add: hcoll_def Coll_def hp_def sd)
  have pk: "Q.pkf (sdf k) = (Q.pkf (sdp a (pv a k)))(a := ekf (fst (sdf k a)))" for k
    using sd by (auto simp add: Q.pkf_def Q.K.kem_pk_def fun_eq_iff)
  have os: "Q.osd (sdf k) = Q.osd (sdp a (pv a k))" for k
  proof -
    have "sdf k x = sdp a (pv a k) x" if "x \<in> opened" for x by (rule sd) (use that ao in auto)
    then show ?thesis by (auto simp add: Q.osd_def fun_eq_iff)
  qed
  have lk: "plk k = plkp a (pv a k)" for k using ao by (rule P.pv_lk)
  have rv: "prvp a (pv a k) q = prv k q" if "a \<notin> cov q" for k q using P.pv_rv[OF ao that] by simp
  have step: "spmf (bind_spmf bk_gen (\<lambda>bk. bind_spmf (sampf (\<lambda>_. coin_gen) (leaf_paths formula)) (\<lambda>cn. CE a b \<A>0 \<A>1 bk cn k))) True
      \<le> spmf (DH a b \<A>0 \<A>1 (pv a k) (sdf k a)) True" for k
  proof (cases "Coll a (sdf k)")
    case True
    then have "DH a b \<A>0 \<A>1 (pv a k) (sdf k a) = return_spmf True" by (simp add: DH_def co)
    then show ?thesis by (simp add: pmf_le_1)
  next
    case False
    show ?thesis using False unfolding DH_def CE_def co pk[symmetric] os[symmetric] lk[symmetric] map_bind_spmf o_def
      by (simp add: hp_def) (intro spmf_bind_mono hbody_leaf[OF l1 ao] rv dom_prv dom_prvp)
  qed
  have "bind_spmf bk_gen (\<lambda>bk. bind_spmf (sampf (\<lambda>_. coin_gen) (leaf_paths formula)) (\<lambda>cn. bind_spmf kst_gen (\<lambda>k. CE a b \<A>0 \<A>1 bk cn k)))
      = bind_spmf kst_gen (\<lambda>k. bind_spmf bk_gen (\<lambda>bk. bind_spmf (sampf (\<lambda>_. coin_gen) (leaf_paths formula)) (\<lambda>cn. CE a b \<A>0 \<A>1 bk cn k)))"
    by (rule bind_rot3)
  then show ?thesis by (simp only:) (intro spmf_bind_mono step)
qed

text \<open>On an ideal punctured view and a fresh seed, z is uniform and independent of everything
  \<open>DH\<close> does before its last comparison.\<close>

lemma hash_fresh:
  assumes h0: "\<And>P os. interaction_bounded_by' is_hsh (\<A>0 P os) qh0"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
  shows "spmf (bind_spmf (pvi a) (\<lambda>p. bind_spmf (pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))) (\<lambda>\<sigma>. DH a b \<A>0 \<A>1 p \<sigma>))) True
       \<le> real (length atoms + (qh0 + qh1)) / real CARD('z)"
proof (rule spmf_bind_le_const)
  show "0 \<le> real (length atoms + (qh0 + qh1)) / real CARD('z)" by simp
  fix p
  define V where "V d = bind_spmf bk_gen (\<lambda>bk.
     bind_spmf (sampf (\<lambda>_. coin_gen) (leaf_paths formula)) (\<lambda>cn.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hs) (\<lambda>y.
     bind_spmf (spmf_of_set UNIV) (\<lambda>F.
       map_spmf (\<lambda>r. {x. (a, x) \<in> snd (snd r)})
         (hbody True (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn ((Q.pkf (sdp a p))(a := ekf d))
            (ulab (Q.osd (sdp a p)) F y) (plkp a p) (prvp a p))))))" for d
  define Lc where "Lc = (\<lambda>c. (tw c, sdp a p c)) ` set atoms"
  have fLc: "finite Lc" "card Lc \<le> length atoms"
    unfolding Lc_def using card_image_le[of "set atoms" "\<lambda>c. (tw c, sdp a p c)"] card_length[of atoms] by auto
  have VL: "finite L \<and> card L \<le> qh0 + qh1" if "L \<in> set_spmf (V d)" for L d
    using that hbody_count[OF _ h0 h1, where a=a] unfolding V_def by (auto simp add: set_bind_spmf)
  have pt: "spmf (DH a b \<A>0 \<A>1 p (d, z)) True
      \<le> spmf (return_spmf ((tw a, d, z) \<in> Lc)) True + spmf (map_spmf (\<lambda>L. (tw a, d, z) \<in> L) (V d)) True" for d z
  proof (cases "hcoll a p (d, z)")
    case True
    then obtain c where c: "c \<in> set atoms" "(tw c, sdp a p c) = (tw a, d, z)" unfolding hcoll_def by blast
    have "(tw a, d, z) \<in> Lc" unfolding Lc_def by (rule image_eqI[where x=c]) (simp_all add: c)
    then show ?thesis using True by (simp add: DH_def)
  next
    case False
    have "DH a b \<A>0 \<A>1 p (d, z) = map_spmf (\<lambda>L. (tw a, d, z) \<in> L) (V d)"
      using False by (simp add: DH_def V_def map_bind_spmf o_def spmf.map_comp)
    then show ?thesis by simp
  qed
  have zb: "spmf (bind_spmf (spmf_of_set (UNIV :: 'z set)) (\<lambda>z. DH a b \<A>0 \<A>1 p (d, z))) True
      \<le> real (length atoms + (qh0 + qh1)) / real CARD('z)" for d
  proof -
    have "spmf (bind_spmf (spmf_of_set (UNIV :: 'z set)) (\<lambda>z. DH a b \<A>0 \<A>1 p (d, z))) True
        \<le> spmf (bind_spmf (spmf_of_set (UNIV :: 'z set)) (\<lambda>z. return_spmf ((tw a, d, z) \<in> Lc))) True
          + spmf (bind_spmf (spmf_of_set (UNIV :: 'z set)) (\<lambda>z. map_spmf (\<lambda>L. (tw a, d, z) \<in> L) (V d))) True"
      by (rule spmf_bind_le_add) (rule pt)
    moreover have "spmf (bind_spmf (spmf_of_set (UNIV :: 'z set)) (\<lambda>z. return_spmf ((tw a, d, z) \<in> Lc))) True \<le> real (length atoms) / real CARD('z)"
      using z_guess[OF fLc, of "tw a" d] by (simp add: map_spmf_conv_bind_spmf)
    moreover have "spmf (bind_spmf (spmf_of_set (UNIV :: 'z set)) (\<lambda>z. map_spmf (\<lambda>L. (tw a, d, z) \<in> L) (V d))) True \<le> real (qh0 + qh1) / real CARD('z)"
    proof -
      have "bind_spmf (spmf_of_set (UNIV :: 'z set)) (\<lambda>z. map_spmf (\<lambda>L. (tw a, d, z) \<in> L) (V d))
          = bind_spmf (V d) (\<lambda>L. map_spmf (\<lambda>z. (tw a, d, z) \<in> L) (spmf_of_set UNIV))"
        unfolding map_spmf_conv_bind_spmf by (rule bind_commute_spmf)
      moreover have "spmf (bind_spmf (V d) (\<lambda>L. map_spmf (\<lambda>z. (tw a, d, z) \<in> L) (spmf_of_set (UNIV :: 'z set)))) True \<le> real (qh0 + qh1) / real CARD('z)"
      proof (rule spmf_bind_le_const)
        show "0 \<le> real (qh0 + qh1) / real CARD('z)" by simp
        fix L assume "L \<in> set_spmf (V d)"
        from VL[OF this] show "spmf (map_spmf (\<lambda>z. (tw a, d, z) \<in> L) (spmf_of_set (UNIV :: 'z set))) True \<le> real (qh0 + qh1) / real CARD('z)"
          by (intro z_guess) simp_all
      qed
      ultimately show ?thesis by simp
    qed
    ultimately show ?thesis by (simp add: add_divide_distrib)
  qed
  show "spmf (bind_spmf (pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))) (\<lambda>\<sigma>. DH a b \<A>0 \<A>1 p \<sigma>)) True
      \<le> real (length atoms + (qh0 + qh1)) / real CARD('z)"
  proof -
    have e: "bind_spmf (pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))) G = bind_spmf d_gen (\<lambda>d. bind_spmf (spmf_of_set UNIV) (\<lambda>z. G (d, z)))"
      for G :: "'dd \<times> 'z \<Rightarrow> bool spmf"
      by (simp add: pair_spmf_alt_def bind_spmf_assoc)
    show ?thesis unfolding e by (rule spmf_bind_le_const) (rule zb, simp)
  qed
qed

section \<open>The adversary of theory Secrecy_Adaptive that answers the hash itself\<close>

text \<open>
  \<open>W0\<close> draws the hash function and the labels of the honest atoms, hashes the seeds of the
  initial opened set, and runs stage 0 with the hash answered inside. \<open>W1\<close> runs stage 1 with
  the simulated hash oracle, which reads the seeds off the opening answers.
\<close>

definition W0 where
  "W0 \<A>0 Pk lk = bind_gpv (lift_spmf (spmf_of_set UNIV)) (\<lambda>F. bind_gpv (lift_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hs)) (\<lambda>y.
     map_gpv (\<lambda>r. ((fst (fst r), ulab (snd lk) F y), fst (snd (fst r)), fst (snd (snd (fst r))), (snd (snd (snd (fst r))), snd r, F, y))) id
       (inline (cv F) (\<A>0 (\<lambda>a. (Pk a, ulab (snd lk) F y a)) lk) {})))"

definition W1 where
  "W1 \<A>1 st' ct = map_gpv fst id
     (inline (hconv (\<lambda>_. False) (hans (snd (snd (snd st'))) (fst (snd (snd st'))))) (\<A>1 (fst st') ct) (cs0 (fst (snd st'))))"

lemma ideal_plain:
  "map_spmf fst (P.agame Real b (W0 \<A>0) (W1 \<A>1))
   = bind_spmf bk_gen (\<lambda>bk.
     bind_spmf (sampf (\<lambda>_. coin_gen) (leaf_paths formula)) (\<lambda>cn.
     bind_spmf kst_gen (\<lambda>k.
     bind_spmf (spmf_of_set UNIV) (\<lambda>F.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hs) (\<lambda>y.
       map_spmf fst (hbody False (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn (Q.pkf (sdf k))
          (ulab (Q.osd (sdf k)) F y) (plk k) (prv k)))))))"
  by (simp add: P.agame_def P.abody_def P.arunE_def P.arunC_def hbody_def hrun1_def W0_def W1_def hdrL_def plk_def
      exec_gpv_bind exec_gpv_map_gpv_id exec_cv exec_hconv
      bind_spmf_assoc map_bind_spmf bind_map_spmf o_def split_def Let_def spmf.map_comp
      if_distrib[where f="map_spmf fst"] cong: if_cong)

lemma W1_lossless:
  assumes "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
  shows "lossless_gpv \<I>_full (W1 \<A>1 st' ct)"
proof -
  have "lossless_gpv \<I>_full (inline (hconv rf ans) (\<A>1 st ct) cs)" for rf ans st cs
    by (rule lossless_inline[where \<I>=\<I>_full]) (auto simp add: assms hconv_def split: sum.split)
  then show ?thesis by (simp add: W1_def)
qed

lemma hconv_bound:
  "interaction_bounded_by c (hconv rf ans cs q) (if c' q then 1 else 0)"
  if "\<And>w. c' (Inr w) = c w" "\<And>x. \<not> c' (Inl x)"
  using that by (cases q) (auto simp add: hconv_def one_enat_def zero_enat_def)

lemma cv_bound:
  "interaction_bounded_by c (cv F s q) (if c' q then 1 else 0)"
  if "\<And>w. c' (Inr w) = c w" "\<And>x. \<not> c' (Inl x)"
  using that by (cases q) (auto simp add: cv_def one_enat_def zero_enat_def)

lemma W1_bound:
  assumes "\<And>st ct. interaction_bounded_by' c' (\<A>1 st ct) n" and c: "\<And>w. c' (Inr w) = c w" "\<And>x. \<not> c' (Inl x)"
  shows "interaction_bounded_by' c (W1 \<A>1 st' ct) n"
proof -
  have "interaction_bounded_by c (inline (hconv rf ans) (\<A>1 st ct) cs) (enat n * 1)" for rf ans st cs
  proof (rule interaction_bounded_by_inline[where consider'=c', OF assms(1)])
    show "interaction_bounded_by c (hconv rf ans s x) 1" if "c' x" for s x
      using hconv_bound[where c'=c' and c=c and rf=rf and ans=ans and cs=s and q=x, OF c] that by simp
    show "interaction_bounded_by c (hconv rf ans s x) 0" if "\<not> c' x" for s x
      using hconv_bound[where c'=c' and c=c and rf=rf and ans=ans and cs=s and q=x, OF c] that by simp
  qed
  then show ?thesis by (simp add: W1_def interaction_bounded_by_map_gpv_id)
qed

lemma W0_bound:
  assumes "\<And>P os. interaction_bounded_by' c' (\<A>0 P os) n" and c: "\<And>w. c' (Inr w) = c w" "\<And>x. \<not> c' (Inl x)"
  shows "interaction_bounded_by' c (W0 \<A>0 Pk lk) n"
proof -
  have "interaction_bounded_by c (inline (cv F) (\<A>0 P os) s) (enat n * 1)" for F P os s
  proof (rule interaction_bounded_by_inline[where consider'=c', OF assms(1)])
    show "interaction_bounded_by c (cv F s x) 1" if "c' x" for s x
      using cv_bound[where c'=c' and c=c and F=F and s=s and q=x, OF c] that by simp
    show "interaction_bounded_by c (cv F s x) 0" if "\<not> c' x" for s x
      using cv_bound[where c'=c' and c=c and F=F and s=s and q=x, OF c] that by simp
  qed
  then show ?thesis by (simp add: W0_def interaction_bounded_by_map_gpv_id)
qed

section \<open>The hop\<close>

text \<open>The term of honest atom i: for each challenge bit the advantage against its punctured
  view, and the number of atoms plus the number of hash queries over the number of values of
  z.\<close>

definition hleaf where
  "hleaf qh i \<A>0 \<A>1 = P.punc_adv (hs ! i) (DH (hs ! i) True \<A>0 \<A>1) + P.punc_adv (hs ! i) (DH (hs ! i) False \<A>0 \<A>1)
     + 2 * (real (length atoms + qh) / real CARD('z))"

lemma hgame_resample:
  "hgame b \<A>0 \<A>1 =
     bind_spmf bk_gen (\<lambda>bk.
     bind_spmf (sampf (\<lambda>_. coin_gen) (leaf_paths formula)) (\<lambda>cn.
     bind_spmf kst_gen (\<lambda>k.
     bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hs) (\<lambda>y.
     bind_spmf (spmf_of_set UNIV) (\<lambda>F.
       map_spmf fst (hbody False (hor (updF F (hp (sdf k)) y hs)) (horc (\<lambda>_. False) (\<lambda>_. updF F (hp (sdf k)) y hs)) b \<A>0 \<A>1 bk cn
          (Q.pkf (sdf k)) (lab (sdf k) (updF F (hp (sdf k)) y hs)) (plk k) (prv k)))))))"
  unfolding hgame_def
  by (intro bind_spmf_cong refl) (rule fun_resample_list[OF distinct_hs])

lemma hop_k:
  assumes l0: "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
  shows "\<bar>spmf (bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hs) (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
            map_spmf fst (hbody False (hor (updF F (hp (sdf k)) y hs)) (horc (\<lambda>_. False) (\<lambda>_. updF F (hp (sdf k)) y hs)) b \<A>0 \<A>1 bk cn
              (Q.pkf (sdf k)) (lab (sdf k) (updF F (hp (sdf k)) y hs)) (plk k) (prv k))))) True
          - spmf (bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) hs) (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
            map_spmf fst (hbody False (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn (Q.pkf (sdf k))
              (ulab (Q.osd (sdf k)) F y) (plk k) (prv k))))) True\<bar>
       \<le> (\<Sum>i<length hs. spmf (CE (hs ! i) b \<A>0 \<A>1 bk cn k) True)"
proof (cases "Dist (sdf k)")
  case False
  from not_Dist[OF False] obtain a where a: "a \<in> set hs" "Coll a (sdf k)" by auto
  then obtain i where i: "i < length hs" "hs ! i = a" by (auto simp add: in_set_conv_nth)
  have "spmf (CE (hs ! i) b \<A>0 \<A>1 bk cn k) True = 1" using a(2) i(2) by (simp add: CE_def)
  moreover have "(\<Sum>j<length hs. spmf (CE (hs ! j) b \<A>0 \<A>1 bk cn k) True) \<ge> spmf (CE (hs ! i) b \<A>0 \<A>1 bk cn k) True"
    by (rule member_le_sum) (use i(1) in simp_all)
  ultimately have "1 \<le> (\<Sum>j<length hs. spmf (CE (hs ! j) b \<A>0 \<A>1 bk cn k) True)" by simp
  then show ?thesis using abs_diff_le_one order_trans by blast
next
  case True
  let ?Y = "sampf (\<lambda>_. spmf_of_set (UNIV :: 'l set)) hs"
  let ?I = "\<lambda>y F. hbody True (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn (Q.pkf (sdf k)) (ulab (Q.osd (sdf k)) F y) (plk k) (prv k)"
  define J where "J = bind_spmf ?Y (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F. ?I y F))"
  have "\<bar>spmf (bind_spmf ?Y (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
            map_spmf fst (hbody False (hor (updF F (hp (sdf k)) y hs)) (horc (\<lambda>_. False) (\<lambda>_. updF F (hp (sdf k)) y hs)) b \<A>0 \<A>1 bk cn
              (Q.pkf (sdf k)) (lab (sdf k) (updF F (hp (sdf k)) y hs)) (plk k) (prv k))))) True
          - spmf (bind_spmf ?Y (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
            map_spmf fst (hbody False (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn (Q.pkf (sdf k))
              (ulab (Q.osd (sdf k)) F y) (plk k) (prv k))))) True\<bar>
      \<le> spmf (bind_spmf ?Y (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F. map_spmf (\<lambda>r. Bad (hp (sdf k)) (snd r)) (?I y F)))) True"
    unfolding lab_resampled[OF True]
    by (intro abs_bind_le hop_fixed[OF l0 l1 True])
  also have "\<dots> = spmf (map_spmf (\<lambda>r. Bad (hp (sdf k)) (snd r)) J) True"
    by (simp add: J_def map_bind_spmf o_def)
  also have "\<dots> \<le> spmf (map_spmf (\<lambda>_. False) J) True + (\<Sum>i<length hs. spmf (map_spmf (\<lambda>r. (hs ! i, hp (sdf k) (hs ! i)) \<in> snd (snd r)) J) True)"
  proof (rule spmf_map_pred_union)
    fix r assume "Bad (hp (sdf k)) (snd r)"
    then obtain a where a: "a \<in> set hs" "(a, hp (sdf k) a) \<in> snd (snd r)" by (auto simp add: Bad_def)
    from a(1) obtain i where "i < length hs" "hs ! i = a" by (auto simp add: in_set_conv_nth)
    with a(2) show "False \<or> (\<exists>i<length hs. (hs ! i, hp (sdf k) (hs ! i)) \<in> snd (snd r))" by auto
  qed
  also have "spmf (map_spmf (\<lambda>_. False) J) True = 0" by (simp add: spmf_pred_conv_measure)
  also have "0 + (\<Sum>i<length hs. spmf (map_spmf (\<lambda>r. (hs ! i, hp (sdf k) (hs ! i)) \<in> snd (snd r)) J) True)
      \<le> (\<Sum>i<length hs. spmf (CE (hs ! i) b \<A>0 \<A>1 bk cn k) True)"
  proof -
    have "spmf (map_spmf (\<lambda>r. (a, hp (sdf k) a) \<in> snd (snd r)) J) True \<le> spmf (CE a b \<A>0 \<A>1 bk cn k) True" for a
      by (cases "Coll a (sdf k)") (simp_all add: CE_def J_def map_bind_spmf o_def pmf_le_1)
    then show ?thesis by (simp add: sum_mono)
  qed
  finally show ?thesis by simp
qed

lemma hop_bit:
  assumes l0: "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and h0: "\<And>P os. interaction_bounded_by' is_hsh (\<A>0 P os) qh0"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
  shows "\<bar>spmf (hgame b \<A>0 \<A>1) True - spmf (map_spmf fst (P.agame Real b (W0 \<A>0) (W1 \<A>1))) True\<bar>
       \<le> (\<Sum>i<length hs. P.punc_adv (hs ! i) (DH (hs ! i) b \<A>0 \<A>1) + real (length atoms + (qh0 + qh1)) / real CARD('z))"
proof -
  let ?C = "sampf (\<lambda>_. coin_gen) (leaf_paths formula)"
  let ?Y = "sampf (\<lambda>_. spmf_of_set (UNIV :: 'l set)) hs"
  have ip: "map_spmf fst (P.agame Real b (W0 \<A>0) (W1 \<A>1))
      = bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. bind_spmf kst_gen (\<lambda>k.
          bind_spmf ?Y (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>F.
            map_spmf fst (hbody False (hor F) (horc (\<lambda>_. False) (hans y F)) b \<A>0 \<A>1 bk cn (Q.pkf (sdf k))
              (ulab (Q.osd (sdf k)) F y) (plk k) (prv k)))))))"
    unfolding ideal_plain by (intro bind_spmf_cong refl) (rule bind_commute_spmf)
  have d: "\<bar>spmf (hgame b \<A>0 \<A>1) True - spmf (map_spmf fst (P.agame Real b (W0 \<A>0) (W1 \<A>1))) True\<bar>
      \<le> (\<Sum>i<length hs. spmf (bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. bind_spmf kst_gen (\<lambda>k. CE (hs ! i) b \<A>0 \<A>1 bk cn k)))) True)"
    unfolding hgame_resample ip by (intro abs_bind_le_sum hop_k[OF l0 l1])
  have t: "spmf (bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. bind_spmf kst_gen (\<lambda>k. CE (hs ! i) b \<A>0 \<A>1 bk cn k)))) True
      \<le> P.punc_adv (hs ! i) (DH (hs ! i) b \<A>0 \<A>1) + real (length atoms + (qh0 + qh1)) / real CARD('z)" if "i < length hs" for i
  proof -
    have a: "hs ! i \<in> set hs" using that by simp
    have "spmf (bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. bind_spmf kst_gen (\<lambda>k. CE (hs ! i) b \<A>0 \<A>1 bk cn k)))) True
        \<le> spmf (bind_spmf kst_gen (\<lambda>k. DH (hs ! i) b \<A>0 \<A>1 (pv (hs ! i) k) (sdf k (hs ! i)))) True"
      by (rule leaf_view[OF l1 a])
    moreover have "spmf (bind_spmf (pvi (hs ! i)) (\<lambda>p. bind_spmf (pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))) (\<lambda>\<sigma>. DH (hs ! i) b \<A>0 \<A>1 p \<sigma>))) True
        \<le> real (length atoms + (qh0 + qh1)) / real CARD('z)"
      by (rule hash_fresh[OF h0 h1])
    ultimately show ?thesis unfolding P.punc_adv_def by linarith
  qed
  have "(\<Sum>i<length hs. spmf (bind_spmf bk_gen (\<lambda>bk. bind_spmf ?C (\<lambda>cn. bind_spmf kst_gen (\<lambda>k. CE (hs ! i) b \<A>0 \<A>1 bk cn k)))) True)
      \<le> (\<Sum>i<length hs. P.punc_adv (hs ! i) (DH (hs ! i) b \<A>0 \<A>1) + real (length atoms + (qh0 + qh1)) / real CARD('z))"
    by (rule sum_mono) (use t in simp)
  with d show ?thesis by linarith
qed

theorem adaptive_hash_hop:
  assumes l0: "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and h0: "\<And>P os. interaction_bounded_by' is_hsh (\<A>0 P os) qh0"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
  shows "hadv \<A>0 \<A>1 \<le> P.adaptive_adv (W0 \<A>0) (W1 \<A>1) + (\<Sum>i<length hs. hleaf (qh0 + qh1) i \<A>0 \<A>1)"
proof -
  have s: "(\<Sum>i<length hs. hleaf (qh0 + qh1) i \<A>0 \<A>1)
      = (\<Sum>i<length hs. P.punc_adv (hs ! i) (DH (hs ! i) True \<A>0 \<A>1) + real (length atoms + (qh0 + qh1)) / real CARD('z))
        + (\<Sum>i<length hs. P.punc_adv (hs ! i) (DH (hs ! i) False \<A>0 \<A>1) + real (length atoms + (qh0 + qh1)) / real CARD('z))"
    unfolding sum.distrib[symmetric] by (rule sum.cong) (simp_all add: hleaf_def)
  show ?thesis
    unfolding hadv_def P.adaptive_adv_def s
    using hop_bit[where ?\<A>0.0=\<A>0 and ?\<A>1.0=\<A>1 and b=True, OF l0 l1 h0 h1]
      hop_bit[where ?\<A>0.0=\<A>0 and ?\<A>1.0=\<A>1 and b=False, OF l0 l1 h0 h1] by linarith
qed

text \<open>
  Secrecy against late corruption with the seed hashes published and the hash a random
  oracle. Both stages are lossless. Stage 0 asks at most \<open>qd0\<close> derivation points, \<open>qp0\<close> pad
  points and \<open>qh0\<close> hash points, stage 1 at most \<open>qd1\<close>, \<open>qp1\<close> and \<open>qh1\<close>; no KEM key has
  probability above \<open>\<delta>\<close> under the uniform-key distribution of the IND-CPA game. The
  advantage is at most the bound of \<open>adaptive_secrecy\<close> for the KEM whose public key is the
  encapsulation key alone (for the adversary that answers the hash itself), plus, for each
  atom outside the initial opened set, two advantages against its punctured view and twice
  (atoms + qh0 + qh1) over the number of values of z.
\<close>

theorem adaptive_hash_secrecy:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes l0: "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_hder (\<A>0 P os) qd0"
    and d1: "\<And>st ct. interaction_bounded_by' is_hder (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_hpad (\<A>0 P os) qp0"
    and p1: "\<And>st ct. interaction_bounded_by' is_hpad (\<A>1 st ct) qp1"
    and h0: "\<And>P os. interaction_bounded_by' is_hsh (\<A>0 P os) qh0"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "hadv \<A>0 \<A>1
     \<le> (\<Sum>i<length (leaf_paths formula). P.aleafc (qp0 + qp1) \<delta> i (W0 \<A>0) (W1 \<A>1))
       + 2 * (real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f))
       + Q.aead_adv (P.aead_redA1 (W0 \<A>0)) (P.aead_redA2 (W1 \<A>1))
       + (\<Sum>i<length hs. hleaf (qh0 + qh1) i \<A>0 \<A>1)"
proof -
  have "P.adaptive_adv (W0 \<A>0) (W1 \<A>1)
     \<le> (\<Sum>i<length (leaf_paths formula). P.aleafc (qp0 + qp1) \<delta> i (W0 \<A>0) (W1 \<A>1))
       + 2 * (real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f))
       + Q.aead_adv (P.aead_redA1 (W0 \<A>0)) (P.aead_redA2 (W1 \<A>1))"
  proof (rule P.adaptive_secrecy)
    show "lossless_gpv \<I>_full (W1 \<A>1 st ct)" for st ct by (rule W1_lossless[OF l1])
    show "interaction_bounded_by' is_der (W0 \<A>0 P os) qd0" for P os by (rule W0_bound[OF d0]) simp_all
    show "interaction_bounded_by' is_der (W1 \<A>1 st ct) qd1" for st ct by (rule W1_bound[OF d1]) simp_all
    show "interaction_bounded_by' is_pad (W0 \<A>0 P os) qp0" for P os by (rule W0_bound[OF p0]) simp_all
    show "interaction_bounded_by' is_pad (W1 \<A>1 st ct) qp1" for st ct by (rule W1_bound[OF p1]) simp_all
    show "spmf kem_key_gen k \<le> \<delta>" for k by (rule \<delta>)
  qed
  with adaptive_hash_hop[where ?\<A>0.0=\<A>0 and ?\<A>1.0=\<A>1, OF l0 l1 h0 h1] show ?thesis by linarith
qed

end

section \<open>Independent seeds\<close>

text \<open>
  One independent seed (d, z) per atom, as in locale \<open>secrecy_adaptive_ind\<close>: an opening query
  names an atom and returns its seed. The advantage against a punctured view is zero.
\<close>

locale secrecy_adaptive_hash_ind =
  I: secrecy_adaptive_ind pt N "pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))" "\<lambda>\<sigma>. (ekf (fst \<sigma>), skf \<sigma>)"
    coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue
    "\<lambda>cu a. fst (rkeys (fst cu) a)"
    "\<lambda>fP cu. header (fst fP, \<lambda>a. if a \<in> rogue then rkeys (fst cu) a else (snd fP a, snd cu a)) (fst cu)"
    digest aead_enc bk_gen valid_msgs
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and d_gen :: "'dd::finite spmf"
    and ekf :: "'dd \<Rightarrow> 'ek"
    and skf :: "'dd \<times> 'z::finite \<Rightarrow> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'ek \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and formula :: "'a formula"
    and atoms :: "'a list"
    and opened :: "'a set"
    and rogue :: "'a set"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'ek \<times> 'l::finite"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'ek \<times> 'l) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> ('m::finite \<Rightarrow> 'f)) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
  +
  fixes tw :: "'a \<Rightarrow> 'tw::finite"
begin

sublocale H: secrecy_adaptive_hash pt N d_gen ekf skf coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue
    rkeys header digest aead_enc bk_gen valid_msgs
    "sampf (\<lambda>_. pair_spmf d_gen (spmf_of_set UNIV)) atoms" "\<lambda>sd. sd" I.osd "\<lambda>a. {a}" "\<lambda>sd a. sd a"
    "\<lambda>a sd. sd(a := undefined)" "\<lambda>a. map_spmf (\<lambda>sd. sd(a := undefined)) (sampf (\<lambda>_. pair_spmf d_gen (spmf_of_set UNIV)) atoms)"
    "\<lambda>a p. p" "\<lambda>a p. I.osd p" "\<lambda>a p q. p q" tw
  by unfold_locales

text \<open>The term of leaf i: two IND-CPA advantages against the KEM whose public key is the
  encapsulation key alone, and twice q\<open>\<delta>\<close>.\<close>

definition hileaf where
  "hileaf q \<delta> i \<A>0 \<A>1 = (if I.hon (leaf_paths formula ! i) then
     I.K.cpa_adv (H.P.cpa_redA (leaf_paths formula ! i) True (H.W0 \<A>0) (H.W1 \<A>1))
     + I.K.cpa_adv (H.P.cpa_redA (leaf_paths formula ! i) False (H.W0 \<A>0) (H.W1 \<A>1)) + 2 * (real q * \<delta>) else 0)"

text \<open>
  Secrecy against late corruption, seed hashes published, the hash a random oracle, one
  independent seed per atom. For each leaf outside the initial opened set, two IND-CPA
  advantages of the KEM whose public key is the encapsulation key alone and twice
  (qp0 + qp1)\<open>\<delta>\<close>; twice (qd0 + qd1) over the number of message keys; one one-time advantage
  against the body; and, for each atom outside the initial opened set, twice
  (atoms + qh0 + qh1) over the number of values of z.
\<close>

theorem adaptive_hash_secrecy_ind:
  fixes \<A>1 :: "_ \<Rightarrow> _ \<Rightarrow> (bool, _, _) gpv"
  assumes l0: "\<And>P os. lossless_gpv \<I>_full (\<A>0 P os)" and l1: "\<And>st ct. lossless_gpv \<I>_full (\<A>1 st ct)"
    and d0: "\<And>P os. interaction_bounded_by' is_hder (\<A>0 P os) qd0"
    and d1: "\<And>st ct. interaction_bounded_by' is_hder (\<A>1 st ct) qd1"
    and p0: "\<And>P os. interaction_bounded_by' is_hpad (\<A>0 P os) qp0"
    and p1: "\<And>st ct. interaction_bounded_by' is_hpad (\<A>1 st ct) qp1"
    and h0: "\<And>P os. interaction_bounded_by' is_hsh (\<A>0 P os) qh0"
    and h1: "\<And>st ct. interaction_bounded_by' is_hsh (\<A>1 st ct) qh1"
    and \<delta>: "\<And>k. spmf kem_key_gen k \<le> \<delta>"
  shows "H.hadv \<A>0 \<A>1
     \<le> (\<Sum>i<length (leaf_paths formula). hileaf (qp0 + qp1) \<delta> i \<A>0 \<A>1)
       + 2 * (real (qd0 + qd1) / real CARD('m \<Rightarrow> 'f))
       + I.aead_adv (H.P.aead_redA1 (H.W0 \<A>0)) (H.P.aead_redA2 (H.W1 \<A>1))
       + real (length H.hs) * (2 * (real (length atoms + (qh0 + qh1)) / real CARD('z)))"
proof -
  have pz: "H.P.punc_adv a D = 0" if "a \<in> set atoms" for a D
    using I.punc_zero[OF that, of D] by (simp add: H.P.punc_adv_def I.A.punc_adv_def)
  have 1: "H.P.aleafc (qp0 + qp1) \<delta> i (H.W0 \<A>0) (H.W1 \<A>1) = hileaf (qp0 + qp1) \<delta> i \<A>0 \<A>1"
    if "i < length (leaf_paths formula)" for i
    using that I.atoms_cover[of "leaf_paths formula ! i"] by (simp add: H.P.aleafc_def hileaf_def pz)
  have 2: "H.hleaf (qh0 + qh1) i \<A>0 \<A>1 = 2 * (real (length atoms + (qh0 + qh1)) / real CARD('z))" if "i < length H.hs" for i
  proof -
    have "H.hs ! i \<in> set H.hs" using that by simp
    then have "H.hs ! i \<in> set atoms" by (simp add: H.hs_iff)
    then show ?thesis by (simp add: H.hleaf_def pz)
  qed
  have s1: "(\<Sum>i<length (leaf_paths formula). H.P.aleafc (qp0 + qp1) \<delta> i (H.W0 \<A>0) (H.W1 \<A>1))
      = (\<Sum>i<length (leaf_paths formula). hileaf (qp0 + qp1) \<delta> i \<A>0 \<A>1)"
    by (intro sum.cong refl) (simp add: 1)
  have s2: "(\<Sum>i<length H.hs. H.hleaf (qh0 + qh1) i \<A>0 \<A>1)
      = real (length H.hs) * (2 * (real (length atoms + (qh0 + qh1)) / real CARD('z)))"
    by (simp add: 2)
  show ?thesis
    using H.adaptive_hash_secrecy[where ?\<A>0.0=\<A>0 and ?\<A>1.0=\<A>1, OF l0 l1 d0 d1 p0 p1 h0 h1 \<delta>]
    unfolding s1 s2 .
qed

end

end
