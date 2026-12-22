theory Secrecy_ROM
  imports Secrecy
begin

text \<open>
  The code derives the gate coefficients, the encapsulation coins and the body key from the
  message key K and the header digest h with SHAKE256 under distinct labels. Here that
  derivation is one random oracle on (K, h) whose answer is the whole tuple (coefficients for
  every gate, coins for every leaf, body key), each fresh point getting an independent sample.
  The adversary queries the oracle directly; a query returns the whole tuple, which gives the
  adversary at least what the labelled per-value queries of the code give.
\<close>

section \<open>Games that agree until a bad event\<close>

lemma abs_bind_le:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<bar>spmf (f x) True - spmf (g x) True\<bar> \<le> spmf (e x) True"
  shows "\<bar>spmf (bind_spmf p f) True - spmf (bind_spmf p g) True\<bar> \<le> spmf (bind_spmf p e) True"
proof -
  have 1: "spmf (bind_spmf p f) True \<le> spmf (bind_spmf p g) True + spmf (bind_spmf p e) True"
  proof (rule spmf_bind_le_add)
    fix x assume "x \<in> set_spmf p"
    from assms[OF this] show "spmf (f x) True \<le> spmf (g x) True + spmf (e x) True" by linarith
  qed
  have 2: "spmf (bind_spmf p g) True \<le> spmf (bind_spmf p f) True + spmf (bind_spmf p e) True"
  proof (rule spmf_bind_le_add)
    fix x assume "x \<in> set_spmf p"
    from assms[OF this] show "spmf (g x) True \<le> spmf (f x) True + spmf (e x) True" by linarith
  qed
  show ?thesis using 1 2 by linarith
qed

lemma lossless_true: "lossless_spmf p \<Longrightarrow> spmf (map_spmf (\<lambda>_. True) p) True = 1"
  by (simp add: map_spmf_conv_bind_spmf bind_spmf_const lossless_weight_spmfD)

text \<open>If two lossless experiments have the same distribution on the outcomes where g holds,
  any event differs in probability by at most the probability that g fails.\<close>

lemma until_bad:
  assumes eq: "bind_spmf p (keep g) = bind_spmf q (keep g)"
    and lp: "lossless_spmf p" and lq: "lossless_spmf q"
  shows "\<bar>spmf (map_spmf f p) True - spmf (map_spmf f q) True\<bar> \<le> spmf (map_spmf (\<lambda>x. \<not> g x) q) True"
proof -
  let ?P = "measure (measure_spmf p)" and ?Q = "measure (measure_spmf q)"
  let ?F = "{x. f x}" and ?G = "{x. g x}" and ?N = "{x. \<not> g x}"
  have r: "p \<upharpoonleft> ?G = q \<upharpoonleft> ?G" using eq by (simp add: restrict_conv_keep)
  have A: "?P (X \<inter> ?G) = ?Q (X \<inter> ?G)" for X
    using arg_cong[OF r, of "\<lambda>s. measure (measure_spmf s) X"] by simp
  have split: "measure (measure_spmf s) ?F = measure (measure_spmf s) (?F \<inter> ?G) + measure (measure_spmf s) (?F \<inter> ?N)" for s :: "'a spmf"
  proof -
    have "?F = (?F \<inter> ?G) \<union> (?F \<inter> ?N)" by auto
    then have "measure (measure_spmf s) ?F = measure (measure_spmf s) ((?F \<inter> ?G) \<union> (?F \<inter> ?N))" by simp
    also have "\<dots> = measure (measure_spmf s) (?F \<inter> ?G) + measure (measure_spmf s) (?F \<inter> ?N)"
      by (rule measure_spmf.finite_measure_Union) auto
    finally show ?thesis .
  qed
  have tot: "measure (measure_spmf s) ?G + measure (measure_spmf s) ?N = 1" if "lossless_spmf s" for s :: "'a spmf"
  proof -
    have "measure (measure_spmf s) (?G \<union> ?N) = measure (measure_spmf s) ?G + measure (measure_spmf s) ?N"
      by (rule measure_spmf.finite_measure_Union) auto
    moreover have "?G \<union> ?N = UNIV" by auto
    moreover have "measure (measure_spmf s) UNIV = 1"
      using that by (simp add: lossless_weight_spmfD flip: weight_spmf_def space_measure_spmf)
    ultimately show ?thesis by simp
  qed
  have le: "measure (measure_spmf s) (?F \<inter> ?N) \<le> measure (measure_spmf s) ?N" for s :: "'a spmf"
    by (rule measure_spmf.finite_measure_mono) auto
  have G: "?P ?G = ?Q ?G" using A[of UNIV] by simp
  have "\<bar>?P ?F - ?Q ?F\<bar> \<le> ?Q ?N"
    using split[of p] split[of q] A[of ?F] tot[OF lp] tot[OF lq] le[of p] le[of q] G
      measure_nonneg[of "measure_spmf p" "?F \<inter> ?N"] measure_nonneg[of "measure_spmf q" "?F \<inter> ?N"]
    by linarith
  then show ?thesis by (simp only: spmf_pred_conv_measure)
qed

lemma guess_bound:
  fixes S :: "(('m::finite \<Rightarrow> 'f::finite) \<times> 'd) set"
  assumes "finite S" "card S \<le> q"
  shows "spmf (map_spmf (\<lambda>K. (K, h) \<in> S) (spmf_of_set UNIV)) True \<le> real q / real CARD('m \<Rightarrow> 'f)"
proof -
  let ?A = "{K. (K, h) \<in> S}"
  have sub: "(\<lambda>K. (K, h)) ` ?A \<subseteq> S" by auto
  have inj: "inj_on (\<lambda>K. (K, h)) ?A" by (simp add: inj_on_def)
  have "card ?A \<le> card S" by (rule card_inj_on_le[OF inj sub assms(1)])
  then have c: "card ?A \<le> q" using assms(2) by simp
  have "spmf (map_spmf (\<lambda>K. (K, h) \<in> S) (spmf_of_set UNIV)) True
      = measure (measure_spmf (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set))) ?A"
    by (simp add: spmf_pred_conv_measure)
  also have "\<dots> = real (card ?A) / real CARD('m \<Rightarrow> 'f)" by (simp add: measure_spmf_of_set)
  also have "\<dots> \<le> real q / real CARD('m \<Rightarrow> 'f)" using c by (simp add: divide_right_mono)
  finally show ?thesis .
qed

lemma push_two:
  "bind_spmf B (\<lambda>b. bind_spmf C (\<lambda>c. bind_spmf X (\<lambda>x. bind_spmf Y (\<lambda>y. bind_spmf Z (\<lambda>z. F b c x y z)))))
   = bind_spmf X (\<lambda>x. bind_spmf Y (\<lambda>y. bind_spmf Z (\<lambda>z. bind_spmf B (\<lambda>b. bind_spmf C (\<lambda>c. F b c x y z)))))"
proof -
  have "bind_spmf B (\<lambda>b. bind_spmf C (\<lambda>c. bind_spmf X (\<lambda>x. bind_spmf Y (\<lambda>y. bind_spmf Z (\<lambda>z. F b c x y z)))))
      = bind_spmf B (\<lambda>b. bind_spmf X (\<lambda>x. bind_spmf Y (\<lambda>y. bind_spmf Z (\<lambda>z. bind_spmf C (\<lambda>c. F b c x y z)))))"
    by (rule bind_spmf_cong[OF refl]) (rule pull_4th[symmetric])
  also have "\<dots> = bind_spmf X (\<lambda>x. bind_spmf Y (\<lambda>y. bind_spmf Z (\<lambda>z. bind_spmf B (\<lambda>b. bind_spmf C (\<lambda>c. F b c x y z)))))"
    by (rule pull_4th[symmetric])
  finally show ?thesis .
qed

section \<open>The random oracle and the game\<close>

locale secrecy_rom =
  secrecy pt N seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen formula atoms opened rogue rkeys
    header digest mask aead_enc bk_gen valid_msgs
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and formula :: "'a formula"
    and atoms :: "'a list"
    and opened :: "'a set"
    and rogue :: "'a set"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'pk"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and mask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f) \<Rightarrow> 'w"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
  +
  assumes lossless_bk_gen: "lossless_spmf bk_gen"
begin

text \<open>One oracle answer: coefficients for every gate, coins for every leaf, a body key.\<close>

definition rho_gen :: "((nat list \<Rightarrow> ('m \<Rightarrow> 'f) list) \<times> (nat list \<Rightarrow> 'coin) \<times> 'bk) spmf" where
  "rho_gen = bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
     bind_spmf bk_gen (\<lambda>bk. return_spmf (cf, cn, bk))))"

text \<open>The lazily sampled random oracle; its state is the table of answered points.\<close>

definition ro where
  "ro tab x = (case tab x of Some y \<Rightarrow> return_spmf (y, tab) | None \<Rightarrow> map_spmf (\<lambda>y. (y, tab(x \<mapsto> y))) rho_gen)"

text \<open>The oracle after the sender has used its value \<open>\<rho>\<close> at the point x0.\<close>

definition ro_at where
  "ro_at x0 \<rho> tab x = (if x = x0 then return_spmf (\<rho>, tab(x0 \<mapsto> \<rho>)) else ro tab x)"

definition ro_stop where
  "ro_stop x0 tab x = (if x = x0 then return_pmf None else ro tab x)"

text \<open>The sender's own oracle value at x0: the table entry if the point was already asked.\<close>

definition sel where
  "sel tab x = (case tab x of Some y \<Rightarrow> return_spmf y | None \<Rightarrow> rho_gen)"

text \<open>Encryption with the derived values \<open>\<rho>\<close> = (coefficients, coins, body key).\<close>

definition enc_with where
  "enc_with P ctx K \<rho> m = (case \<rho> of (cf, cn, bk) \<Rightarrow>
     (header (formula, P) ctx,
      map (wrapf (digest (header (formula, P) ctx)) (mat P cn (\<lambda>_. undefined) (\<lambda>_. False)) (\<lambda>_. False) (FS.dist formula K cf)) ls,
      aead_enc bk (header (formula, P) ctx,
        map (wrapf (digest (header (formula, P) ctx)) (mat P cn (\<lambda>_. undefined) (\<lambda>_. False)) (\<lambda>_. False) (FS.dist formula K cf)) ls) m))"

lemma enc_with_explicit:
  "enc_with P ctx K (cf, cn, bk) m = (let hdr = header (formula, P) ctx; h = digest hdr;
     ws = map (\<lambda>l. case encaps_det (P (atom_at formula l)) (cn l) of (c, k) \<Rightarrow> (c, mask k h l (FS.dist formula K cf l))) ls
     in (hdr, ws, aead_enc bk (hdr, ws) m))"
proof -
  have w: "wrapf h (mat P cn kr (\<lambda>_. False)) (\<lambda>_. False) sh
      = (\<lambda>l. case encaps_det (P (atom_at formula l)) (cn l) of (c, k) \<Rightarrow> (c, mask k h l (sh l)))" for h kr sh
    by (simp add: fun_eq_iff wrapf_def mat_def split_def)
  show ?thesis by (simp add: enc_with_def w Let_def)
qed

text \<open>
  The secrecy game in the random-oracle model, opened set fixed in advance. Stage 1 gets the
  public keys and the opened seeds and may query the oracle. The challenger draws K, takes the
  oracle's value at (K, h) and encrypts one of the two messages. Stage 2 gets the ciphertext
  and the same oracle, which answers (K, h) with the value the challenger used.
\<close>

definition rom_game where
  "rom_game b \<A>1 \<A>2 =
     bind_spmf (sampf (\<lambda>_. seed_gen) atoms) (\<lambda>sd.
     bind_spmf (exec_gpv ro (\<A>1 (pkf sd) (osd sd)) Map.empty) (\<lambda>z.
     bind_spmf (spmf_of_set UNIV) (\<lambda>K.
     bind_spmf (sel (snd z) (K, digest (header (formula, ek (pkf sd) (fst (fst z))) (fst (fst z))))) (\<lambda>\<rho>.
       if valid_msgs (fst (snd (fst z))) (fst (snd (snd (fst z)))) then
         map_spmf fst (exec_gpv (ro_at (K, digest (header (formula, ek (pkf sd) (fst (fst z))) (fst (fst z)))) \<rho>)
           (\<A>2 (snd (snd (snd (fst z)))) (enc_with (ek (pkf sd) (fst (fst z))) (fst (fst z)) K \<rho>
              (if b then fst (snd (fst z)) else fst (snd (snd (fst z)))))) (snd z))
       else return_pmf None))))"

text \<open>The game after the seeds are fixed. Theory Secrecy_GGM runs it on seeds that come from
  the members' GGM trees.\<close>

definition rom_body where
  "rom_body b \<A>1 \<A>2 sd =
     bind_spmf (exec_gpv ro (\<A>1 (pkf sd) (osd sd)) Map.empty) (\<lambda>z.
     bind_spmf (spmf_of_set UNIV) (\<lambda>K.
     bind_spmf (sel (snd z) (K, digest (header (formula, ek (pkf sd) (fst (fst z))) (fst (fst z))))) (\<lambda>\<rho>.
       if valid_msgs (fst (snd (fst z))) (fst (snd (snd (fst z)))) then
         map_spmf fst (exec_gpv (ro_at (K, digest (header (formula, ek (pkf sd) (fst (fst z))) (fst (fst z)))) \<rho>)
           (\<A>2 (snd (snd (snd (fst z)))) (enc_with (ek (pkf sd) (fst (fst z))) (fst (fst z)) K \<rho>
              (if b then fst (snd (fst z)) else fst (snd (snd (fst z)))))) (snd z))
       else return_pmf None)))"

lemma rom_game_body: "rom_game b \<A>1 \<A>2 = bind_spmf (sampf (\<lambda>_. seed_gen) atoms) (\<lambda>sd. rom_body b \<A>1 \<A>2 sd)"
  unfolding rom_game_def rom_body_def[abs_def] by (rule refl)

text \<open>The adversary with the oracle run inside, as an adversary for the fresh experiment.\<close>

definition wrap1 where
  "wrap1 \<A>1 P os = map_spmf (\<lambda>z. (fst (fst z), fst (snd (fst z)), fst (snd (snd (fst z))), (snd (snd (snd (fst z))), snd z)))
     (exec_gpv ro (\<A>1 P os) Map.empty)"

definition wrap2 where
  "wrap2 \<A>2 = (\<lambda>s ct. map_spmf (\<lambda>y. (fst y, snd s, snd y)) (exec_gpv ro (\<A>2 (fst s) ct) (snd s)))"

lemma lossless_rho_gen: "lossless_spmf rho_gen"
  by (simp add: rho_gen_def lossless_rcoef lossless_sampf lossless_coin_gen lossless_bk_gen)

lemma lossless_ro: "lossless_spmf (ro tab x)"
  by (simp add: ro_def lossless_rho_gen split: option.split)

lemma lossless_ro_at: "lossless_spmf (ro_at x0 \<rho> tab x)"
  by (simp add: ro_at_def lossless_ro)

lemma ro_keep:
  assumes "x \<noteq> x0" "x0 \<notin> dom s"
  shows "bind_spmf (ro s x) (keep (\<lambda>(y, s'). x0 \<notin> dom s')) = ro s x"
  using assms
  by (simp add: ro_def keep_def map_spmf_conv_bind_spmf bind_spmf_assoc split: option.split)

lemma stop_at:
  assumes "x0 \<notin> dom tab"
  shows "exec_gpv (ro_stop x0) A tab = bind_spmf (exec_gpv (ro_at x0 \<rho>) A tab) (keep (\<lambda>(a, s'). x0 \<notin> dom s'))"
  apply (rule exec_gpv_stop[where bad="\<lambda>s. x0 \<in> dom s"])
  subgoal for s x
    apply (cases "x = x0")
    subgoal by (simp add: ro_stop_def ro_at_def keep_def)
    subgoal by (simp add: ro_stop_def ro_at_def ro_keep)
    done
  subgoal for s x y s' by (auto simp add: ro_at_def ro_def split: if_split_asm option.split_asm)
  subgoal using assms .
  done

lemma stop_ro:
  assumes "x0 \<notin> dom tab"
  shows "exec_gpv (ro_stop x0) A tab = bind_spmf (exec_gpv ro A tab) (keep (\<lambda>(a, s'). x0 \<notin> dom s'))"
  apply (rule exec_gpv_stop[where bad="\<lambda>s. x0 \<in> dom s"])
  subgoal for s x
    apply (cases "x = x0")
    subgoal by (cases "s x0") (auto simp add: ro_stop_def ro_def keep_def bind_map_spmf o_def)
    subgoal by (simp add: ro_stop_def ro_keep)
    done
  subgoal for s x y s' by (auto simp add: ro_def split: option.split_asm)
  subgoal using assms .
  done

text \<open>Stage 2 against the real oracle and against an oracle independent of the challenge agree
  until the adversary asks the point (K, h), before or after the challenge.\<close>

lemma stage2_until_bad:
  fixes A :: "_ \<Rightarrow> (bool, _, _) gpv"
  assumes ll: "\<And>\<rho>. lossless_gpv \<I>_full (A \<rho>)"
  shows "\<bar>spmf (bind_spmf (sel tab x0) (\<lambda>\<rho>. map_spmf fst (exec_gpv (ro_at x0 \<rho>) (A \<rho>) tab))) True
         - spmf (bind_spmf rho_gen (\<lambda>\<rho>. map_spmf fst (exec_gpv ro (A \<rho>) tab))) True\<bar>
       \<le> spmf (bind_spmf rho_gen (\<lambda>\<rho>. map_spmf (\<lambda>y. x0 \<in> dom tab \<or> x0 \<in> dom (snd y)) (exec_gpv ro (A \<rho>) tab))) True"
proof -
  have l1: "lossless_spmf (exec_gpv ro (A \<rho>) s)" for \<rho> s
    by (rule lossless_exec_gpv[where \<I>=\<I>_full]) (simp_all add: ll lossless_ro)
  have l2: "lossless_spmf (exec_gpv (ro_at x0 \<rho>') (A \<rho>) s)" for \<rho> \<rho>' s
    by (rule lossless_exec_gpv[where \<I>=\<I>_full]) (simp_all add: ll lossless_ro_at)
  show ?thesis
  proof (cases "x0 \<in> dom tab")
    case True
    have "bind_spmf rho_gen (\<lambda>\<rho>. map_spmf (\<lambda>y. x0 \<in> dom tab \<or> x0 \<in> dom (snd y)) (exec_gpv ro (A \<rho>) tab))
        = map_spmf (\<lambda>_. True) (bind_spmf rho_gen (\<lambda>\<rho>. exec_gpv ro (A \<rho>) tab))"
      using True by (simp add: map_bind_spmf o_def)
    moreover have "lossless_spmf (bind_spmf rho_gen (\<lambda>\<rho>. exec_gpv ro (A \<rho>) tab))"
      by (simp add: lossless_rho_gen l1)
    ultimately have one: "spmf (bind_spmf rho_gen (\<lambda>\<rho>. map_spmf (\<lambda>y. x0 \<in> dom tab \<or> x0 \<in> dom (snd y)) (exec_gpv ro (A \<rho>) tab))) True = 1"
      by (simp add: lossless_true)
    have "\<bar>spmf X True - spmf Y True\<bar> \<le> 1" for X Y :: "bool spmf"
      using pmf_le_1[of X "Some True"] pmf_le_1[of Y "Some True"] pmf_nonneg[of X "Some True"] pmf_nonneg[of Y "Some True"]
      by linarith
    then show ?thesis unfolding one .
  next
    case False
    let ?g = "\<lambda>(a :: bool, s'). x0 \<notin> dom s'"
    define P where "P = bind_spmf rho_gen (\<lambda>\<rho>. exec_gpv (ro_at x0 \<rho>) (A \<rho>) tab)"
    define Q where "Q = bind_spmf rho_gen (\<lambda>\<rho>. exec_gpv ro (A \<rho>) tab)"
    have eq: "bind_spmf P (keep ?g) = bind_spmf Q (keep ?g)"
      unfolding P_def Q_def bind_spmf_assoc
      by (rule bind_spmf_cong[OF refl]) (simp add: stop_at[OF False, symmetric] stop_ro[OF False, symmetric])
    have lP: "lossless_spmf P" unfolding P_def by (simp add: lossless_rho_gen l2)
    have lQ: "lossless_spmf Q" unfolding Q_def by (simp add: lossless_rho_gen l1)
    have "\<bar>spmf (map_spmf fst P) True - spmf (map_spmf fst Q) True\<bar> \<le> spmf (map_spmf (\<lambda>x. \<not> ?g x) Q) True"
      by (rule until_bad[OF eq lP lQ])
    moreover have "sel tab x0 = rho_gen" using False by (cases "tab x0") (auto simp add: sel_def)
    ultimately show ?thesis using False by (simp add: P_def Q_def map_bind_spmf o_def split_def)
  qed
qed

text \<open>The fresh experiment with the wrapped adversary, written in the order of the game.\<close>

lemma hyb_rom_form:
  "hyb (\<lambda>_. False) (\<lambda>_. False) b (wrap1 \<A>1) (wrap2 \<A>2) D =
     bind_spmf (sampf (\<lambda>_. seed_gen) atoms) (\<lambda>sd.
     bind_spmf (exec_gpv ro (\<A>1 (pkf sd) (osd sd)) Map.empty) (\<lambda>z.
     bind_spmf (spmf_of_set UNIV) (\<lambda>K.
     bind_spmf rho_gen (\<lambda>\<rho>.
       if valid_msgs (fst (snd (fst z))) (fst (snd (snd (fst z)))) then
         bind_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (fst z)))) (enc_with (ek (pkf sd) (fst (fst z))) (fst (fst z)) K \<rho>
              (if b then fst (snd (fst z)) else fst (snd (snd (fst z)))))) (snd z))
           (\<lambda>y. return_spmf (D K (digest (header (formula, ek (pkf sd) (fst (fst z))) (fst (fst z)))) (fst y, snd z, snd y)))
       else return_pmf None))))"
proof -
  define enc0 where "enc0 = (\<lambda>P cn. mat P cn (\<lambda>_. undefined) (\<lambda>_. False))"
  define G where "G = (\<lambda>sd cn bk z K cf.
     post b (wrap2 \<A>2) D (pkf sd) bk
       (fst (fst z), fst (snd (fst z)), fst (snd (snd (fst z))), (snd (snd (snd (fst z))), snd z), K, cf)
       (wrapf (digest (header (formula, ek (pkf sd) (fst (fst z))) (fst (fst z)))) (enc0 (ek (pkf sd) (fst (fst z))) cn) (\<lambda>_. False)
          (FS.dist formula K cf)))"
  have mk: "mat P cn kr (\<lambda>_. False) = enc0 P cn" for P cn kr
    by (simp add: fun_eq_iff mat_def enc0_def)
  have lk: "lossless_spmf (sampf (\<lambda>_. kem_key_gen) ls)" by (simp add: lossless_sampf lossless_kem_key_gen)
  have L: "hyb (\<lambda>_. False) (\<lambda>_. False) b (wrap1 \<A>1) (wrap2 \<A>2) D =
     bind_spmf (sampf (\<lambda>_. seed_gen) atoms) (\<lambda>sd. bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn. bind_spmf bk_gen (\<lambda>bk.
       bind_spmf (exec_gpv ro (\<A>1 (pkf sd) (osd sd)) Map.empty) (\<lambda>z. bind_spmf (spmf_of_set UNIV) (\<lambda>K.
         bind_spmf (rcoef formula) (\<lambda>cf. G sd cn bk z K cf))))))"
    by (simp add: hyb_def pre_def wrap1_def G_def mk bind_spmf_assoc bind_map_spmf o_def split_def hv_def shv_def
        bind_spmf_const lossless_weight_spmfD[OF lk])
  have M: "bind_spmf (sampf (\<lambda>_. seed_gen) atoms) (\<lambda>sd. bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn. bind_spmf bk_gen (\<lambda>bk.
       bind_spmf (exec_gpv ro (\<A>1 (pkf sd) (osd sd)) Map.empty) (\<lambda>z. bind_spmf (spmf_of_set UNIV) (\<lambda>K.
         bind_spmf (rcoef formula) (\<lambda>cf. G sd cn bk z K cf))))))
     = bind_spmf (sampf (\<lambda>_. seed_gen) atoms) (\<lambda>sd.
       bind_spmf (exec_gpv ro (\<A>1 (pkf sd) (osd sd)) Map.empty) (\<lambda>z. bind_spmf (spmf_of_set UNIV) (\<lambda>K.
         bind_spmf (rcoef formula) (\<lambda>cf. bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn. bind_spmf bk_gen (\<lambda>bk. G sd cn bk z K cf))))))"
    by (rule bind_spmf_cong[OF refl]) (rule push_two)
  show ?thesis
    unfolding L M
    by (simp add: rho_gen_def G_def enc0_def post_def wrap2_def enc_with_def bind_spmf_assoc bind_map_spmf o_def split_def cong: if_cong)
qed

definition D_guess where "D_guess = (\<lambda>(K :: 'm \<Rightarrow> 'f) (h :: 'd) out. fst out)"

definition D_bad where
  "D_bad = (\<lambda>(K :: 'm \<Rightarrow> 'f) (h :: 'd) out. (K, h) \<in> dom (fst (snd out)) \<or> (K, h) \<in> dom (snd (snd out)))"

definition D_cap where
  "D_cap q = (\<lambda>(K :: 'm \<Rightarrow> 'f) (h :: 'd) out. (K, h) \<in> dom (fst (snd out)) \<union> dom (snd (snd out))
     \<and> finite (dom (fst (snd out)) \<union> dom (snd (snd out))) \<and> card (dom (fst (snd out)) \<union> dom (snd (snd out))) \<le> q)"

text \<open>Step 1: the game and the fresh experiment differ by at most the probability that the
  adversary asks the oracle at (K, h) in the fresh experiment.\<close>

theorem rom_until_bad:
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
  shows "\<bar>spmf (rom_game b \<A>1 \<A>2) True - spmf (hyb (\<lambda>_. False) (\<lambda>_. False) b (wrap1 \<A>1) (wrap2 \<A>2) D_guess) True\<bar>
       \<le> spmf (hyb (\<lambda>_. False) (\<lambda>_. False) b (wrap1 \<A>1) (wrap2 \<A>2) D_bad) True"
proof -
  have pt: "\<bar>spmf (bind_spmf (sel tab x0) (\<lambda>\<rho>. if v then map_spmf fst (exec_gpv (ro_at x0 \<rho>) (A \<rho>) tab) else return_pmf None)) True
          - spmf (bind_spmf rho_gen (\<lambda>\<rho>. if v then bind_spmf (exec_gpv ro (A \<rho>) tab) (\<lambda>y. return_spmf (fst y)) else return_pmf None)) True\<bar>
        \<le> spmf (bind_spmf rho_gen (\<lambda>\<rho>. if v then bind_spmf (exec_gpv ro (A \<rho>) tab) (\<lambda>y. return_spmf (x0 \<in> dom tab \<or> x0 \<in> dom (snd y))) else return_pmf None)) True"
    if "\<And>\<rho>. lossless_gpv \<I>_full (A \<rho>)" for tab x0 v and A :: "_ \<Rightarrow> (bool, _, _) gpv"
  proof (cases v)
    case True
    show ?thesis using stage2_until_bad[of A tab x0, OF that] True by (simp add: map_spmf_conv_bind_spmf)
  next
    case False
    then show ?thesis by simp
  qed
  show ?thesis
    unfolding hyb_rom_form rom_game_def D_guess_def D_bad_def
    by (simp cong: if_cong) (intro abs_bind_le pt ll)
qed

text \<open>Step 2: with at most q oracle points asked in any run, the bad event is the capped one.\<close>

lemma bad_le_cap:
  assumes qb: "\<And>sd z ct y. z \<in> set_spmf (exec_gpv ro (\<A>1 (pkf sd) (osd sd)) Map.empty)
      \<Longrightarrow> y \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
  shows "spmf (hyb (\<lambda>_. False) (\<lambda>_. False) b (wrap1 \<A>1) (wrap2 \<A>2) D_bad) True
       \<le> spmf (hyb (\<lambda>_. False) (\<lambda>_. False) b (wrap1 \<A>1) (wrap2 \<A>2) (D_cap q)) True"
proof -
  have pt: "spmf (if v then bind_spmf E (\<lambda>y. return_spmf (P y)) else return_pmf None) True
        \<le> spmf (if v then bind_spmf E (\<lambda>y. return_spmf (P' y)) else return_pmf None) True"
    if "\<And>y. y \<in> set_spmf E \<Longrightarrow> P y \<Longrightarrow> P' y" for v E and P P' :: "_ \<Rightarrow> bool"
  proof (cases v)
    case True
    have "spmf (bind_spmf E (\<lambda>y. return_spmf (P y))) True \<le> spmf (bind_spmf E (\<lambda>y. return_spmf (P' y))) True"
    proof (rule spmf_bind_mono)
      fix y assume "y \<in> set_spmf E"
      then show "spmf (return_spmf (P y)) True \<le> spmf (return_spmf (P' y)) True"
        using that[of y] by (cases "P y") simp_all
    qed
    then show ?thesis using True by simp
  next
    case False
    then show ?thesis by simp
  qed
  show ?thesis
    unfolding hyb_rom_form D_bad_def D_cap_def
    apply (intro spmf_bind_mono pt)
    apply (frule (1) qb)
    apply auto
    done
qed

definition rom_adv where
  "rom_adv \<A>1 \<A>2 = \<bar>spmf (rom_game True \<A>1 \<A>2) True - spmf (rom_game False \<A>1 \<A>2) True\<bar>"

text \<open>
  Static secrecy of construction A in the random-oracle model. For every opened set that does
  not satisfy the formula, every lossless adversary that asks at most q oracle points in any
  run has advantage at most: the fresh-randomness bound (per leaf and bit one IND-CPA and one
  mask term, plus one body term), plus the same per-leaf terms for the reductions that test
  whether (K, h) was asked, plus 2q divided by the number of message keys.
\<close>

definition rom_bound where
  "rom_bound q \<A>1 \<A>2 =
     (\<Sum>i<length ls. step_adv i True (wrap1 \<A>1) (wrap2 \<A>2) D_guess)
       + (\<Sum>i<length ls. step_adv i False (wrap1 \<A>1) (wrap2 \<A>2) D_guess)
       + aead_adv (aead_red1 (Hp (length ls)) (Hp (length ls)) (wrap1 \<A>1)) (aead_red2 (wrap2 \<A>2) D_guess)
       + (\<Sum>i<length ls. step_adv i True (wrap1 \<A>1) (wrap2 \<A>2) (D_cap q))
       + (\<Sum>i<length ls. step_adv i False (wrap1 \<A>1) (wrap2 \<A>2) (D_cap q))
       + 2 * (real q / real CARD('m \<Rightarrow> 'f))"

theorem rom_secrecy:
  assumes ll: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and qb: "\<And>sd z ct y. z \<in> set_spmf (exec_gpv ro (\<A>1 (pkf sd) (osd sd)) Map.empty)
      \<Longrightarrow> y \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
  shows "rom_adv \<A>1 \<A>2
     \<le> (\<Sum>i<length ls. step_adv i True (wrap1 \<A>1) (wrap2 \<A>2) D_guess)
       + (\<Sum>i<length ls. step_adv i False (wrap1 \<A>1) (wrap2 \<A>2) D_guess)
       + aead_adv (aead_red1 (Hp (length ls)) (Hp (length ls)) (wrap1 \<A>1)) (aead_red2 (wrap2 \<A>2) D_guess)
       + (\<Sum>i<length ls. step_adv i True (wrap1 \<A>1) (wrap2 \<A>2) (D_cap q))
       + (\<Sum>i<length ls. step_adv i False (wrap1 \<A>1) (wrap2 \<A>2) (D_cap q))
       + 2 * (real q / real CARD('m \<Rightarrow> 'f))"
proof -
  let ?W1 = "wrap1 \<A>1" and ?W2 = "wrap2 \<A>2"
  have g: "spmf (map_spmf (\<lambda>K. D_cap q K h out) (spmf_of_set UNIV)) True \<le> real q / real CARD('m \<Rightarrow> 'f)" for h out
  proof (cases "finite (dom (fst (snd out)) \<union> dom (snd (snd out))) \<and> card (dom (fst (snd out)) \<union> dom (snd (snd out))) \<le> q")
    case True
    then show ?thesis using guess_bound[of "dom (fst (snd out)) \<union> dom (snd (snd out))" q h] by (simp add: D_cap_def)
  next
    case False
    then have "(\<lambda>K. D_cap q K h out) = (\<lambda>K. False)" by (auto simp add: D_cap_def)
    moreover have "spmf (map_spmf (\<lambda>K :: 'm \<Rightarrow> 'f. False) (spmf_of_set UNIV)) True = 0"
      by (simp add: spmf_pred_conv_measure)
    ultimately show ?thesis by simp
  qed
  note uT = rom_until_bad[where b=True and ?\<A>1.0=\<A>1 and ?\<A>2.0=\<A>2, OF ll]
    and uF = rom_until_bad[where b=False and ?\<A>1.0=\<A>1 and ?\<A>2.0=\<A>2, OF ll]
  have cT: "spmf (hyb (\<lambda>_. False) (\<lambda>_. False) True ?W1 ?W2 D_bad) True
      \<le> spmf (hyb (\<lambda>_. False) (\<lambda>_. False) True ?W1 ?W2 (D_cap q)) True"
    by (rule bad_le_cap) (erule (1) qb)
  have cF: "spmf (hyb (\<lambda>_. False) (\<lambda>_. False) False ?W1 ?W2 D_bad) True
      \<le> spmf (hyb (\<lambda>_. False) (\<lambda>_. False) False ?W1 ?W2 (D_cap q)) True"
    by (rule bad_le_cap) (erule (1) qb)
  note kT = fresh_key_hidden[where D="D_cap q" and b=True and \<epsilon>="real q / real CARD('m \<Rightarrow> 'f)"
      and ?\<A>1.0="?W1" and ?\<A>2.0="?W2", OF g]
  note kF = fresh_key_hidden[where D="D_cap q" and b=False and \<epsilon>="real q / real CARD('m \<Rightarrow> 'f)"
      and ?\<A>1.0="?W1" and ?\<A>2.0="?W2", OF g]
  note f = fresh_secrecy_general[of ?W1 ?W2 D_guess]
  show ?thesis unfolding rom_adv_def using uT uF cT cF kT kF f by linarith
qed

text \<open>
  Rogue keys. The theorem above already covers corrupted members who register keys of their own
  choice: the keys at the atoms in \<open>rogue\<close> are \<open>rkeys ctx\<close>, chosen by stage 1 after it has seen
  every honest key and opened seed. Secrecy then needs exactly two things. First, the opened
  set, rogue atoms included, does not satisfy the formula (@{thm [source] unauthorized} with
  @{thm [source] rogue_opened}); this is where privacy of the sharing is used. Second, IND-CPA
  and the mask at the honest leaves only: every term of an opened or rogue leaf is zero.
\<close>

corollary rom_secrecy_bound:
  assumes "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and "\<And>sd z ct y. z \<in> set_spmf (exec_gpv ro (\<A>1 (pkf sd) (osd sd)) Map.empty)
      \<Longrightarrow> y \<in> set_spmf (exec_gpv ro (\<A>2 (snd (snd (snd (fst z)))) ct) (snd z))
      \<Longrightarrow> finite (dom (snd z) \<union> dom (snd y)) \<and> card (dom (snd z) \<union> dom (snd y)) \<le> q"
  shows "rom_adv \<A>1 \<A>2 \<le> rom_bound q \<A>1 \<A>2"
  unfolding rom_bound_def by (rule rom_secrecy[OF assms])

lemma rogue_leaf_free:
  assumes "i < length ls" "atom_at formula (ls ! i) \<in> rogue"
  shows "step_adv i b \<A>1 \<A>2 D = 0"
proof -
  have "\<not> hon (ls ! i)" using assms(2) rogue_opened by (auto simp add: hon_def)
  then show ?thesis by (rule step_adv_opened)
qed

end

end
