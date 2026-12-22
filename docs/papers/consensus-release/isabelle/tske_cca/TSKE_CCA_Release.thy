theory TSKE_CCA_Release
  imports TSKE_CCA TSKE_Release.TSKE_Release Threshold_MLKEM_Release.ROM_Release
begin

text \<open>
  The release theorem of \<open>TSKE_Release\<close> with the Fujisaki-Okamoto KEM, in the classical
  random-oracle model, chained with the IND-CCA bound of \<open>TSKE_CCA\<close>.

  The release theorems of \<open>Threshold_Release\<close>, \<open>Coupled_Release\<close> and \<open>TSKE_Release\<close> are for a
  fixed KEM. Here the KEM is the Fujisaki-Okamoto construction over a hash G, G is a random
  function, and the adversary may query it. For every fixed G the release theorem applies; the
  reduction to single-key IND-CCA has to decapsulate for the slots it made itself, and for
  that it must ask G (at the message it decrypts). \<open>rel_red\<close> is that reduction as an oracle
  algorithm. Where the reduction of \<open>Threshold_Release\<close> gives up by
  failing, \<open>rel_red\<close> raises a flag and answers False at the end, so that it terminates
  whenever the adversary does.

  Key generation is the ideal functionality of \<open>Threshold_Release\<close> (one key pair per slot
  from the given key generation, shared by a trusted dealer). Nothing here is about the
  dealing protocol.
\<close>

section \<open>A construction that asks the hash itself\<close>

definition passH :: "('s \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's, 'q2 + 'x, 'r2 + 'z) gpv) \<Rightarrow> 's \<Rightarrow> 'q + 'x \<Rightarrow> (('r + 'z) \<times> 's, 'q2 + 'x, 'r2 + 'z) gpv" where
  "passH C s q = (case q of
       Inl q' \<Rightarrow> map_gpv (apfst Inl) id (C s q')
     | Inr x \<Rightarrow> Pause (Inr x) (\<lambda>r. case r of Inr z \<Rightarrow> Done (Inr z, s) | Inl _ \<Rightarrow> Fail))"

lemma plossless_passH:
  assumes "\<And>s q. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (C s q)"
  shows "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (passH C s q)"
  by (cases q) (auto simp add: passH_def assms)

lemma results_passH:
  "results_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (passH C s q) \<subseteq> responses_\<I> (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) q \<times> UNIV"
  by (cases q) (auto simp add: passH_def)

text \<open>Counting: decapsulation queries of the release game and of the protocol game.\<close>

definition is_rdec :: "('slot, 'c) rquery + 'x \<Rightarrow> bool" where "is_rdec q = (\<exists>s c. q = Inl (QDecaps s c))"
definition is_pdec :: "('ev, 'slot, 'c) pquery + 'x \<Rightarrow> bool" where "is_pdec q = (\<exists>s c. q = Inl (PDecaps s c))"

lemma ibb_bind_Done:
  assumes "interaction_bounded_by P gpv bnd"
  shows "interaction_bounded_by P (gpv \<bind> (\<lambda>x. Done (f x))) bnd"
  using interaction_bounded_by_map_gpv_id[where f=f, OF assms] by (simp add: map_gpv_conv_bind id_def)

text \<open>Embedding the answers and the state of a release game into those of the game whose
  ciphertexts and keys carry a second summand (used below for hash queries that are presented
  as decapsulation queries).\<close>

definition up_ans :: "('ek, 'dk, 'sh, 'c, 'k) ranswer \<Rightarrow> ('ek, 'dk, 'sh, 'c + 'x, 'k + 'z) ranswer" where
  "up_ans = map_ranswer id id id Inl Inl"

definition up_st :: "('slot, 'c) rstate \<Rightarrow> ('slot, 'c + 'x) rstate" where
  "up_st st = \<lparr>rcorrupted = rcorrupted st, rvoted = rvoted st, rreleased = rreleased st,
     rchal = map_option (\<lambda>sc. (fst sc, Inl (snd sc))) (rchal st)\<rparr>"

lemma up_st_sel [simp]:
  "rcorrupted (up_st st) = rcorrupted st" "rvoted (up_st st) = rvoted st" "rreleased (up_st st) = rreleased st"
  by (simp_all add: up_st_def)

lemma up_st_upd [simp]:
  "(up_st st)\<lparr>rcorrupted := X\<rparr> = up_st (st\<lparr>rcorrupted := X\<rparr>)"
  "(up_st st)\<lparr>rvoted := Y\<rparr> = up_st (st\<lparr>rvoted := Y\<rparr>)"
  "(up_st st)\<lparr>rreleased := Z\<rparr> = up_st (st\<lparr>rreleased := Z\<rparr>)"
  "(up_st st)\<lparr>rchal := Some (s, Inl c)\<rparr> = up_st (st\<lparr>rchal := Some (s, c)\<rparr>)"
  by (simp_all add: up_st_def)

lemma up_st_chal [simp]:
  "(rchal (up_st st) = None) = (rchal st = None)"
  "(rchal (up_st st) = Some (s, Inl c)) = (rchal st = Some (s, c))"
  "rchal (up_st st) \<noteq> Some (s, Inr x)"
  "(\<forall>c2. rchal (up_st st) \<noteq> Some (s, c2)) = (\<forall>c. rchal st \<noteq> Some (s, c))"
  by (cases "rchal st"; auto simp add: up_st_def)+

lemma up_st_rinit [simp]: "up_st rinit = rinit"
  by (simp add: up_st_def rinit_def)

text \<open>The KEM that the assumptions of the release locales are stated with: they do not
  mention encapsulation or decapsulation.\<close>

definition no_encaps :: "'pk \<Rightarrow> ('c \<times> 'key) spmf" where "no_encaps = (\<lambda>_. return_pmf None)"
definition no_decaps :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'c \<Rightarrow> 'key option" where "no_decaps = (\<lambda>_ _ _. None)"
definition no_key :: "'key spmf" where "no_key = return_pmf None"

section \<open>The release game with a Fujisaki-Okamoto KEM and a random oracle\<close>

text \<open>
  The level of \<open>Threshold_Release\<close>: any adversary of the release game that may also query
  the hash. This is the statement to use under any theorem whose right-hand side is the release
  game or the IND-CCA game of locale \<open>kem\<close> for a fixed KEM (\<open>Coupled_Release\<close> below; the
  composed generation-and-release theorem of \<open>TSKE_Compose\<close>).
\<close>

locale fo_release =
  S: fo_scheme keygen enc dec dg kgen cgen +
  T0: threshold_release keygen "no_encaps :: 'pk \<Rightarrow> ('c \<times> 'key) spmf" "no_decaps :: 'pk \<Rightarrow> 'sk \<Rightarrow> 'c \<Rightarrow> 'key option"
    "no_key :: 'key spmf" n d share slot_list
  for keygen :: "('pk \<times> 'sk) spmf"
    and enc :: "'pk \<Rightarrow> 'msg::finite \<Rightarrow> 'coins \<Rightarrow> 'c"
    and dec :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'c \<Rightarrow> 'msg"
    and dg :: "'pk \<Rightarrow> 'dg::finite"
    and kgen :: "'key pmf"
    and cgen :: "'coins pmf"
    and n d :: nat
    and share :: "'sk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list"
begin

text \<open>The reduction's oracle for a guessed slot g, as a construction over the single-key
  IND-CCA oracle (left) and the hash (right). Decapsulation for another slot decrypts with that
  slot's key, asks the hash at the result and compares. Giving up raises the flag.\<close>

definition red_tot :: "'slot \<Rightarrow> ('slot \<rightharpoonup> ('pk \<times> 'sk \<times> 'sh list)) \<Rightarrow> (('slot, 'c) rstate \<times> (nat \<rightharpoonup> 'sh)) \<times> bool \<Rightarrow> ('slot, 'c) rquery
    \<Rightarrow> (('pk, 'sk, 'sh, 'c, 'key) ranswer \<times> (('slot, 'c) rstate \<times> (nat \<rightharpoonup> 'sh)) \<times> bool, 'c cca_call + 'dg \<times> 'msg, ('c, 'key) cca_ret + 'key \<times> 'coins) gpv" where
  "red_tot g K = (\<lambda>(stL, dead) q. if dead then Done (ARefused, (stL, True)) else
     (case q of
        QDecaps s c \<Rightarrow>
          if s = g \<and> rchal (fst stL) \<noteq> Some (s, c) then
            Pause (Inl (CDecaps c)) (\<lambda>r. Done (case r of Inl (RDec x) \<Rightarrow> (ADec x, (stL, False)) | _ \<Rightarrow> (ARefused, (stL, True))))
          else if s \<in> set slot_list \<and> rchal (fst stL) \<noteq> Some (s, c) then
            Pause (Inr (dg (T0.ek_of K s), dec (T0.ek_of K s) (T0.dk_of K s) c)) (\<lambda>r. Done (case r of
                Inr v \<Rightarrow> (ADec (if enc (T0.ek_of K s) (dec (T0.ek_of K s) (T0.dk_of K s) c) (snd v) = c then Some (fst v) else None), (stL, False))
              | Inl _ \<Rightarrow> (ARefused, (stL, True))))
          else Done (ARefused, (stL, False))
      | QChallenge s \<Rightarrow>
          if s = g \<and> rchal (fst stL) = None \<and> s \<in> set slot_list \<and> s \<notin> rreleased (fst stL) \<and> card (T0.opened (fst stL) s) \<le> d then
            Pause (Inl CChallenge) (\<lambda>r. Done (case r of
                Inl (RChal c k) \<Rightarrow> (AChal c k, (((fst stL)\<lparr>rchal := Some (s, c)\<rparr>, snd stL), False))
              | _ \<Rightarrow> (ARefused, (stL, True))))
          else lift_spmf (soft (T0.game_oracle True (Some g) True K stL q) stL)
      | _ \<Rightarrow> lift_spmf (soft (T0.game_oracle True (Some g) True K stL q) stL)))"

lemma red_tot_dead: "red_tot g K (stL, True) q = Done (ARefused, (stL, True))"
  by (simp add: red_tot_def)

text \<open>The IND-CCA adversary for a release adversary with hash access: guess the slot, make
  every other slot's keys, run the adversary; answer False if it gave up.\<close>

definition rel_red :: "(bool, ('slot, 'c) rquery + 'dg \<times> 'msg, ('pk, 'sk, 'sh, 'c, 'key) ranswer + 'key \<times> 'coins) gpv
    \<Rightarrow> 'pk \<Rightarrow> (bool, 'c cca_call + 'dg \<times> 'msg, ('c, 'key) cca_ret + 'key \<times> 'coins) gpv" where
  "rel_red \<A> ek = do {
     g \<leftarrow> lift_spmf (spmf_of_set (set slot_list));
     K \<leftarrow> lift_spmf T0.f_keygen;
     (b', st) \<leftarrow> inline (passH (red_tot g (K(g \<mapsto> (ek, undefined, undefined))))) \<A> ((rinit, Map.empty), False);
     Done (b' \<and> \<not> snd st) }"

lemma rel_red_exec:
  "exec_gpv (plus_oracle Q (hO G)) (rel_red \<A> ek) s
   = spmf_of_set (set slot_list) \<bind> (\<lambda>g. T0.f_keygen \<bind> (\<lambda>K.
       exec_gpv (plus_oracle Q (hO G)) (inline (passH (red_tot g (K(g \<mapsto> (ek, undefined, undefined))))) \<A> ((rinit, Map.empty), False)) s
         \<bind> (\<lambda>x. return_spmf (fst (fst x) \<and> \<not> snd (snd (fst x)), snd x))))"
  by (simp add: rel_red_def exec_gpv_bind_lift_spmf exec_gpv_bind split_def)

context
  fixes G :: "'dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins"
begin

interpretation T: threshold_release keygen "S.encaps G" "S.decaps G" "spmf_of_pmf kgen" n d share slot_list
  by unfold_locales
     (rule T0.distinct_slots T0.slots_nonempty T0.lossless_keygen T0.lossless_share T0.finite_shares
      | erule (2) T0.shares_uniform)+

text \<open>For a fixed G: the release game on the adversary with its hash queries answered, the
  single-key IND-CCA game, and the reduction of the release theorem.\<close>

definition relG where "relG b \<A> = T.release_game b (with_h G \<A>)"
definition ccaG where "ccaG b \<R> = T.cca_game b \<R>"
definition redG where "redG \<A> = T.release_reduction (with_h G \<A>)"

lemma relG_exact:
  "spmf (relG True \<A>) True - spmf (relG False \<A>) True
   = length slot_list * (spmf (ccaG True (redG \<A>)) True - spmf (ccaG False (redG \<A>)) True)"
  unfolding relG_def ccaG_def redG_def by (rule T.release_exact)

lemma game_indep:
  assumes "\<And>s c. q \<noteq> QDecaps s c"
    and "\<And>s. q = QChallenge s \<Longrightarrow> s \<noteq> g \<or> \<not> (rchal (fst stL) = None \<and> s \<in> set slot_list \<and> s \<notin> rreleased (fst stL) \<and> card (T0.opened (fst stL) s) \<le> d)"
  shows "T.game_oracle b (Some g) lz K stL q = T0.game_oracle b (Some g) lz K stL q"
  using assms by (cases q) auto

lemma red_tot_step:
  "exec_gpv Q (T.red_oracle g K stL q) s = exec_gpv (plus_oracle Q (hO G)) (red_tot g K (stL, False) q) s \<bind> unflag"
proof -
  let ?p = "T0.game_oracle True (Some g) True K stL q"
  have dflt: "exec_gpv (plus_oracle Q (hO G)) (lift_spmf (soft ?p stL)) s \<bind> unflag = exec_gpv Q (lift_spmf ?p) s"
  proof -
    have "exec_gpv (plus_oracle Q (hO G)) (lift_spmf (soft ?p stL)) s \<bind> unflag = soft ?p stL \<bind> (\<lambda>x. unflag (x, s))"
      by (simp add: bind_spmf_assoc)
    also have "\<dots> = ?p \<bind> (\<lambda>x. return_spmf (x, s))"
      by (rule soft_bind) (simp_all add: unflag_def)
    finally show ?thesis by simp
  qed
  let ?fd = "\<exists>c. q = QDecaps g c \<and> rchal (fst stL) \<noteq> Some (g, c)"
  let ?fc = "q = QChallenge g \<and> rchal (fst stL) = None \<and> g \<in> set slot_list \<and> g \<notin> rreleased (fst stL) \<and> card (T0.opened (fst stL) g) \<le> d"
  let ?od = "\<exists>s c. q = QDecaps s c \<and> \<not> (s = g \<and> rchal (fst stL) \<noteq> Some (s, c))"
  consider ?fd | ?fc | ?od | "\<not> ?fd \<and> \<not> ?fc \<and> \<not> ?od" by blast
  then show ?thesis
  proof cases
    case 1
    then obtain c where q: "q = QDecaps g c" and ne: "rchal (fst stL) \<noteq> Some (g, c)" by blast
    show ?thesis unfolding q using ne
      by (auto simp add: red_tot_def unflag_def bind_spmf_assoc bind_map_spmf o_def split_def apfst_def map_prod_def
            intro!: bind_spmf_cong split: cca_ret.split)
  next
    case 2
    then have q: "q = QChallenge g" by simp
    show ?thesis unfolding q using 2
      by (auto simp add: red_tot_def unflag_def bind_spmf_assoc bind_map_spmf o_def split_def apfst_def map_prod_def
            intro!: bind_spmf_cong split: cca_ret.split)
  next
    case 3
    then obtain sl c where q: "q = QDecaps sl c" and nd: "\<not> (sl = g \<and> rchal (fst stL) \<noteq> Some (sl, c))" by blast
    show ?thesis unfolding q using nd
      by (auto simp add: red_tot_def unflag_def hO_def S.decaps_def Let_def bind_spmf_assoc split_def)
  next
    case 4
    have r1: "T.red_oracle g K stL q = lift_spmf (T.game_oracle True (Some g) True K stL q)"
      using 4 by (cases q) (auto simp del: T.game_oracle.simps)
    have r0: "T.game_oracle True (Some g) True K stL q = ?p"
      using 4 by (intro game_indep) auto
    have r2: "red_tot g K (stL, False) q = lift_spmf (soft ?p stL)"
      unfolding red_tot_def using 4 by (cases q) (auto simp del: T0.game_oracle.simps)
    show ?thesis unfolding r1 r0 r2 dflt ..
  qed
qed

text \<open>Run against any single-key oracle, the failing reduction oracle on an adversary whose
  hash queries are answered by G is the marking one with the hash as an oracle, the marked
  runs discarded.\<close>

lemma red_tot_exec:
  fixes Q :: "'qs \<Rightarrow> 'c cca_call \<Rightarrow> (('c, 'key) cca_ret \<times> 'qs) spmf"
  shows "exec_gpv Q (inline (T.red_oracle g K) (with_h G \<G>) st0) s
       = exec_gpv (plus_oracle Q (hO G)) (inline (passH (red_tot g K)) \<G> (st0, False)) s \<bind> unflag"
proof -
  define Cf where "Cf = plus_oracle (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv Q (T.red_oracle g K s' y) s)) (hO G)"
  define Ct where "Ct = (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv (plus_oracle Q (hO G)) (passH (red_tot g K) s' y) s))"
  define proj where "proj = (\<lambda>t :: ((('slot, 'c) rstate \<times> (nat \<rightharpoonup> 'sh)) \<times> bool) \<times> 'qs. (fst (fst t), snd t))"
  define bad where "bad = (\<lambda>t :: ((('slot, 'c) rstate \<times> (nat \<rightharpoonup> 'sh)) \<times> bool) \<times> 'qs. snd (fst t))"
  have step: "Cf (proj t) q = Ct t q \<bind> (\<lambda>(a, t'). if bad t' then return_pmf None else return_spmf (a, proj t'))"
    if nb: "\<not> bad t" for t q
  proof -
    obtain st sx where t: "t = ((st, False), sx)" using nb by (cases t) (auto simp add: bad_def)
    show ?thesis
    proof (cases q)
      case (Inl q')
      show ?thesis unfolding Inl t Cf_def Ct_def
        by (auto simp add: proj_def red_tot_step[of Q g K st q' sx] passH_def exec_gpv_map_gpv_id map_spmf_conv_bind_spmf
              bind_spmf_assoc split_def apfst_def map_prod_def unflag_def bad_def intro!: bind_spmf_cong)
    next
      case (Inr x)
      show ?thesis unfolding Inr t Cf_def Ct_def
        by (simp add: proj_def bad_def passH_def hO_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def apfst_def map_prod_def)
    qed
  qed
  have sticky: "bad t'" if bt: "bad t" and mem: "(a, t') \<in> set_spmf (Ct t q)" for t q a t'
  proof -
    obtain st sx where t: "t = ((st, True), sx)" using bt by (cases t) (auto simp add: bad_def)
    show ?thesis using mem unfolding t Ct_def
      by (cases q) (auto simp add: passH_def red_tot_dead bad_def hO_def)
  qed
  have "exec_gpv Cf \<G> (proj ((st0, False), s))
      = exec_gpv Ct \<G> ((st0, False), s) \<bind> (\<lambda>(a, t'). if bad t' then return_pmf None else return_spmf (a, proj t'))"
  proof (rule exec_gpv_flag[where bad=bad and proj=proj])
    show "Cf (proj t) q = Ct t q \<bind> (\<lambda>(a, t'). if bad t' then return_pmf None else return_spmf (a, proj t'))"
      if "\<not> bad t" for t q using that by (rule step)
    show "bad t'" if "bad t" "(a, t') \<in> set_spmf (Ct t q)" for t q a t' using that by (rule sticky)
    show "\<not> bad ((st0, False), s)" by (simp add: bad_def)
  qed
  then have e: "exec_gpv Cf \<G> (st0, s)
      = exec_gpv Ct \<G> ((st0, False), s) \<bind> (\<lambda>(a, t'). if bad t' then return_pmf None else return_spmf (a, proj t'))"
    by (simp add: proj_def)
  show ?thesis
    unfolding exec_gpv_inline exec_with_h Cf_def[symmetric] Ct_def[symmetric] e
    unfolding map_spmf_conv_bind_spmf bind_spmf_assoc
    by (rule bind_spmf_cong[OF refl]) (auto simp add: unflag_def bad_def proj_def)
qed

lemma redG_exec:
  "exec_gpv Q (redG \<A> ek) s
   = spmf_of_set (set slot_list) \<bind> (\<lambda>g. T0.f_keygen \<bind> (\<lambda>K.
       exec_gpv (plus_oracle Q (hO G)) (inline (passH (red_tot g (K(g \<mapsto> (ek, undefined, undefined))))) \<A> ((rinit, Map.empty), False)) s
         \<bind> unflag \<bind> (\<lambda>x. return_spmf (fst (fst x), snd x))))"
proof -
  have fk: "T.f_keygen = T0.f_keygen"
    by (simp add: T.f_keygen_def T0.f_keygen_def T.key_and_shares_def T0.key_and_shares_def)
  have "exec_gpv Q (redG \<A> ek) s
      = spmf_of_set (set slot_list) \<bind> (\<lambda>g. T0.f_keygen \<bind> (\<lambda>K.
          exec_gpv Q (inline (T.red_oracle g (K(g \<mapsto> (ek, undefined, undefined)))) (with_h G \<A>) (rinit, Map.empty)) s
            \<bind> (\<lambda>x. return_spmf (fst (fst x), snd x))))"
    unfolding redG_def T.release_reduction_def
    by (subst fk) (simp add: exec_gpv_bind_lift_spmf exec_gpv_bind split_def)
  then show ?thesis by (simp only: red_tot_exec)
qed

lemma red_mass:
  "spmf (map_spmf fst (exec_gpv Q (redG \<A> ek) s)) True
   = spmf (map_spmf fst (exec_gpv (plus_oracle Q (hO G)) (rel_red \<A> ek) s)) True"
  unfolding redG_exec rel_red_exec map_spmf_conv_bind_spmf bind_spmf_assoc
  by (intro spmf_bind_pointwise) (auto simp add: unflag_def)

lemma ccaG_red: "spmf (ccaG b (redG \<A>)) True = spmf (ccaG b (\<lambda>ek. with_h G (rel_red \<A> ek))) True"
proof -
  have f: "T.cca_game b R = keygen \<bind> (\<lambda>ks. map_spmf fst (exec_gpv (T.cca_oracle b (fst ks) (snd ks)) (R (fst ks)) None))" for R
    by (simp add: T.cca_game_def split_def map_spmf_conv_bind_spmf)
  show ?thesis unfolding ccaG_def f exec_with_h by (intro spmf_bind_pointwise) (rule red_mass)
qed

end

text \<open>\<open>rom_release_game\<close>: G is drawn, and the adversary plays the release game of
  \<open>Threshold_Release\<close> with the Fujisaki-Okamoto KEM over G; it may query G at any time.\<close>

definition rom_release_game :: "bool
    \<Rightarrow> (bool, ('slot, 'c) rquery + 'dg \<times> 'msg, ('pk, 'sk, 'sh, 'c, 'key) ranswer + 'key \<times> 'coins) gpv \<Rightarrow> bool spmf" where
  "rom_release_game b \<A> = rand_fun (pair_pmf kgen cgen) Map.empty \<bind> (\<lambda>G. relG G b \<A>)"

definition rom_release_adv :: "(bool, ('slot, 'c) rquery + 'dg \<times> 'msg, ('pk, 'sk, 'sh, 'c, 'key) ranswer + 'key \<times> 'coins) gpv \<Rightarrow> real" where
  "rom_release_adv \<A> = \<bar>spmf (rom_release_game True \<A>) True - spmf (rom_release_game False \<A>) True\<bar>"

text \<open>The exact step: the signed difference of the release game in the random-oracle model is
  the number of slots times the signed difference of the KEM's IND-CCA game in the
  random-oracle model, against the explicit oracle adversary \<open>rel_red \<A>\<close>.\<close>

theorem rom_release_exact:
  "spmf (rom_release_game True \<A>) True - spmf (rom_release_game False \<A>) True
   = length slot_list * (spmf (S.rom_cca True (rel_red \<A>)) True - spmf (S.rom_cca False (rel_red \<A>)) True)"
proof -
  have m: "spmf (rand_fun (pair_pmf kgen cgen) Map.empty \<bind> (\<lambda>G. ccaG G b (redG G \<A>))) True = spmf (S.rom_cca b (rel_red \<A>)) True" for b
    unfolding S.rom_cca_def ccaG_def by (intro spmf_bind_pointwise) (rule ccaG_red[unfolded ccaG_def])
  have "spmf (rom_release_game True \<A>) True - spmf (rom_release_game False \<A>) True
      = length slot_list * (spmf (rand_fun (pair_pmf kgen cgen) Map.empty \<bind> (\<lambda>G. ccaG G True (redG G \<A>))) True
          - spmf (rand_fun (pair_pmf kgen cgen) Map.empty \<bind> (\<lambda>G. ccaG G False (redG G \<A>))) True)"
    unfolding rom_release_game_def by (rule spmf_bind_diff) (rule relG_exact)
  then show ?thesis by (simp only: m)
qed

theorem rom_release_secure:
  "rom_release_adv \<A> \<le> length slot_list * S.rom_cca_adv (rel_red \<A>)"
  unfolding rom_release_adv_def S.rom_cca_adv_def rom_release_exact by (simp add: abs_mult)

subsection \<open>The reduction ends when the adversary does\<close>

lemma red_tot_plossless: "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (red_tot g K sd q)"
  by (cases sd; cases q) (auto simp add: red_tot_def)

theorem rel_red_plossless:
  assumes "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (rel_red \<A> ek)"
proof -
  have lf: "lossless_spmf T0.f_keygen"
    by (simp add: T0.f_keygen_def lossless_iid T0.lossless_key_and_shares)
  have inl: "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (inline (passH (red_tot g K)) \<A> st)" for g K st
    using assms
    by (rule plossless_inline) (simp_all add: plossless_passH red_tot_plossless results_passH WT_gpv_full_plus)
  show ?thesis
    by (auto simp add: rel_red_def split_def T0.slots_nonempty lf inl intro!: pgen_lossless_gpv_bindI)
qed

subsection \<open>The reduction's queries\<close>

lemma red_tot_hash_1: "interaction_bounded_by is_hash (red_tot g K sd q) 1"
  by (cases sd; cases q) (auto simp add: red_tot_def is_hash_def)

lemma red_tot_hash_0: "(\<And>s c. q \<noteq> QDecaps s c) \<Longrightarrow> interaction_bounded_by is_hash (red_tot g K sd q) 0"
  by (cases sd; cases q) (auto simp add: red_tot_def is_hash_def)

lemma red_tot_dec_1: "interaction_bounded_by is_dec (red_tot g K sd q) 1"
  by (cases sd; cases q) (auto simp add: red_tot_def is_dec_def)

lemma red_tot_dec_0: "(\<And>s c. q \<noteq> QDecaps s c) \<Longrightarrow> interaction_bounded_by is_dec (red_tot g K sd q) 0"
  by (cases sd; cases q) (auto simp add: red_tot_def is_dec_def)

lemma passH_hash:
  "interaction_bounded_by is_hash (passH (red_tot g K) sd q) (if is_hash q \<or> is_rdec q then 1 else 0)"
proof (cases q)
  case (Inl rq)
  show ?thesis unfolding Inl passH_def
    by (cases "\<exists>s c. rq = QDecaps s c")
       (auto simp add: is_hash_def is_rdec_def intro!: interaction_bounded_by_map_gpv_id red_tot_hash_1 red_tot_hash_0)
next
  case (Inr x)
  show ?thesis unfolding Inr passH_def by (simp add: is_hash_def split: sum.split)
qed

lemma passH_dec:
  "interaction_bounded_by is_dec (passH (red_tot g K) sd q) (if is_rdec q then 1 else 0)"
proof (cases q)
  case (Inl rq)
  show ?thesis unfolding Inl passH_def
    by (cases "\<exists>s c. rq = QDecaps s c")
       (auto simp add: is_rdec_def intro!: interaction_bounded_by_map_gpv_id red_tot_dec_1 red_tot_dec_0)
next
  case (Inr x)
  show ?thesis unfolding Inr passH_def by (simp add: is_dec_def is_rdec_def split: sum.split)
qed

text \<open>The reduction asks the hash at most once for each hash query and each decapsulation
  query of the adversary, and asks for a decapsulation at most once for each decapsulation
  query of the adversary.\<close>

theorem rel_red_hash:
  assumes "interaction_bounded_by' (\<lambda>q. is_hash q \<or> is_rdec q) \<A> m"
  shows "interaction_bounded_by' is_hash (rel_red \<A> ek) m"
  unfolding rel_red_def split_def
  by (auto intro!: ibb_bind_Done interaction_bounded_by_inline_if[OF assms] passH_hash)

theorem rel_red_dec:
  assumes "interaction_bounded_by' is_rdec \<A> m"
  shows "interaction_bounded_by' is_dec (rel_red \<A> ek) m"
  unfolding rel_red_def split_def
  by (auto intro!: ibb_bind_Done interaction_bounded_by_inline_if[OF assms] passH_dec)

subsection \<open>Hash queries presented as decapsulation queries\<close>

text \<open>
  The theorems that end in the release game or in the IND-CCA game of locale \<open>kem\<close> (for
  instance the composed generation-and-release theorem of \<open>TSKE_Compose\<close>) are stated for a
  fixed KEM and an adversary without a hash oracle. They are used in the random-oracle model
  through the following device. For a fixed G, \<open>encaps2 G\<close>, \<open>decaps2 G\<close> is the
  Fujisaki-Okamoto KEM with one more kind of ciphertext: decapsulating \<open>Inr x\<close> returns G x.
  An adversary of a game with that KEM has the hash through its decapsulation queries, and the
  adversary and every reduction that such a theorem names do not depend on G.

  \<open>release2_is_oracle\<close>: the release game with that KEM is the release game with the plain
  Fujisaki-Okamoto KEM and G as an oracle, for the adversary \<open>unH \<A>\<close> that turns the
  decapsulation queries on \<open>Inr x\<close> back into hash queries. So \<open>rom_release2_secure\<close> bounds it
  by the IND-CCA advantage in the random-oracle model.
\<close>

definition encaps2 :: "('dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins) \<Rightarrow> 'pk \<Rightarrow> (('c + 'dg \<times> 'msg) \<times> ('key + 'key \<times> 'coins)) spmf" where
  "encaps2 G pk = map_spmf (\<lambda>ck. (Inl (fst ck), Inl (snd ck))) (S.encaps G pk)"

definition decaps2 :: "('dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins) \<Rightarrow> 'pk \<Rightarrow> 'sk \<Rightarrow> 'c + 'dg \<times> 'msg \<Rightarrow> ('key + 'key \<times> 'coins) option" where
  "decaps2 G pk sk c2 = (case c2 of Inl c \<Rightarrow> map_option Inl (S.decaps G pk sk c) | Inr x \<Rightarrow> Some (Inr (G x)))"

definition kgen2 :: "('key + 'key \<times> 'coins) spmf" where
  "kgen2 = map_spmf Inl (spmf_of_pmf kgen)"

definition ask :: "('slot, 'c) rquery \<Rightarrow> (('pk, 'sk, 'sh, 'c + 'dg \<times> 'msg, 'key + 'key \<times> 'coins) ranswer \<times> unit,
    ('slot, 'c) rquery + 'dg \<times> 'msg, ('pk, 'sk, 'sh, 'c, 'key) ranswer + 'key \<times> 'coins) gpv" where
  "ask q = Pause (Inl q) (\<lambda>r. case r of Inl a \<Rightarrow> Done (up_ans a, ()) | Inr _ \<Rightarrow> Fail)"

definition convH :: "unit \<Rightarrow> ('slot, 'c + 'dg \<times> 'msg) rquery \<Rightarrow> (('pk, 'sk, 'sh, 'c + 'dg \<times> 'msg, 'key + 'key \<times> 'coins) ranswer \<times> unit,
    ('slot, 'c) rquery + 'dg \<times> 'msg, ('pk, 'sk, 'sh, 'c, 'key) ranswer + 'key \<times> 'coins) gpv" where
  "convH u q = (case q of
       QEk s \<Rightarrow> ask (QEk s) | QCorrupt j \<Rightarrow> ask (QCorrupt j) | QShare j s \<Rightarrow> ask (QShare j s) | QVote j s \<Rightarrow> ask (QVote j s)
     | QRelease s \<Rightarrow> ask (QRelease s) | QChallenge s \<Rightarrow> ask (QChallenge s)
     | QDecaps s c2 \<Rightarrow> (case c2 of Inl c \<Rightarrow> ask (QDecaps s c)
         | Inr x \<Rightarrow> if s \<in> set slot_list
             then Pause (Inr x) (\<lambda>r. case r of Inr v \<Rightarrow> Done (ADec (Some (Inr v)), ()) | Inl _ \<Rightarrow> Fail)
             else Done (ARefused, ())))"

definition unH :: "(bool, ('slot, 'c + 'dg \<times> 'msg) rquery, ('pk, 'sk, 'sh, 'c + 'dg \<times> 'msg, 'key + 'key \<times> 'coins) ranswer) gpv
    \<Rightarrow> (bool, ('slot, 'c) rquery + 'dg \<times> 'msg, ('pk, 'sk, 'sh, 'c, 'key) ranswer + 'key \<times> 'coins) gpv" where
  "unH \<A> = inline convH \<A> () \<bind> (\<lambda>(b', _). Done b')"

context
  fixes G :: "'dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins"
begin

interpretation T: threshold_release keygen "S.encaps G" "S.decaps G" "spmf_of_pmf kgen" n d share slot_list
  by unfold_locales
     (rule T0.distinct_slots T0.slots_nonempty T0.lossless_keygen T0.lossless_share T0.finite_shares
      | erule (2) T0.shares_uniform)+

interpretation T2: threshold_release keygen "encaps2 G" "decaps2 G" kgen2 n d share slot_list
  by unfold_locales
     (rule T0.distinct_slots T0.slots_nonempty T0.lossless_keygen T0.lossless_share T0.finite_shares
      | erule (2) T0.shares_uniform)+

definition rel2G where "rel2G b \<A> = T2.release_game b \<A>"

lemma kgen2_bind: "kgen2 \<bind> f = spmf_of_pmf kgen \<bind> (\<lambda>k. f (Inl k))"
  by (simp add: kgen2_def bind_map_spmf o_def del: map_spmf_of_pmf bind_spmf_of_pmf)

lemma opened_up: "T2.opened (up_st st) s = T.opened st s"
  by (simp add: T2.opened_def T.opened_def)

lemma chal_ok_up: "T2.chal_ok (up_st st) = T.chal_ok st"
  by (cases "rchal st") (auto simp add: T2.chal_ok_def T.chal_ok_def T2.opened_def T.opened_def up_st_def)

lemma step_up:
  "map_spmf (apsnd (\<lambda>t. (up_st (fst (snd t)), snd (snd t))))
     (map_spmf (\<lambda>((x, u), s). (x, u, s)) (exec_gpv (plus_oracle (T.game_oracle b None False K) (hO G)) (convH u q) (st, L)))
   = T2.game_oracle b None False K (up_st st, L) q"
proof -
  note [simp] = convH_def ask_def up_ans_def hO_def encaps2_def decaps2_def kgen2_bind T.get_share_def T2.get_share_def
    T.over_def T2.over_def chal_ok_up opened_up Let_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def
    apfst_def map_prod_def apsnd_def
  note bind_spmf_of_pmf [simp del] and map_spmf_of_pmf [simp del]
  show ?thesis
  proof (cases q)
    case (QDecaps s c2)
    then show ?thesis by (cases c2) (auto intro!: bind_spmf_cong)
  qed (auto intro!: bind_spmf_cong)
qed

lemma release2_is_oracle: "rel2G b \<A> = relG G b (unH \<A>)"
proof -
  have fk: "T.f_keygen = T0.f_keygen"
    by (simp add: T.f_keygen_def T0.f_keygen_def T.key_and_shares_def T0.key_and_shares_def)
  have fk2: "T2.f_keygen = T0.f_keygen"
    by (simp add: T2.f_keygen_def T0.f_keygen_def T2.key_and_shares_def T0.key_and_shares_def)
  have run: "map_spmf fst (exec_gpv (T2.game_oracle b None False K) \<A> (rinit, Map.empty))
      = map_spmf fst (exec_gpv (plus_oracle (T.game_oracle b None False K) (hO G)) (unH \<A>) (rinit, Map.empty))" for K
  proof -
    define Cc where "Cc = (\<lambda>(u :: unit, s) y. map_spmf (\<lambda>((x, u), s). (x, u, s))
        (exec_gpv (plus_oracle (T.game_oracle b None False K) (hO G)) (convH u y) s))"
    define \<pi> where "\<pi> = (\<lambda>t :: unit \<times> ('slot, 'c) rstate \<times> (nat \<rightharpoonup> 'sh).
        (up_st (fst (snd t)) :: ('slot, 'c + 'dg \<times> 'msg) rstate, snd (snd t)))"
    have "map_spmf (apsnd \<pi>) (exec_gpv Cc \<A> ((), (rinit, Map.empty))) = exec_gpv (T2.game_oracle b None False K) \<A> (\<pi> ((), (rinit, Map.empty)))"
    proof (rule exec_gpv_proj)
      fix t :: "unit \<times> ('slot, 'c) rstate \<times> (nat \<rightharpoonup> 'sh)" and q :: "('slot, 'c + 'dg \<times> 'msg) rquery"
      obtain u st L where t: "t = (u, st, L)" by (cases t) auto
      show "map_spmf (apsnd \<pi>) (Cc t q) = T2.game_oracle b None False K (\<pi> t) q"
        unfolding t Cc_def \<pi>_def prod.case fst_conv snd_conv by (rule step_up)
    qed
    then have e: "exec_gpv (T2.game_oracle b None False K) \<A> (rinit, Map.empty) = map_spmf (apsnd \<pi>) (exec_gpv Cc \<A> ((), (rinit, Map.empty)))"
      by (simp add: \<pi>_def)
    show ?thesis
      unfolding e unH_def exec_gpv_bind exec_gpv_inline Cc_def[symmetric]
      by (simp add: spmf.map_comp o_def split_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  qed
  have g2: "rel2G b \<A> = T0.f_keygen \<bind> (\<lambda>K. map_spmf fst (exec_gpv (T2.game_oracle b None False K) \<A> (rinit, Map.empty)))"
    unfolding rel2G_def T2.release_game_def T2.guessed_game_def
    by (subst fk2) (simp add: split_def map_spmf_conv_bind_spmf)
  have g1: "relG G b X = T0.f_keygen \<bind> (\<lambda>K. map_spmf fst (exec_gpv (plus_oracle (T.game_oracle b None False K) (hO G)) X (rinit, Map.empty)))" for X
    unfolding relG_def T.release_game_def T.guessed_game_def exec_with_h
    by (subst fk) (simp add: split_def map_spmf_conv_bind_spmf)
  show ?thesis unfolding g2 g1 by (simp only: run)
qed

end

text \<open>The release game in the random-oracle model, with the hash reached through
  decapsulation queries.\<close>

definition rom_release2_game :: "bool
    \<Rightarrow> (bool, ('slot, 'c + 'dg \<times> 'msg) rquery, ('pk, 'sk, 'sh, 'c + 'dg \<times> 'msg, 'key + 'key \<times> 'coins) ranswer) gpv \<Rightarrow> bool spmf" where
  "rom_release2_game b \<A> = rand_fun (pair_pmf kgen cgen) Map.empty \<bind> (\<lambda>G. rel2G G b \<A>)"

lemma rom_release2_is_oracle: "rom_release2_game b \<A> = rom_release_game b (unH \<A>)"
  by (simp add: rom_release2_game_def rom_release_game_def release2_is_oracle)

theorem rom_release2_secure:
  "\<bar>spmf (rom_release2_game True \<A>) True - spmf (rom_release2_game False \<A>) True\<bar>
   \<le> length slot_list * S.rom_cca_adv (rel_red (unH \<A>))"
  using rom_release_secure[of "unH \<A>"] by (simp add: rom_release_adv_def rom_release2_is_oracle)

lemma convH_plossless: "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (convH u q)"
  by (auto simp add: convH_def ask_def split: rquery.split sum.split)

lemma unH_plossless:
  assumes "plossless_gpv \<I>_full \<A>"
  shows "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (unH \<A>)"
proof -
  have "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (inline convH \<A> ())"
    using assms by (rule plossless_inline) (simp_all add: convH_plossless WT_gpv_full_plus)
  then show ?thesis by (auto simp add: unH_def split_def intro!: pgen_lossless_gpv_bindI)
qed

text \<open>Counting for \<open>unH\<close>: every decapsulation query becomes one hash query or one
  decapsulation query.\<close>

lemma convH_count:
  "interaction_bounded_by (\<lambda>q. is_hash q \<or> is_rdec q) (convH u q) (if (\<exists>s c. q = QDecaps s c) then 1 else 0)"
  by (auto simp add: convH_def ask_def is_hash_def is_rdec_def split: rquery.split sum.split)

lemma convH_dec:
  "interaction_bounded_by is_rdec (convH u q) (if (\<exists>s c. q = QDecaps s (Inl c)) then 1 else 0)"
  by (auto simp add: convH_def ask_def is_rdec_def split: rquery.split sum.split)

lemma unH_hash:
  assumes "interaction_bounded_by' (\<lambda>q. \<exists>s c. q = QDecaps s c) \<A> m"
  shows "interaction_bounded_by' (\<lambda>q. is_hash q \<or> is_rdec q) (unH \<A>) m"
proof -
  have "interaction_bounded_by (\<lambda>q. is_hash q \<or> is_rdec q) (inline convH \<A> st) (enat m * 1)" for st
  proof (rule interaction_bounded_by_inline[where consider'="\<lambda>q. \<exists>s c. q = QDecaps s c", OF assms])
    show "interaction_bounded_by (\<lambda>q. is_hash q \<or> is_rdec q) (convH s x) 1" if "\<exists>sl c. x = QDecaps sl c" for s x
      using convH_count[of s x] that by simp
    show "interaction_bounded_by (\<lambda>q. is_hash q \<or> is_rdec q) (convH s x) 0" if "\<not> (\<exists>sl c. x = QDecaps sl c)" for s x
      using convH_count[of s x] that by simp
  qed
  then show ?thesis unfolding unH_def split_def by (auto intro!: ibb_bind_Done)
qed

lemma unH_dec:
  assumes "interaction_bounded_by' (\<lambda>q. \<exists>s c. q = QDecaps s (Inl c)) \<A> m"
  shows "interaction_bounded_by' is_rdec (unH \<A>) m"
proof -
  have "interaction_bounded_by is_rdec (inline convH \<A> st) (enat m * 1)" for st
  proof (rule interaction_bounded_by_inline[where consider'="\<lambda>q. \<exists>s c. q = QDecaps s (Inl c)", OF assms])
    show "interaction_bounded_by is_rdec (convH s x) 1" if "\<exists>sl c. x = QDecaps sl (Inl c)" for s x
      using convH_dec[of s x] that by simp
    show "interaction_bounded_by is_rdec (convH s x) 0" if "\<not> (\<exists>sl c. x = QDecaps sl (Inl c))" for s x
      using convH_dec[of s x] that by simp
  qed
  then show ?thesis unfolding unH_def split_def by (auto intro!: ibb_bind_Done)
qed

end

section \<open>The protocol game with a Fujisaki-Okamoto KEM and a random oracle\<close>

locale fo_coupled =
  S: fo_scheme keygen enc dec dg kgen cgen +
  C0: coupled_release keygen "no_encaps :: 'pk \<Rightarrow> ('c \<times> 'key) spmf" "no_decaps :: 'pk \<Rightarrow> 'sk \<Rightarrow> 'c \<Rightarrow> 'key option"
    "no_key :: 'key spmf" n d share slot_list cinit cstep corrupted shared fresh
  for keygen :: "('pk \<times> 'sk) spmf"
    and enc :: "'pk \<Rightarrow> 'msg::finite \<Rightarrow> 'coins \<Rightarrow> 'c"
    and dec :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'c \<Rightarrow> 'msg"
    and dg :: "'pk \<Rightarrow> 'dg::finite"
    and kgen :: "'key pmf"
    and cgen :: "'coins pmf"
    and n d :: nat
    and share :: "'sk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted :: "'st \<Rightarrow> nat set"
    and shared :: "'st \<Rightarrow> (nat \<times> 'slot) set"
    and fresh :: "'st \<Rightarrow> 'slot \<Rightarrow> bool"

sublocale fo_coupled \<subseteq> R: fo_release keygen enc dec dg kgen cgen n d share slot_list
  by unfold_locales

context fo_coupled
begin

text \<open>The protocol adversary run through the wrapper of \<open>Coupled_Release\<close>, hash queries
  handed through; and the IND-CCA adversary for it.\<close>

definition mid :: "(bool, ('ev, 'slot, 'c) pquery + 'dg \<times> 'msg, ('pk, 'sk, 'sh, 'c, 'key) ranswer + 'key \<times> 'coins) gpv
    \<Rightarrow> (bool, ('slot, 'c) rquery + 'dg \<times> 'msg, ('pk, 'sk, 'sh, 'c, 'key) ranswer + 'key \<times> 'coins) gpv" where
  "mid \<A> = inline (pass (C0.conv True)) \<A> (cinit, None) \<bind> (\<lambda>(b', _). Done b')"

definition rom_red :: "(bool, ('ev, 'slot, 'c) pquery + 'dg \<times> 'msg, ('pk, 'sk, 'sh, 'c, 'key) ranswer + 'key \<times> 'coins) gpv
    \<Rightarrow> 'pk \<Rightarrow> (bool, 'c cca_call + 'dg \<times> 'msg, ('c, 'key) cca_ret + 'key \<times> 'coins) gpv" where
  "rom_red \<A> = R.rel_red (mid \<A>)"

context
  fixes G :: "'dg \<times> 'msg \<Rightarrow> 'key \<times> 'coins"
begin

interpretation C: coupled_release keygen "S.encaps G" "S.decaps G" "spmf_of_pmf kgen" n d share slot_list cinit cstep corrupted shared fresh
  by unfold_locales
     (rule C0.distinct_slots C0.slots_nonempty C0.lossless_keygen C0.lossless_share C0.finite_shares
      | erule (2) C0.shares_uniform | erule (1) C0.corrupted_mono' | erule (1) C0.shared_mono'
      | erule C0.corrupt_le | erule (1) C0.exposure)+

definition protG where "protG chk b \<A> = C.prot_game chk b (with_h G \<A>)"

lemma conv_eq: "C.conv chk = C0.conv chk"
proof (intro ext)
  fix \<sigma> q show "C.conv chk \<sigma> q = C0.conv chk \<sigma> q" by (cases q) simp_all
qed

lemma couple_step:
  "exec_gpv Q (C.couple True (with_h G \<A>)) s = exec_gpv Q (with_h G (mid \<A>)) s"
proof -
  have c: "C.couple True X = inline (C0.conv True) X (cinit, None) \<bind> (\<lambda>(b', _). Done b')" for X
    unfolding C.couple_def by (subst conv_eq) (rule refl)
  show ?thesis
    unfolding c mid_def exec_with_h exec_gpv_bind exec_inline_with_h by (simp add: split_def)
qed

lemma protG_rel: "protG True b \<A> = R.relG G b (mid \<A>)"
proof -
  have "C.release_game b (C.couple True (with_h G \<A>)) = C.release_game b (with_h G (mid \<A>))"
    unfolding C.release_game_def C.guessed_game_def by (simp only: couple_step)
  then show ?thesis unfolding protG_def C.prot_game_is_release_game R.relG_def .
qed

end

text \<open>
  \<open>rom_prot_game\<close>: G is drawn; the functionality makes a key pair and a sharing per slot; the
  adversary plays the protocol game of \<open>Coupled_Release\<close> with the Fujisaki-Okamoto KEM over G
  (it schedules the consensus, corrupts, reads the shares the protocol state entitles it to,
  gets the secret key of other slots, decapsulates, and challenges a fresh slot), and may
  query G at any time.
\<close>

definition rom_prot_game :: "bool \<Rightarrow> bool
    \<Rightarrow> (bool, ('ev, 'slot, 'c) pquery + 'dg \<times> 'msg, ('pk, 'sk, 'sh, 'c, 'key) ranswer + 'key \<times> 'coins) gpv \<Rightarrow> bool spmf" where
  "rom_prot_game chk b \<A> = rand_fun (pair_pmf kgen cgen) Map.empty \<bind> (\<lambda>G. protG G chk b \<A>)"

definition rom_prot_adv :: "bool
    \<Rightarrow> (bool, ('ev, 'slot, 'c) pquery + 'dg \<times> 'msg, ('pk, 'sk, 'sh, 'c, 'key) ranswer + 'key \<times> 'coins) gpv \<Rightarrow> real" where
  "rom_prot_adv chk \<A> = \<bar>spmf (rom_prot_game chk True \<A>) True - spmf (rom_prot_game chk False \<A>) True\<bar>"

lemma rom_prot_is_release: "rom_prot_game True b \<A> = R.rom_release_game b (mid \<A>)"
  by (simp add: rom_prot_game_def R.rom_release_game_def protG_rel)

theorem rom_prot_secure:
  "rom_prot_adv True \<A> \<le> length slot_list * S.rom_cca_adv (rom_red \<A>)"
  using R.rom_release_secure[of "mid \<A>"]
  by (simp add: rom_prot_adv_def R.rom_release_adv_def rom_prot_is_release rom_red_def)

lemma conv_plossless: "plossless_gpv \<I>_full (C0.conv chk \<sigma> q)"
  by (cases q) auto

lemma mid_plossless:
  assumes "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (mid \<A>)"
proof -
  have "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (inline (pass (C0.conv True)) \<A> (cinit, None))"
    using assms by (rule plossless_inline_pass) (rule conv_plossless)
  then show ?thesis by (auto simp add: mid_def split_def intro!: pgen_lossless_gpv_bindI)
qed

text \<open>If the protocol adversary ends with probability 1 under well-typed answers, so does the
  reduction.\<close>

theorem rom_red_plossless:
  assumes "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
  shows "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (rom_red \<A> ek)"
  unfolding rom_red_def by (rule R.rel_red_plossless) (rule mid_plossless[OF assms])

subsection \<open>The reduction's queries\<close>

lemma pass_conv_hash:
  "interaction_bounded_by (\<lambda>q. is_hash q \<or> is_rdec q) (pass (C0.conv True) \<sigma> q) (if is_hash q \<or> is_pdec q then 1 else 0)"
proof (cases q)
  case (Inl pq)
  show ?thesis unfolding Inl pass_def
    by (cases pq) (auto simp add: is_hash_def is_rdec_def is_pdec_def intro!: interaction_bounded_by_map_gpv_id split: sum.split)
next
  case (Inr x)
  show ?thesis unfolding Inr pass_def by (simp add: is_hash_def is_rdec_def split: sum.split)
qed

lemma pass_conv_dec:
  "interaction_bounded_by is_rdec (pass (C0.conv True) \<sigma> q) (if is_pdec q then 1 else 0)"
proof (cases q)
  case (Inl pq)
  show ?thesis unfolding Inl pass_def
    by (cases pq) (auto simp add: is_rdec_def is_pdec_def intro!: interaction_bounded_by_map_gpv_id split: sum.split)
next
  case (Inr x)
  show ?thesis unfolding Inr pass_def by (simp add: is_rdec_def is_pdec_def split: sum.split)
qed

text \<open>In terms of the protocol adversary: the reduction makes at most as many hash queries
  as the adversary makes hash and decapsulation queries together, and at most as many
  decapsulation queries as the adversary.\<close>

theorem rom_red_hash:
  assumes "interaction_bounded_by' (\<lambda>q. is_hash q \<or> is_pdec q) \<A> m"
  shows "interaction_bounded_by' is_hash (rom_red \<A> ek) m"
proof -
  have "interaction_bounded_by' (\<lambda>q. is_hash q \<or> is_rdec q) (mid \<A>) m"
    unfolding mid_def split_def
    by (auto intro!: ibb_bind_Done interaction_bounded_by_inline_if[OF assms] pass_conv_hash)
  then show ?thesis unfolding rom_red_def by (rule R.rel_red_hash)
qed

theorem rom_red_dec:
  assumes "interaction_bounded_by' is_pdec \<A> m"
  shows "interaction_bounded_by' is_dec (rom_red \<A> ek) m"
proof -
  have "interaction_bounded_by' is_rdec (mid \<A>) m"
    unfolding mid_def split_def
    by (auto intro!: ibb_bind_Done interaction_bounded_by_inline_if[OF assms] pass_conv_dec)
  then show ?thesis unfolding rom_red_def by (rule R.rel_red_dec)
qed

end

text \<open>Where freshness is stable no consensus step is ever refused, and the bound holds for
  the game without the check.\<close>

locale fo_coupled_stable = fo_coupled +
  assumes fo_fresh_stable: "\<lbrakk> C0.reach st; fresh st s; cstep st e = Some st' \<rbrakk> \<Longrightarrow> fresh st' s"
begin

lemma protG_unchecked: "protG G False b \<A> = protG G True b \<A>"
proof -
  interpret CS: coupled_release_stable keygen "S.encaps G" "S.decaps G" "spmf_of_pmf kgen" n d share slot_list cinit cstep corrupted shared fresh
    by unfold_locales
       (rule C0.distinct_slots C0.slots_nonempty C0.lossless_keygen C0.lossless_share C0.finite_shares
        | erule (2) C0.shares_uniform | erule (1) C0.corrupted_mono' | erule (1) C0.shared_mono'
        | erule C0.corrupt_le | erule (1) C0.exposure | erule (2) fo_fresh_stable)+
  show ?thesis unfolding protG_def by (rule CS.unchecked_game)
qed

theorem rom_prot_secure_unchecked:
  "rom_prot_adv False \<A> \<le> length slot_list * S.rom_cca_adv (rom_red \<A>)"
  using rom_prot_secure[of \<A>] by (simp add: rom_prot_adv_def rom_prot_game_def protG_unchecked)

end

section \<open>TSKE release under Hint-MLWE and Module-LWE\<close>

text \<open>
  The slot KEM of \<open>TSKE_CCA\<close> in the release setting of \<open>TSKE_Release\<close>: n = 3f+1 validators,
  Shamir degree 2f, at most f adaptive Byzantine validators and f fixed honest-but-curious
  ones, shares sent only after local decision. The secret key of a slot is a function into the
  field that the sharing is over; \<open>vec_of\<close> reads it as the vector that decryption uses.
\<close>

locale tske_cca_release =
  K: slot_kem_ct sec err proj_gen mask hint ok chi encode cmp rest sel cs tau decode dcmp tol good \<delta> skf vec_of dgst kgen \<gamma> \<epsilon>k cands +
  R0: tske_release_after_decision "slot_keygen sec err proj_gen mask hint rest sel cs tau skf"
    "no_encaps :: ('r, 'k, 'm, 'M, 'v, 'w) slot_pk \<Rightarrow> ((('r,'k) vec \<times> 'cv) \<times> 'key) spmf"
    "no_decaps :: ('r, 'k, 'm, 'M, 'v, 'w) slot_pk \<Rightarrow> ('mm \<Rightarrow> 'f) \<Rightarrow> ('r,'k) vec \<times> 'cv \<Rightarrow> 'key option"
    "no_key :: 'key spmf" f xs slot_list cinit cstep corrupted decided conflict shared curious
  for sec :: "('r::{comm_ring_1,finite},'k::finite) vec pmf"
    and err :: "('r,'m::finite) vec pmf"
    and proj_gen :: "'M pmf"
    and mask :: "'y pmf"
    and hint :: "'M \<Rightarrow> ('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'y \<Rightarrow> 'v"
    and ok :: "'v \<Rightarrow> bool"
    and chi :: "'r pmf"
    and encode :: "'msg::finite \<Rightarrow> 'r"
    and cmp :: "'r \<Rightarrow> 'cv"
    and rest :: "(('r,'k) vec,'m) vec \<Rightarrow> 'M \<Rightarrow> 'v \<Rightarrow> 'w spmf"
    and sel :: "'w \<Rightarrow> ('r,'m) vec \<Rightarrow> 'a"
    and cs :: "'w \<Rightarrow> 'a \<Rightarrow> bool"
    and tau :: "'w \<Rightarrow> 'a \<Rightarrow> ('r,'m) vec"
    and decode :: "'r \<Rightarrow> 'msg"
    and dcmp :: "'cv \<Rightarrow> 'r"
    and tol :: "'r \<Rightarrow> bool"
    and good :: "('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> bool"
    and \<delta> :: real
    and skf :: "('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'w \<Rightarrow> ('mm::finite \<Rightarrow> 'f::{field,finite})"
    and vec_of :: "('r, 'k, 'm, 'M, 'v, 'w) slot_pk \<Rightarrow> ('mm \<Rightarrow> 'f) \<Rightarrow> ('r,'k) vec"
    and dgst :: "('r, 'k, 'm, 'M, 'v, 'w) slot_pk \<Rightarrow> 'dg::finite"
    and kgen :: "'key pmf"
    and \<gamma> \<epsilon>k :: real
    and cands :: "'a set"
    and f :: nat
    and xs :: "'f list"
    and slot_list :: "'slot list"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted :: "'st \<Rightarrow> nat set"
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict :: "'slot \<Rightarrow> 'slot \<Rightarrow> bool"
    and shared :: "'st \<Rightarrow> (nat \<times> 'slot) set"
    and curious :: "nat set"
begin

sublocale U: fo_coupled "slot_keygen sec err proj_gen mask hint rest sel cs tau skf" "slot_enc encode cmp"
  "\<lambda>pk sk c. TSKE_KEM.dec decode dcmp (vec_of pk sk) c" dgst kgen K.P.coins
  "3 * f + 1" "2 * f" "shamir_share xs (2 * f)" slot_list cinit cstep "\<lambda>st. corrupted st \<union> curious" shared
  "\<lambda>st s. \<forall>j. s \<notin> decided st j"
  by unfold_locales

sublocale O: fo_coupled_stable "slot_keygen sec err proj_gen mask hint rest sel cs tau skf" "slot_enc encode cmp"
  "\<lambda>pk sk c. TSKE_KEM.dec decode dcmp (vec_of pk sk) c" dgst kgen K.P.coins
  "3 * f + 1" "2 * f" "shamir_share xs (2 * f)" slot_list cinit cstep "\<lambda>st. corrupted st \<union> curious" shared
  "\<lambda>st s. \<exists>i s'. s' \<in> decided st i \<and> conflict s s'"
  by unfold_locales (erule (2) R0.otherwise.fresh_stable)?

text \<open>The bound of \<open>slot_cca_mlwe\<close> for the IND-CCA adversary \<open>\<R>\<close>, with qG hash queries and qD
  decapsulation queries.\<close>

definition cca_bound where
  "cca_bound \<R> (qG :: nat) (qD :: nat) =
     2 * ((\<Sum>a\<in>cands. mlwe.adv chi (K.T.ct_red a True (K.F.fo_reduction \<R>)) + mlwe.adv chi (K.T.ct_red a False (K.F.fo_reduction \<R>)))
          + K.C.H.plain_adv (K.C.tail_game True (K.F.fo_reduction \<R>)) + K.C.H.plain_adv (K.C.tail_game False (K.F.fo_reduction \<R>)))
     + 2 * qG / CARD('msg) + 2 * qG * \<delta> + 2 * \<epsilon>k + 2 * qD * \<gamma>"

lemma cca_bound:
  assumes "\<And>pk. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<R> pk)"
    and "\<And>pk. interaction_bounded_by' is_hash (\<R> pk) qG"
    and "\<And>pk. interaction_bounded_by' is_dec (\<R> pk) qD"
  shows "K.F.rom_cca_adv \<R> \<le> cca_bound \<R> qG qD"
  using K.slot_cca_mlwe[where \<A>=\<R> and qG=qG and qD=qD, OF assms] by (simp add: cca_bound_def)

text \<open>
  Release while no validator has decided the challenge slot, in the classical random-oracle
  model, against the ideal key generation. The adversary schedules the consensus, corrupts up
  to f validators adaptively, reads every share of its up to 2f validators and every share an
  honest validator has sent, gets the secret key of every other slot, decapsulates, and queries
  the hash. It ends with probability 1 under well-typed answers.

  qD bounds the adversary's decapsulation queries (to any slot) and qG its hash and
  decapsulation queries together: the reduction to the single-key game asks the hash once for
  a decapsulation query to a slot other than the one it guessed.
\<close>

theorem tske_sealed_while_undecided_cca:
  assumes ll: "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
    and qG: "interaction_bounded_by' (\<lambda>q. is_hash q \<or> is_pdec q) \<A> qG"
    and qD: "interaction_bounded_by' is_pdec \<A> qD"
  shows "U.rom_prot_adv True \<A> \<le> length slot_list * cca_bound (U.rom_red \<A>) qG qD"
proof -
  have "K.F.rom_cca_adv (U.rom_red \<A>) \<le> cca_bound (U.rom_red \<A>) qG qD"
    by (rule cca_bound) (rule U.rom_red_plossless[OF ll] U.rom_red_hash[OF qG] U.rom_red_dec[OF qD])+
  then have "length slot_list * K.F.rom_cca_adv (U.rom_red \<A>) \<le> length slot_list * cca_bound (U.rom_red \<A>) qG qD"
    by (rule mult_left_mono) simp
  then show ?thesis using U.rom_prot_secure[of \<A>] by linarith
qed

text \<open>Once a conflicting slot is decided, with no restriction on the schedule afterwards.\<close>

theorem tske_sealed_once_decided_otherwise_cca:
  assumes ll: "plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) \<A>"
    and qG: "interaction_bounded_by' (\<lambda>q. is_hash q \<or> is_pdec q) \<A> qG"
    and qD: "interaction_bounded_by' is_pdec \<A> qD"
  shows "O.rom_prot_adv False \<A> \<le> length slot_list * cca_bound (O.rom_red \<A>) qG qD"
proof -
  have "K.F.rom_cca_adv (O.rom_red \<A>) \<le> cca_bound (O.rom_red \<A>) qG qD"
    by (rule cca_bound) (rule O.rom_red_plossless[OF ll] O.rom_red_hash[OF qG] O.rom_red_dec[OF qD])+
  then have "length slot_list * K.F.rom_cca_adv (O.rom_red \<A>) \<le> length slot_list * cca_bound (O.rom_red \<A>) qG qD"
    by (rule mult_left_mono) simp
  then show ?thesis using O.rom_prot_secure_unchecked[of \<A>] by linarith
qed

end

section \<open>The assumptions have an instance\<close>

text \<open>The toy slot KEM of \<open>TSKE_CCA\<close> with the Tendermint model of \<open>Tendermint_Model\<close> at
  f = 1 and two slots.\<close>

lemma tske_cca_release_instance:
  "tske_cca_release
     (return_pmf (0 :: (gf3329, unit) vec)) (return_pmf (0 :: (gf3329, unit) vec)) (return_pmf ()) (return_pmf ())
     (\<lambda>_ _ _ _. ()) (return_pmf (0 :: gf3329)) (\<lambda>m :: gf3329. m) (\<lambda>x. x)
     (\<lambda>_ _ _. return_spmf ()) (\<lambda>_ _. ()) (\<lambda>_ _. True) (\<lambda>_ _. 0)
     (\<lambda>w. w) (\<lambda>x. x) (\<lambda>w. w = 0) (\<lambda>(s :: (gf3329, unit) vec) (e :: (gf3329, unit) vec). e = 0) 0
     (\<lambda>s0 _ _ (_ :: unit). s0 $ ()) (\<lambda>_ sk. \<chi> _. sk ()) 1 0 (UNIV :: unit set)
     1 (gf_points 4) [False, True]
     tinit (tstep 1 False) corr (\<lambda>st i. {v. \<exists>r. pstate.dec (ps st i) = Some (r, v)}) (\<noteq>)
     (\<lambda>st. {(j, v). \<exists>r. pstate.dec (ps st j) = Some (r, v)}) {0}"
  by (intro tske_cca_release.intro toy_kem.slot_kem_ct_axioms tske_release_after_decision.intro
      tske_release_after_decision_axioms.intro shamir_release.intro tm_release_after_decision)
     (simp_all add: gf_points slot_keygen_def)

end
