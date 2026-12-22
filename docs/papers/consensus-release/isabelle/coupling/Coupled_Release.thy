theory Coupled_Release
  imports Threshold_MLKEM_Release.GF3329 Tendermint_Model
begin

text \<open>
  The release game of \<open>Threshold_Release\<close> lets the adversary open shares at will and refuses
  an opening that would bring the challenge slot above d opened shares. Here that bound is no
  longer enforced by the game: the adversary drives a consensus execution, and a share becomes
  readable exactly when its holder is corrupted or has sent it under the protocol's release
  rule. The theorem says this protocol game is the release game run by an explicit wrapper, so
  the same bound holds.
\<close>

section \<open>The protocol game\<close>

datatype ('ev, 'slot, 'c) pquery =
    PEk 'slot           \<comment> \<open>the public key of a slot\<close>
  | PStep 'ev           \<comment> \<open>schedule a consensus event: a delivery, a timeout, a Byzantine message, a corruption\<close>
  | PShare nat 'slot    \<comment> \<open>read party j's share of a slot: j is corrupted, or j has sent that share\<close>
  | PRelease 'slot      \<comment> \<open>dk of any slot other than the challenge slot\<close>
  | PDecaps 'slot 'c    \<comment> \<open>decapsulation under any slot's dk, except the challenge ciphertext\<close>
  | PChallenge 'slot    \<comment> \<open>one real-or-random challenge for a fresh slot\<close>

locale coupled_release =
  threshold_release keygen encaps decaps kem_key_gen n d share slot_list + execution cinit cstep
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and share :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option" +
  fixes corrupted :: "'st \<Rightarrow> nat set"
    and shared :: "'st \<Rightarrow> (nat \<times> 'slot) set"
    and fresh :: "'st \<Rightarrow> 'slot \<Rightarrow> bool"
  assumes corrupted_mono': "\<lbrakk> reach st; cstep st e = Some st' \<rbrakk> \<Longrightarrow> corrupted st \<subseteq> corrupted st'"
    and shared_mono': "\<lbrakk> reach st; cstep st e = Some st' \<rbrakk> \<Longrightarrow> shared st \<subseteq> shared st'"
    and corrupt_le: "reach st \<Longrightarrow> card {j. j < n \<and> j \<in> corrupted st} \<le> d"
    and exposure: "\<lbrakk> reach st; fresh st s \<rbrakk> \<Longrightarrow> card {j. j < n \<and> (j \<in> corrupted st \<or> (j, s) \<in> shared st)} \<le> d"
begin

text \<open>State: the consensus state, the released slots, the challenge. With \<open>chk\<close>, a consensus
  step that would make the challenge slot stale is refused (the game is then about a slot that
  stays fresh); without it, every enabled step is taken.\<close>

type_synonym ('st', 'slot', 'c') pstate = "'st' \<times> 'slot' set \<times> ('slot' \<times> 'c') option"

text \<open>The challenge slot would no longer be fresh in consensus state c'.\<close>

definition stale :: "('slot \<times> 'c) option \<Rightarrow> 'st \<Rightarrow> bool" where
  "stale ch c' \<longleftrightarrow> (\<exists>s c. ch = Some (s, c) \<and> \<not> fresh c' s)"

definition stale' :: "'slot option \<Rightarrow> 'st \<Rightarrow> bool" where
  "stale' cs c' \<longleftrightarrow> (\<exists>s. cs = Some s \<and> \<not> fresh c' s)"

lemma stale_conv: "stale' (map_option fst ch) c' = stale ch c'"
  by (cases ch) (auto simp add: stale_def stale'_def)

primrec prot_oracle :: "bool \<Rightarrow> bool \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) \<Rightarrow> ('st, 'slot, 'c) pstate
    \<Rightarrow> ('ev, 'slot, 'c) pquery \<Rightarrow> (('ek, 'dk, 'sh, 'c, 'k) ranswer \<times> ('st, 'slot, 'c) pstate) spmf" where
  "prot_oracle chk b K \<sigma> (PEk s) = return_spmf (if s \<in> slots then AEk (ek_of K s) else ARefused, \<sigma>)"
| "prot_oracle chk b K \<sigma> (PStep e) = return_spmf (case cstep (fst \<sigma>) e of
       None \<Rightarrow> (ARefused, \<sigma>)
     | Some c' \<Rightarrow> if chk \<and> stale (snd (snd \<sigma>)) c' then (ARefused, \<sigma>) else (AOk, (c', snd \<sigma>)))"
| "prot_oracle chk b K \<sigma> (PShare j s) = return_spmf
     (if j < n \<and> s \<in> slots \<and> (j \<in> corrupted (fst \<sigma>) \<or> (j, s) \<in> shared (fst \<sigma>))
      then AShare (sh_of K s ! j) else ARefused, \<sigma>)"
| "prot_oracle chk b K \<sigma> (PRelease s) = return_spmf
     (if s \<in> slots \<and> (\<forall>c. snd (snd \<sigma>) \<noteq> Some (s, c))
      then (ADk (dk_of K s), (fst \<sigma>, insert s (fst (snd \<sigma>)), snd (snd \<sigma>))) else (ARefused, \<sigma>))"
| "prot_oracle chk b K \<sigma> (PDecaps s c) = return_spmf
     (if s \<in> slots \<and> snd (snd \<sigma>) \<noteq> Some (s, c) then ADec (decaps (ek_of K s) (dk_of K s) c) else ARefused, \<sigma>)"
| "prot_oracle chk b K \<sigma> (PChallenge s) =
     (if snd (snd \<sigma>) = None \<and> s \<in> slots \<and> s \<notin> fst (snd \<sigma>) \<and> fresh (fst \<sigma>) s then do {
        (c, k0) \<leftarrow> encaps (ek_of K s);
        k1 \<leftarrow> kem_key_gen;
        return_spmf (AChal c (if b then k0 else k1), (fst \<sigma>, fst (snd \<sigma>), Some (s, c))) }
      else return_spmf (ARefused, \<sigma>))"

definition prot_game :: "bool \<Rightarrow> bool \<Rightarrow> (bool, ('ev, 'slot, 'c) pquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv \<Rightarrow> bool spmf" where
  "prot_game chk b \<A> = do {
     K \<leftarrow> f_keygen;
     (b', _) \<leftarrow> exec_gpv (prot_oracle chk b K) \<A> (cinit, {}, None);
     return_spmf b'
   }"

definition prot_adv :: "bool \<Rightarrow> (bool, ('ev, 'slot, 'c) pquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv \<Rightarrow> real" where
  "prot_adv chk \<A> = \<bar>spmf (prot_game chk True \<A>) True - spmf (prot_game chk False \<A>) True\<bar>"

section \<open>The wrapper: a protocol adversary as a release adversary\<close>

text \<open>The wrapper runs the consensus transition system itself (it is deterministic and driven
  by the adversary's own events) and remembers the challenge slot. It turns a share read into
  a corruption or a vote query of the release game.\<close>

primrec conv :: "bool \<Rightarrow> 'st \<times> 'slot option \<Rightarrow> ('ev, 'slot, 'c) pquery
    \<Rightarrow> (('ek, 'dk, 'sh, 'c, 'k) ranswer \<times> ('st \<times> 'slot option), ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "conv chk \<sigma> (PEk s) = Pause (QEk s) (\<lambda>a. Done (a, \<sigma>))"
| "conv chk \<sigma> (PStep e) = Done (case cstep (fst \<sigma>) e of
       None \<Rightarrow> (ARefused, \<sigma>)
     | Some c' \<Rightarrow> if chk \<and> stale' (snd \<sigma>) c' then (ARefused, \<sigma>) else (AOk, (c', snd \<sigma>)))"
| "conv chk \<sigma> (PShare j s) =
     (if j < n \<and> s \<in> slots \<and> (j \<in> corrupted (fst \<sigma>) \<or> (j, s) \<in> shared (fst \<sigma>)) then
        (if j \<in> corrupted (fst \<sigma>) then Pause (QCorrupt j) (\<lambda>_. Pause (QShare j s) (\<lambda>a. Done (a, \<sigma>)))
         else Pause (QVote j s) (\<lambda>a. Done (a, \<sigma>)))
      else Done (ARefused, \<sigma>))"
| "conv chk \<sigma> (PRelease s) = Pause (QRelease s) (\<lambda>a. Done (a, \<sigma>))"
| "conv chk \<sigma> (PDecaps s c) = Pause (QDecaps s c) (\<lambda>a. Done (a, \<sigma>))"
| "conv chk \<sigma> (PChallenge s) =
     (if snd \<sigma> = None \<and> fresh (fst \<sigma>) s then
        Pause (QChallenge s) (\<lambda>a. Done (a, (fst \<sigma>, case a of AChal _ _ \<Rightarrow> Some s | _ \<Rightarrow> None)))
      else Done (ARefused, \<sigma>))"

definition couple :: "bool \<Rightarrow> (bool, ('ev, 'slot, 'c) pquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv
    \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "couple chk \<A> = do { (b', _) \<leftarrow> inline (conv chk) \<A> (cinit, None); Done b' }"

section \<open>The protocol game is the release game run by the wrapper\<close>

lemma bound_opened:
  assumes "reach cst" "rcorrupted rst \<subseteq> {j. j < n \<and> j \<in> corrupted cst}"
    and "rvoted rst \<subseteq> {(j, s). j < n \<and> (j, s) \<in> shared cst}" "fresh cst s"
  shows "card (opened rst s) \<le> d"
proof -
  have "opened rst s \<subseteq> {j. j < n \<and> (j \<in> corrupted cst \<or> (j, s) \<in> shared cst)}"
    using assms(2,3) by (auto simp add: opened_def)
  then have "card (opened rst s) \<le> card {j. j < n \<and> (j \<in> corrupted cst \<or> (j, s) \<in> shared cst)}"
    by (intro card_mono) auto
  then show ?thesis using exposure[OF assms(1,4)] by linarith
qed

lemma bound_chal_ok:
  assumes "reach cst" "rcorrupted rst \<subseteq> {j. j < n \<and> j \<in> corrupted cst}"
    and "rvoted rst \<subseteq> {(j, s). j < n \<and> (j, s) \<in> shared cst}" "\<And>s c. rchal rst = Some (s, c) \<Longrightarrow> fresh cst s"
  shows "chal_ok rst"
  unfolding chal_ok_def using bound_opened[OF assms(1-3)] assms(4) by (auto split: option.split)

lemma bound_corrupted:
  assumes "reach cst" "rcorrupted rst \<subseteq> {j. j < n \<and> j \<in> corrupted cst}"
  shows "card (rcorrupted rst) \<le> d"
proof -
  have "card (rcorrupted rst) \<le> card {j. j < n \<and> j \<in> corrupted cst}" by (intro card_mono) (use assms(2) in auto)
  then show ?thesis using corrupt_le[OF assms(1)] by linarith
qed

definition Xrel :: "('st \<times> 'slot option) \<times> ('slot, 'c, 'sh) gstate \<Rightarrow> ('st, 'slot, 'c) pstate \<Rightarrow> bool" where
  "Xrel s1 s2 \<longleftrightarrow> fst (fst s1) = fst s2 \<and> reach (fst s2) \<and> snd (fst s1) = map_option fst (snd (snd s2))
     \<and> rreleased (fst (snd s1)) = fst (snd s2) \<and> rchal (fst (snd s1)) = snd (snd s2)
     \<and> rcorrupted (fst (snd s1)) \<subseteq> {j. j < n \<and> j \<in> corrupted (fst s2)}
     \<and> rvoted (fst (snd s1)) \<subseteq> {(j, s). j < n \<and> (j, s) \<in> shared (fst s2)}
     \<and> (\<forall>s c. snd (snd s2) = Some (s, c) \<longrightarrow> fresh (fst s2) s)"

definition LeftO :: "bool \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) \<Rightarrow> ('st \<times> 'slot option) \<times> ('slot, 'c, 'sh) gstate
    \<Rightarrow> ('ev, 'slot, 'c) pquery
    \<Rightarrow> (('ek, 'dk, 'sh, 'c, 'k) ranswer \<times> ('st \<times> 'slot option) \<times> ('slot, 'c, 'sh) gstate) spmf" where
  "LeftO b K = (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv (game_oracle b None False K) (conv True s' y) s))"

lemma coupled_step:
  assumes X: "Xrel s1 s2"
  shows "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> Xrel s1' s2') (LeftO b K s1 q) (prot_oracle True b K s2 q)"
proof -
  obtain cst1 cs rst L where s1: "s1 = ((cst1, cs), (rst, L))" by (metis surj_pair)
  obtain cst rel ch where s2: "s2 = (cst, rel, ch)" by (metis surj_pair)
  from X have c1: "cst1 = cst" and r: "reach cst" and cs: "cs = map_option fst ch" and rl: "rreleased rst = rel"
    and rc: "rchal rst = ch" and sub1: "rcorrupted rst \<subseteq> {j. j < n \<and> j \<in> corrupted cst}"
    and sub2: "rvoted rst \<subseteq> {(j, s). j < n \<and> (j, s) \<in> shared cst}"
    and fr: "\<And>s c. ch = Some (s, c) \<Longrightarrow> fresh cst s"
    unfolding Xrel_def s1 s2 by simp_all
  note s1 = s1[unfolded c1]
  have Xsame: "Xrel ((cst, cs), (rst, L)) (cst, rel, ch)" using X unfolding s1 s2 .
  show ?thesis
  proof (cases q)
    case (PEk s)
    show ?thesis unfolding PEk s1 s2 LeftO_def using Xsame by simp
  next
    case (PStep e)
    show ?thesis
    proof (cases "cstep cst e")
      case None
      then show ?thesis unfolding PStep s1 s2 LeftO_def using Xsame by simp
    next
      case (Some c')
      have r': "reach c'" using r Some by (rule reach_step)
      have m1: "rcorrupted rst \<subseteq> {j. j < n \<and> j \<in> corrupted c'}" using sub1 corrupted_mono'[OF r Some] by auto
      have m2: "rvoted rst \<subseteq> {(j, s). j < n \<and> (j, s) \<in> shared c'}" using sub2 shared_mono'[OF r Some] by auto
      have st: "stale' cs c' = stale ch c'" unfolding cs by (rule stale_conv)
      show ?thesis
      proof (cases "stale ch c'")
        case True
        then show ?thesis unfolding PStep s1 s2 LeftO_def using Xsame Some st by simp
      next
        case False
        have "Xrel ((c', cs), (rst, L)) (c', rel, ch)"
          unfolding Xrel_def using r' cs rl rc m1 m2 False by (auto simp add: stale_def)
        then show ?thesis unfolding PStep s1 s2 LeftO_def using Some st False by simp
      qed
    qed
  next
    case (PShare j s)
    show ?thesis
    proof (cases "j < n \<and> s \<in> slots \<and> (j \<in> corrupted cst \<or> (j, s) \<in> shared cst)")
      case False
      then have c: "(j < n \<and> s \<in> slots \<and> (j \<in> corrupted cst \<or> (j, s) \<in> shared cst)) = False" by simp
      show ?thesis unfolding PShare s1 s2 LeftO_def using Xsame by (simp add: c)
    next
      case ok: True
      show ?thesis
      proof (cases "j \<in> corrupted cst")
        case True
        define rst' where "rst' = rst\<lparr>rcorrupted := insert j (rcorrupted rst)\<rparr>"
        have m1: "rcorrupted rst' \<subseteq> {j. j < n \<and> j \<in> corrupted cst}" using sub1 ok True by (auto simp add: rst'_def)
        have m2: "rvoted rst' \<subseteq> {(j, s). j < n \<and> (j, s) \<in> shared cst}" using sub2 by (simp add: rst'_def)
        have ck: "chal_ok rst'" by (rule bound_chal_ok[OF r m1 m2]) (auto simp add: rst'_def rc intro: fr)
        have cd: "card (rcorrupted rst') \<le> d" by (rule bound_corrupted[OF r m1])
        have g1: "game_oracle b None False K (rst, L) (QCorrupt j) = return_spmf (AOk, (rst', L))"
          using ok ck cd unfolding rst'_def by (simp add: Let_def over_def)
        have g2: "game_oracle b None False K (rst', L) (QShare j s) = return_spmf (AShare (sh_of K s ! j), (rst', L))"
          using ok by (simp add: get_share_def rst'_def)
        have X': "Xrel ((cst, cs), (rst', L)) (cst, rel, ch)"
          unfolding Xrel_def using r cs rl rc m1 m2 fr by (auto simp add: rst'_def)
        have "LeftO b K ((cst, cs), (rst, L)) (PShare j s) = return_spmf (AShare (sh_of K s ! j), (cst, cs), (rst', L))"
          unfolding LeftO_def using ok True by (simp del: game_oracle.simps add: g1 g2)
        then show ?thesis unfolding PShare s1 s2 using ok X' by simp
      next
        case False
        with ok have sh: "(j, s) \<in> shared cst" by simp
        define rst' where "rst' = rst\<lparr>rvoted := insert (j, s) (rvoted rst)\<rparr>"
        have m1: "rcorrupted rst' \<subseteq> {j. j < n \<and> j \<in> corrupted cst}" using sub1 by (simp add: rst'_def)
        have m2: "rvoted rst' \<subseteq> {(j, s). j < n \<and> (j, s) \<in> shared cst}" using sub2 ok sh by (auto simp add: rst'_def)
        have ck: "chal_ok rst'" by (rule bound_chal_ok[OF r m1 m2]) (auto simp add: rst'_def rc intro: fr)
        have g1: "game_oracle b None False K (rst, L) (QVote j s) = return_spmf (AShare (sh_of K s ! j), (rst', L))"
          using ok ck unfolding rst'_def by (simp add: Let_def over_def get_share_def)
        have X': "Xrel ((cst, cs), (rst', L)) (cst, rel, ch)"
          unfolding Xrel_def using r cs rl rc m1 m2 fr by (auto simp add: rst'_def)
        have "LeftO b K ((cst, cs), (rst, L)) (PShare j s) = return_spmf (AShare (sh_of K s ! j), (cst, cs), (rst', L))"
          unfolding LeftO_def using ok False by (simp del: game_oracle.simps add: g1)
        then show ?thesis unfolding PShare s1 s2 using ok X' by simp
      qed
    qed
  next
    case (PRelease s)
    show ?thesis
    proof (cases "s \<in> slots \<and> (\<forall>c. ch \<noteq> Some (s, c))")
      case True
      have "Xrel ((cst, cs), (rst\<lparr>rreleased := insert s (rreleased rst)\<rparr>, L)) (cst, insert s rel, ch)"
        unfolding Xrel_def using r cs rl rc sub1 sub2 fr by auto
      then show ?thesis unfolding PRelease s1 s2 LeftO_def using True rc by simp
    next
      case False
      then show ?thesis unfolding PRelease s1 s2 LeftO_def using Xsame rc by auto
    qed
  next
    case (PDecaps s c)
    show ?thesis unfolding PDecaps s1 s2 LeftO_def using Xsame rc by simp
  next
    case (PChallenge s)
    show ?thesis
    proof (cases "cs = None \<and> fresh cst s")
      case False
      then have "\<not> (ch = None \<and> s \<in> slots \<and> s \<notin> rel \<and> fresh cst s)" unfolding cs by auto
      then show ?thesis unfolding PChallenge s1 s2 LeftO_def using Xsame False by auto
    next
      case True
      then have chN: "ch = None" and f: "fresh cst s" unfolding cs by auto
      have op: "card (opened rst s) \<le> d" by (rule bound_opened[OF r sub1 sub2 f])
      show ?thesis
      proof (cases "s \<in> slots \<and> s \<notin> rel")
        case False
        then show ?thesis unfolding PChallenge s1 s2 LeftO_def using Xsame True rc rl chN by auto
      next
        case ok: True
        have X': "Xrel ((cst, Some s), (rst\<lparr>rchal := Some (s, c)\<rparr>, L)) (cst, rel, Some (s, c))" for c
          unfolding Xrel_def using r rl sub1 sub2 f by auto
        show ?thesis
          unfolding PChallenge s1 s2 LeftO_def using True ok rc rl chN op
          apply (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
          apply (intro rel_spmf_bind_reflI)
          apply (simp add: X')
          done
      qed
    qed
  qed
qed

lemma Xrel_init: "Xrel ((cinit, None), (rinit, Map.empty)) (cinit, {}, None)"
  by (simp add: Xrel_def rinit_def reach_init)

theorem prot_game_is_release_game:
  "prot_game True b \<A> = release_game b (couple True \<A>)"
proof -
  have bisim: "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> Xrel s1' s2')
      (exec_gpv (LeftO b K) \<A> ((cinit, None), (rinit, Map.empty)))
      (exec_gpv (prot_oracle True b K) \<A> (cinit, {}, None))" for K
    by (rule exec_gpv_oracle_bisim'[where X=Xrel, OF Xrel_init]) (rule coupled_step)
  have eq: "map_spmf (\<lambda>x. fst x) (exec_gpv (LeftO b K) \<A> ((cinit, None), (rinit, Map.empty)))
      = map_spmf (\<lambda>x. fst x) (exec_gpv (prot_oracle True b K) \<A> (cinit, {}, None))" for K
  proof -
    have "rel_spmf (=) (map_spmf (\<lambda>x. fst x) (exec_gpv (LeftO b K) \<A> ((cinit, None), (rinit, Map.empty))))
        (map_spmf (\<lambda>x. fst x) (exec_gpv (prot_oracle True b K) \<A> (cinit, {}, None)))"
      unfolding spmf_rel_map by (rule rel_spmf_mono[OF bisim]) auto
    then show ?thesis by (simp add: spmf_rel_eq)
  qed
  have "release_game b (couple True \<A>)
      = f_keygen \<bind> (\<lambda>K. map_spmf (\<lambda>x. fst x) (exec_gpv (LeftO b K) \<A> ((cinit, None), (rinit, Map.empty))))"
    unfolding release_game_def guessed_game_def couple_def LeftO_def
    by (simp add: exec_gpv_bind exec_gpv_inline map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  also have "\<dots> = f_keygen \<bind> (\<lambda>K. map_spmf (\<lambda>x. fst x) (exec_gpv (prot_oracle True b K) \<A> (cinit, {}, None)))"
    by (simp only: eq)
  also have "\<dots> = prot_game True b \<A>"
    unfolding prot_game_def by (simp add: map_spmf_conv_bind_spmf split_def)
  finally show ?thesis by simp
qed

text \<open>The slot stays sealed while it is fresh: the protocol adversary's advantage is at most
  the number of slots times an IND-CCA advantage.\<close>

theorem coupled_secure:
  "prot_adv True \<A> \<le> length slot_list * cca_adv (release_reduction (couple True \<A>))"
  unfolding prot_adv_def prot_game_is_release_game
  using release_secure[of "couple True \<A>"] by (simp add: release_adv_def)

end

section \<open>When freshness is stable, no step is ever refused\<close>

locale coupled_release_stable = coupled_release +
  assumes fresh_stable: "\<lbrakk> reach st; fresh st s; cstep st e = Some st' \<rbrakk> \<Longrightarrow> fresh st' s"
begin

definition Pinv :: "('g, 'f, 'c) pstate \<Rightarrow> bool" where
  "Pinv \<sigma> \<longleftrightarrow> reach (fst \<sigma>) \<and> (\<forall>s c. snd (snd \<sigma>) = Some (s, c) \<longrightarrow> fresh (fst \<sigma>) s)"

lemma Pinv_step:
  assumes "Pinv \<sigma>" "(a, \<sigma>') \<in> set_spmf (prot_oracle True b K \<sigma> q)"
  shows "Pinv \<sigma>'"
  using assms by (cases q) (auto simp add: Pinv_def stale_def split: option.split_asm if_split_asm intro: reach_step)

lemma oracle_free:
  assumes "Pinv \<sigma>"
  shows "prot_oracle False b K \<sigma> q = prot_oracle True b K \<sigma> q"
  using assms by (cases q) (auto simp add: Pinv_def stale_def split: option.split dest: fresh_stable)

theorem unchecked_game: "prot_game False b \<A> = prot_game True b \<A>"
proof -
  have bisim: "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> (s1' = s2' \<and> Pinv s1'))
      (exec_gpv (prot_oracle False b K) \<A> (cinit, {}, None)) (exec_gpv (prot_oracle True b K) \<A> (cinit, {}, None))" for K
  proof (rule exec_gpv_oracle_bisim'[where X="\<lambda>s1 s2. s1 = s2 \<and> Pinv s1"])
    show "(cinit, {}, None) = (cinit, {}, None) \<and> Pinv (cinit, {}, None)" by (simp add: Pinv_def reach_init)
  next
    fix s1 s2 :: "('g, 'f, 'c) pstate" and q
    assume a: "s1 = s2 \<and> Pinv s1"
    from a have e: "s1 = s2" by (rule conjunct1)
    from a have P1: "Pinv s1" by (rule conjunct2)
    have P: "Pinv s2" unfolding e[symmetric] by (rule P1)
    show "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> s1' = s2' \<and> Pinv s1') (prot_oracle False b K s1 q) (prot_oracle True b K s2 q)"
      unfolding e oracle_free[OF P] by (rule rel_spmf_reflI) (auto dest: Pinv_step[OF P])
  qed
  have "map_spmf (\<lambda>x. fst x) (exec_gpv (prot_oracle False b K) \<A> (cinit, {}, None))
      = map_spmf (\<lambda>x. fst x) (exec_gpv (prot_oracle True b K) \<A> (cinit, {}, None))" for K
  proof -
    have "rel_spmf (=) (map_spmf (\<lambda>x. fst x) (exec_gpv (prot_oracle False b K) \<A> (cinit, {}, None)))
        (map_spmf (\<lambda>x. fst x) (exec_gpv (prot_oracle True b K) \<A> (cinit, {}, None)))"
      unfolding spmf_rel_map by (rule rel_spmf_mono[OF bisim]) auto
    then show ?thesis by (simp add: spmf_rel_eq)
  qed
  then show ?thesis
    unfolding prot_game_def by (simp add: map_spmf_conv_bind_spmf split_def)
qed

text \<open>The adversary schedules the consensus without any restriction, before and after the
  challenge, and the bound still holds.\<close>

theorem coupled_secure_unchecked:
  "prot_adv False \<A> \<le> length slot_list * cca_adv (release_reduction (couple True \<A>))"
  using coupled_secure[of \<A>] unfolding prot_adv_def unchecked_game .

end

section \<open>End to end: Shamir over GF(3329), a BFT consensus, and a release rule\<close>

text \<open>
  Scope of the three theorems below.

  The KEM is abstract (locale \<open>gf3329_release\<close>): \<open>keygen\<close> is the ideal key distribution,
  decapsulation takes the public ek and a secret vector over GF(3329), and an ideal
  functionality deals Shamir shares of that vector. The bound is in terms of the IND-CCA
  advantage against that same KEM. The implementation (pqtr-mpc, release.rs) does not share a
  uniform z: it derives z = SHAKE256(tag, ek, ByteEncode12(s)). The theorems cover that KEM as
  well (decapsulation computes z from ek and the vector), with its own IND-CCA advantage on the
  right-hand side. The step from there to the KEM with a uniform z and seeded key generation
  (the hash a random oracle, the bits a seed expansion) is in theory \<open>Coupled_ROM\<close>, which
  restates the rule (a) theorems and the rule (b) theorem with that right-hand side.

  Corruption is adaptive in the game. For a real key generation in place of the ideal
  functionality, the MPC must be adaptively secure with erasures; the protocol in the code is
  analysed for static corruption in a synchronous model. That gap is outside these theorems.

  The consensus is only assumed safe. The adversary schedules every event, so the statements
  hold for any message timing, before and after GST.
\<close>

subsection \<open>Rule (a): release after local decision\<close>

locale release_after_decision_mlkem =
  gf3329_release keygen encaps decaps kem_key_gen "3 * f + 1" d slot_list +
  release_after_decision cinit cstep f corrupted decided conflict shared
  for keygen :: "('ek \<times> ('m::finite \<Rightarrow> gf3329)) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and f d :: nat
    and slot_list :: "'slot list"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict
    and shared +
  assumes f_le_d: "f \<le> d"

sublocale release_after_decision_mlkem \<subseteq> undecided: coupled_release keygen encaps decaps kem_key_gen
  "3 * f + 1" d "shamir_share (gf_points (3 * f + 1)) d" slot_list cinit cstep corrupted shared
  "\<lambda>st s. \<forall>j. s \<notin> decided st j"
proof (unfold_locales, goal_cases)
  case (1 st e st') then show ?case by (rule corrupted_mono)
next
  case (2 st e st') then show ?case by (rule shared_mono)
next
  case (3 st)
  have "card {j. j < 3 * f + 1 \<and> j \<in> corrupted st} \<le> card (corrupted st)"
    by (rule card_mono) (use finite_corrupted[OF 3] in auto)
  then show ?case using corrupted_bound[OF 3] f_le_d by linarith
next
  case (4 st s)
  then show ?case using undecided_sealed(2)[of st s] f_le_d by (simp add: exposed_def)
qed

sublocale release_after_decision_mlkem \<subseteq> otherwise: coupled_release_stable keygen encaps decaps kem_key_gen
  "3 * f + 1" d "shamir_share (gf_points (3 * f + 1)) d" slot_list cinit cstep corrupted shared
  "\<lambda>st s. \<exists>i s'. s' \<in> decided st i \<and> conflict s s'"
proof (unfold_locales, goal_cases)
  case (1 st e st') then show ?case by (rule corrupted_mono)
next
  case (2 st e st') then show ?case by (rule shared_mono)
next
  case (3 st)
  have "card {j. j < 3 * f + 1 \<and> j \<in> corrupted st} \<le> card (corrupted st)"
    by (rule card_mono) (use finite_corrupted[OF 3] in auto)
  then show ?case using corrupted_bound[OF 3] f_le_d by linarith
next
  case (4 st s)
  then obtain i s' where "s' \<in> decided st i" "conflict s s'" by blast
  then show ?case using conflicting_decision_seals(3)[OF 4(1) _ _ later_refl, of s' i s] f_le_d by (simp add: exposed_def)
next
  case (5 st s e st')
  then show ?case using decided_stable[of st e st'] by blast
qed

context release_after_decision_mlkem
begin

text \<open>While no party has decided the challenge slot. The game refuses a consensus step in
  which a party decides the challenge slot; everything else is the adversary's choice.\<close>

theorem sealed_while_undecided:
  "undecided.prot_adv True \<A> \<le> length slot_list * cca_adv (release_reduction (undecided.couple True \<A>))"
  by (rule undecided.coupled_secure)

text \<open>Once a conflicting slot is decided. The challenge is allowed only for a slot such that a
  conflicting slot has been decided; from then on the adversary runs the consensus with no
  restriction at all. This statement rests on agreement.\<close>

theorem sealed_once_decided_otherwise:
  "otherwise.prot_adv False \<A> \<le> length slot_list * cca_adv (release_reduction (otherwise.couple True \<A>))"
  by (rule otherwise.coupled_secure_unchecked)

end

subsection \<open>Rule (b): share on the locked vote, threshold 2f+1\<close>

locale release_on_locked_vote_mlkem =
  gf3329_release keygen encaps decaps kem_key_gen "3 * f + 1" "2 * f" slot_list +
  release_on_locked_vote cinit cstep f corrupted decided conflict shared lvoted
  for keygen :: "('ek \<times> ('m::finite \<Rightarrow> gf3329)) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and f :: nat
    and slot_list :: "'slot list"
    and cinit :: 'st
    and cstep :: "'st \<Rightarrow> 'ev \<Rightarrow> 'st option"
    and corrupted
    and decided :: "'st \<Rightarrow> nat \<Rightarrow> 'slot set"
    and conflict
    and shared
    and lvoted

sublocale release_on_locked_vote_mlkem \<subseteq> otherwise: coupled_release_stable keygen encaps decaps kem_key_gen
  "3 * f + 1" "2 * f" "shamir_share (gf_points (3 * f + 1)) (2 * f)" slot_list cinit cstep corrupted shared
  "\<lambda>st s. \<exists>i s'. s' \<in> decided st i \<and> conflict s s'"
proof (unfold_locales, goal_cases)
  case (1 st e st') then show ?case by (rule corrupted_mono)
next
  case (2 st e st') then show ?case by (rule shared_mono)
next
  case (3 st)
  have "card {j. j < 3 * f + 1 \<and> j \<in> corrupted st} \<le> card (corrupted st)"
    by (rule card_mono) (use finite_corrupted[OF 3] in auto)
  then show ?case using corrupted_bound[OF 3] by linarith
next
  case (4 st s)
  then obtain i s' where "s' \<in> decided st i" "conflict s s'" by blast
  then show ?case using locked_vote_exposure(2)[OF 4(1), of s' i s] by (simp add: exposed_def)
next
  case (5 st s e st')
  then show ?case using decided_stable[of st e st'] by blast
qed

context release_on_locked_vote_mlkem
begin

text \<open>The key of a binding stays sealed once a conflicting binding is decided, although honest
  parties send their shares with their locked votes, before any decision.\<close>

theorem sealed_once_decided_otherwise:
  "otherwise.prot_adv False \<A> \<le> length slot_list * cca_adv (release_reduction (otherwise.couple True \<A>))"
  by (rule otherwise.coupled_secure_unchecked)

end

subsection \<open>Both locales have instances\<close>

text \<open>The Tendermint model with f = 1 (four parties), a trivial KEM whose secret vector is one element
  of GF(3329), and two slots. For rule (a) the slots are the two values and d = f = 1; for rule
  (b) the slots are (round 0, value) for the two values and d = 2f = 2.\<close>

lemma release_after_decision_mlkem_instance:
  "release_after_decision_mlkem (return_spmf ((), \<lambda>_ :: unit. 0)) 1 1 [False, True] tinit (tstep 1 False) corr
     (\<lambda>st i. {v. \<exists>r. dec (ps st i) = Some (r, v)}) (\<noteq>)
     (\<lambda>st. {(j, v). \<exists>r. dec (ps st j) = Some (r, v)})"
  by (intro release_after_decision_mlkem.intro release_after_decision_mlkem_axioms.intro gf3329_release.intro
      tm_release_after_decision) simp_all

lemma release_on_locked_vote_mlkem_instance:
  "release_on_locked_vote_mlkem (return_spmf ((), \<lambda>_ :: unit. 0)) 1 [(0, False), (0, True)] tinit (tstep 1 False) corr
     (\<lambda>st i. {(r, v). dec (ps st i) = Some (r, v)}) (\<lambda>s s'. snd s \<noteq> snd s')
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st})
     (\<lambda>st. {(j, (r, v)). (j, r, Some v) \<in> precommits st})"
  by (intro release_on_locked_vote_mlkem.intro gf3329_release.intro tm_release_on_locked_vote) simp_all

end
