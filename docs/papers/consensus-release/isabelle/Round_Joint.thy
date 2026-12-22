theory Round_Joint
  imports Round_Pad Secrecy_Adaptive Consensus_Coupling.Coupled_Release Consensus_Coupling.Round_Slot
begin

text \<open>
  The round-key layer of pqtr-tske (src/roundkey.rs, src/bft.rs) in one game with the consensus
  and the slot keys.

  A slot is a value (an outcome of the one height); its key is shared among the 3f+1
  validators. A validator sends its share of the slot of v
  \<^item> bare, after it has decided v (\<open>Node::decide\<close>), and
  \<^item> inside the layer of its non-nil precommit for v (\<open>Node::layer_for\<close>): sealed under a key
    that is a hash of the value at zero of a polynomial of degree 2f through the pads that
    the seats' seeds of that round yield for this validator.
  A seed of a round is in its owner's layer of that round and nowhere else.

  The adversary drives the consensus (\<open>hstep\<close> of theory \<open>Round_Key\<close>: every delivery, timeout,
  Byzantine message and corruption is its event), queries the three hashes at any time, reads
  every layer when it is sent, reads the seeds and shares its corruptions give, gets
  decapsulations and other slots' keys, and asks one real-or-random challenge for the slot of
  \<open>vs\<close> once some party has decided another value. Nothing restricts which seeds come out:
  they are the ones the execution releases.

  This theory defines that game and proves two of the three steps to the release theorem of
  \<open>Coupled_Release\<close>:
  \<^item> \<open>gate\<close>: the game in which a step that would open a layer for \<open>vs\<close> is refused has the same
    winning probability. This is where the consensus enters (\<open>lost_not_crossed\<close>, from
    \<open>losing_layers_sealed\<close>): in a run that ends with a challenge, no such step exists.
  \<^item> \<open>dummy_is_inner\<close>: with the payload of every honest layer for \<open>vs\<close> replaced by a constant,
    the game is the protocol game of \<open>Coupled_Release\<close> for an explicit adversary, for the
    exposure "corrupted, or decided the value".
  The step between them, from the real payloads to the constant in the game with the refusal,
  is the quantity \<open>layer_hop\<close>; the theorem \<open>round_key_release\<close> has it on the right-hand side.
  Bounding it by \<open>layer_secrecy\<close> of theory \<open>Round_Layer\<close>, summed over the honest layers, is
  not done here.
\<close>

section \<open>Queries, answers, the protocol's own state\<close>

datatype ('ev, 'slot, 'c, 'sd, 'w) jquery =
    JP "('ev, 'slot, 'c) pquery"   \<comment> \<open>a query of the protocol game: consensus event, share, key, decapsulation, challenge\<close>
  | JPad nat nat 'sd               \<comment> \<open>pad hash: round, seat, seed\<close>
  | JTag nat nat nat 'w            \<comment> \<open>tag hash: round, dealer, seat, share\<close>
  | JKey nat nat 'w                \<comment> \<open>sealing-key hash: round, dealer, value at zero\<close>
  | JSeed nat nat                  \<comment> \<open>seed of a round and seat that is corrupted or has released it\<close>
  | JGrant nat nat                 \<comment> \<open>the pads a corrupted dealer was granted for a round\<close>
  | JLeaves                        \<comment> \<open>the seed commitments\<close>

datatype ('a, 'sd, 'w, 'tg, 'kk, 'lf, 'ct, 'y) janswer =
    JA 'a
  | JLay "'sd \<times> 'w list \<times> 'tg list \<times> 'ct"   \<comment> \<open>a step that sent a layer: seed, corrections, tags, sealed payload\<close>
  | JPadA 'y
  | JTagA 'tg
  | JKeyA 'kk
  | JSeedA 'sd
  | JGrantA "'w list"
  | JLeavesA "'lf list list"
  | JNo

record 'x cstate =
  cx :: 'x          \<comment> \<open>the consensus state with the history of honest precommits\<close>
  cch :: bool       \<comment> \<open>the challenge has been given\<close>
  cdead :: bool     \<comment> \<open>a layer for the challenge value can be opened, or a step that would open one was refused\<close>

text \<open>The hashes and seeds of the height: per round the seeds of the seats and the pad hash of
  each seat (a seed yields a commitment leaf and one pad per dealer); per round and dealer the
  tag hash of each seat and the sealing-key hash.\<close>

type_synonym ('sd, 'lf, 'd, 'w, 'tg, 'kk) rworld =
  "'sd list list \<times> ('sd \<Rightarrow> 'lf \<times> ('d \<Rightarrow> 'w)) list list \<times> ('w \<Rightarrow> 'tg) list list list \<times> ('w \<Rightarrow> 'kk) list list"

lemma keep_event_eq:
  assumes eq: "p \<bind> keep G = q \<bind> keep G"
  shows "spmf (map_spmf (\<lambda>x. h x \<and> G x) p) True = spmf (map_spmf (\<lambda>x. h x \<and> G x) q) True"
proof -
  have r: "p \<upharpoonleft> {x. G x} = q \<upharpoonleft> {x. G x}" using eq by (simp add: restrict_conv_keep)
  have A: "measure (measure_spmf p) (X \<inter> {x. G x}) = measure (measure_spmf q) (X \<inter> {x. G x})" for X
    using arg_cong[OF r, of "\<lambda>s. measure (measure_spmf s) X"] by simp
  show ?thesis using A[of "{x. h x}"] by (simp add: spmf_pred_conv_measure Collect_conj_eq)
qed

section \<open>The game\<close>

locale round_joint =
  threshold_release keygen encaps decaps kem_key_gen "3 * f + 1" d shr slot_list +
  rp: round_pad pt "3 * f + 1" "2 * f + 1"
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and f d :: nat
    and shr :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'v list"
    and pt :: "nat \<Rightarrow> 'f::{field,finite}" +
  fixes Rn :: nat
    and vs :: 'v
    and x0 :: "'v tstate \<times> (nat \<times> nat \<times> 'v) set"
    and afalse :: "nat \<Rightarrow> nat \<Rightarrow> 'lf::finite list \<Rightarrow> nat \<Rightarrow> 'm::finite \<Rightarrow> 'f"
    and dl :: "nat \<Rightarrow> 'd::finite"
    and seal :: "'kk::finite \<Rightarrow> 'sh option \<Rightarrow> 'ct"
    and spent :: bool
  assumes f_le_d: "f \<le> d"
    and x0_reach: "execution.reach hinit (hstep f) x0"
    and dl_inj: "inj_on dl {..<3 * f + 1}"
begin

text \<open>
  \<open>Rn\<close>: the rounds that have a round key (a precommit of a later round carries no layer).
  \<open>vs\<close>: the value whose slot is challenged. \<open>x0\<close>: the state the height starts in; the seats
  corrupted in it were corrupted when the pads were granted, and \<open>afalse r i\<close> gives the pads
  they granted dealer i for round r, any function of the commitments. Every other seat granted
  the pads its seeds yield. \<open>dl\<close> names the dealers in the pad hash's output. \<open>seal\<close> is the
  sealing of a layer's payload, a share or the constant \<open>None\<close>. \<open>spent\<close>: a dealer's pads of a
  round are destroyed when it makes its layer of that round; without it they are kept until
  the dealer decides (see \<open>JGrant\<close> below).
\<close>

abbreviation nn :: nat where "nn \<equiv> 3 * f + 1"

definition wsd :: "('sd, 'lf, 'd, 'm \<Rightarrow> 'f, 'tg, 'kk) rworld \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'sd" where
  "wsd W r j = fst W ! r ! j"
definition wpad :: "('sd, 'lf, 'd, 'm \<Rightarrow> 'f, 'tg, 'kk) rworld \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'sd \<Rightarrow> 'lf \<times> ('d \<Rightarrow> 'm \<Rightarrow> 'f)" where
  "wpad W r j = fst (snd W) ! r ! j"
definition wtag :: "('sd, 'lf, 'd, 'm \<Rightarrow> 'f, 'tg, 'kk) rworld \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'tg" where
  "wtag W r i j = fst (snd (snd W)) ! r ! i ! j"
definition wkey :: "('sd, 'lf, 'd, 'm \<Rightarrow> 'f, 'tg, 'kk) rworld \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'kk" where
  "wkey W r i = snd (snd (snd W)) ! r ! i"

definition wgen :: "('sd::finite, 'lf, 'd, 'm \<Rightarrow> 'f, 'tg::finite, 'kk) rworld spmf" where
  "wgen = bind_spmf (iid Rn (iid nn (spmf_of_set UNIV))) (\<lambda>sds.
     bind_spmf (iid Rn (iid nn (spmf_of_set UNIV))) (\<lambda>G.
     bind_spmf (iid Rn (iid nn (iid nn (spmf_of_set UNIV)))) (\<lambda>T.
     bind_spmf (iid Rn (iid nn (spmf_of_set UNIV))) (\<lambda>Kf.
     return_spmf (sds, G, T, Kf)))))"

text \<open>The commitments of a round, the pads dealer i holds for it, and its layer for a payload,
  as \<open>RoundBook::layer\<close> computes it: its own seed of the round, the corrections for the seats
  after the first 2f+1, the tag of every seat's share, the payload under the hash of the
  polynomial's value at zero.\<close>

definition leaves :: "('sd, 'lf, 'd, 'm \<Rightarrow> 'f, 'tg, 'kk) rworld \<Rightarrow> nat \<Rightarrow> 'lf list" where
  "leaves W r = map (\<lambda>j. fst (wpad W r j (wsd W r j))) [0..<nn]"

definition pads :: "('sd, 'lf, 'd, 'm \<Rightarrow> 'f, 'tg, 'kk) rworld \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "pads W r i = map (\<lambda>j. if j \<in> corr (fst x0) then afalse r i (leaves W r) j
                         else snd (wpad W r j (wsd W r j)) (dl i)) [0..<nn]"

definition layer :: "('sd, 'lf, 'd, 'm \<Rightarrow> 'f, 'tg, 'kk) rworld \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'sh option
    \<Rightarrow> 'sd \<times> ('m \<Rightarrow> 'f) list \<times> 'tg list \<times> 'ct" where
  "layer W r i msg = (wsd W r i, rp.corrections (pads W r i),
     map (\<lambda>j. wtag W r i j (rp.share (pads W r i) j)) [0..<nn],
     seal (wkey W r i (rp.secret (pads W r i))) msg)"

text \<open>The layer an event sends: an honest precommit of p for v in a round that has a round key.\<close>

definition lay :: "'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> 'v event \<Rightarrow> (nat \<times> nat \<times> 'v) option" where
  "lay x e = (case e of Precommit p v \<Rightarrow> if rnd (ps (fst x) p) < Rn then Some (p, rnd (ps (fst x) p), v) else None
     | _ \<Rightarrow> None)"

subsection \<open>The slot keys under the consensus: the game of \<open>Coupled_Release\<close>\<close>

text \<open>
  The exposure of the inner game: a share is readable when its holder is corrupted, when its
  holder has decided the value, and, for a value other than \<open>vs\<close>, when its holder has sent a
  precommit for the value (the protocol code below reads that share to put it in the layer;
  the adversary's own share queries are held to the first two cases). The challenge is for
  \<open>vs\<close>, once another value is decided.
\<close>

definition shv :: "'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> (nat \<times> 'v) set" where
  "shv x = {(j, v). (\<exists>r. dec (ps (fst x) j) = Some (r, v)) \<or> (v \<noteq> vs \<and> (\<exists>r. (j, r, v) \<in> snd x))}"

definition frv :: "'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> 'v \<Rightarrow> bool" where
  "frv x s \<longleftrightarrow> s = vs \<and> lost vs x"

lemma reach_x0:
  assumes "execution.reach x0 (hstep f) x"
  shows "execution.reach hinit (hstep f) x"
  by (rule execution.reach.induct[OF assms]) (auto intro: x0_reach execution.reach_step)

end

sublocale round_joint \<subseteq> inn: coupled_release_stable keygen encaps decaps kem_key_gen "3 * f + 1" d shr slot_list
  x0 "hstep f" "\<lambda>x. corr (fst x)" shv frv
proof (unfold_locales, goal_cases)
  case (1 st e st') then show ?case using hstep_mono(1) by blast
next
  case (2 st e st')
  then show ?case using hstep_mono(2,3)[OF 2(2)] by (auto simp add: shv_def)
next
  case (3 st)
  have r: "execution.reach tinit (tstep f False) (fst st)" using hreach_inv[OF reach_x0[OF 3]] by simp
  have I: "corr (fst st) \<subseteq> {..<3 * f + 1}" "card (corr (fst st)) \<le> f"
    using reach_Inv[OF r] by (simp_all add: Inv_def inv_corr_def)
  have "card {j. j < 3 * f + 1 \<and> j \<in> corr (fst st)} \<le> card (corr (fst st))"
    by (rule card_mono) (use finite_subset[OF I(1)] in auto)
  then show ?case using I(2) f_le_d by linarith
next
  case (4 st s)
  then have l: "lost vs st" and s: "s = vs" by (simp_all add: frv_def)
  have "{j. j < 3 * f + 1 \<and> (j \<in> corr (fst st) \<or> (j, s) \<in> shv st)}
      = {j. j < 3 * f + 1 \<and> (j \<in> corr (fst st) \<or> (\<exists>r. dec (ps (fst st) j) = Some (r, vs)))}"
    by (auto simp add: shv_def s)
  then show ?case using lost_slot_exposure[OF reach_x0[OF 4(1)] l] f_le_d by simp
next
  case (5 st s e st')
  show ?case using lost_step[OF 5(3)] 5(2) by (auto simp add: frv_def)
qed

context round_joint
begin

subsection \<open>The protocol code over the slot keys and the hashes\<close>

text \<open>
  \<open>cv md chk K W c q\<close>: what the protocol does with the adversary's query q in state c, with
  the hashes and seeds W, as a program that queries the game of the slot keys.

  A consensus event is run on the protocol's own copy of the state (the system is
  deterministic) and handed on. If it is an honest precommit of p for v in a round with a round
  key, the answer is p's layer (\<open>answer\<close>): its payload is p's share of the slot of v. For
  \<open>v = vs\<close> the share is read from the keys K when \<open>md p r\<close> holds for the dealer p and the round
  r, and is the constant otherwise; this is the only use of K and of \<open>md\<close>. The protocol is
  \<open>md = (\<lambda>_ _. True)\<close>.

  With \<open>chk\<close>, an event after which a layer for \<open>vs\<close> could be opened is refused, once.

  The adversary's own share query is answered for a corrupted holder and for a holder that has
  decided the value. A seed is given for a seat that is corrupted or has released it; this is
  more than the code leaves in a corrupted validator, which has destroyed the seeds of a
  decided height. The pads granted to a dealer are given when the dealer is corrupted before
  it has decided, and, with \<open>spent\<close>, has not sent its layer of the round.
\<close>

definition answer where
  "answer K W c' pay p r v =
     (if v = vs then Done (JLay (layer W r p (if pay then Some (sh_of K vs ! p) else None)), c')
      else Pause (PShare p v) (\<lambda>sa. Done (JLay (layer W r p (case sa of AShare sh \<Rightarrow> Some sh | _ \<Rightarrow> None)), c')))"

definition cv where
  "cv md chk K W c q = (case q of
     JP pq \<Rightarrow> (case pq of
        PStep e \<Rightarrow> (case hstep f (cx c) e of
            None \<Rightarrow> Done (JA ARefused, c)
          | Some x' \<Rightarrow>
              if chk \<and> \<not> cdead c \<and> crossed f vs x' then Done (JA ARefused, c\<lparr>cdead := True\<rparr>)
              else Pause (PStep e) (\<lambda>_. case lay (cx c) e of
                  None \<Rightarrow> Done (JA AOk, c\<lparr>cx := x', cdead := cdead c \<or> crossed f vs x'\<rparr>)
                | Some (p, r, v) \<Rightarrow> answer K W (c\<lparr>cx := x', cdead := cdead c \<or> crossed f vs x'\<rparr>) (md p r) p r v))
      | PShare j v \<Rightarrow>
          if j < nn \<and> (j \<in> corr (fst (cx c)) \<or> (\<exists>r. dec (ps (fst (cx c)) j) = Some (r, v)))
          then Pause (PShare j v) (\<lambda>a. Done (JA a, c)) else Done (JA ARefused, c)
      | PChallenge s \<Rightarrow>
          if s = vs \<and> \<not> cch c \<and> lost vs (cx c)
          then Pause (PChallenge s) (\<lambda>a. Done (JA a, c\<lparr>cch := (case a of AChal _ _ \<Rightarrow> True | _ \<Rightarrow> False)\<rparr>))
          else Done (JA ARefused, c)
      | _ \<Rightarrow> Pause pq (\<lambda>a. Done (JA a, c)))
   | JPad r j x \<Rightarrow> Done (if r < Rn \<and> j < nn then JPadA (wpad W r j x) else JNo, c)
   | JTag r i j w \<Rightarrow> Done (if r < Rn \<and> i < nn \<and> j < nn then JTagA (wtag W r i j w) else JNo, c)
   | JKey r i w \<Rightarrow> Done (if r < Rn \<and> i < nn then JKeyA (wkey W r i w) else JNo, c)
   | JSeed r j \<Rightarrow> Done (if r < Rn \<and> j < nn \<and> j \<notin> corr (fst x0) \<and> (j \<in> corr (fst (cx c)) \<or> seed_out (cx c) j r)
                         then JSeedA (wsd W r j) else JNo, c)
   | JGrant r i \<Rightarrow> Done (if r < Rn \<and> i < nn \<and> i \<in> corr (fst (cx c)) \<and> dec (ps (fst (cx c)) i) = None
                             \<and> (spent \<longrightarrow> \<not> seed_out (cx c) i r)
                          then JGrantA (pads W r i) else JNo, c)
   | JLeaves \<Rightarrow> Done (JLeavesA (map (leaves W) [0..<Rn]), c))"

definition c0 :: "('v tstate \<times> (nat \<times> nat \<times> 'v) set) cstate" where
  "c0 = \<lparr>cx = x0, cch = False, cdead = False\<rparr>"

text \<open>The oracle of the game: the protocol code run against the game of the slot keys, in
  which no step is refused.\<close>

definition jorc where
  "jorc md chk b K W = (\<lambda>(c, s) q. map_spmf (\<lambda>((a, c'), s'). (a, c', s'))
     (exec_gpv (inn.prot_oracle False b K) (cv md chk K W c q) s))"

text \<open>The adversary wins when its guess is true and the challenge was given. With \<open>chk\<close> a run
  in which a step was refused is lost.\<close>

definition jout where
  "jout chk = (\<lambda>(g, c, s). g \<and> cch c \<and> (chk \<longrightarrow> \<not> cdead c))"

definition jgame where
  "jgame md chk b A = bind_spmf f_keygen (\<lambda>K. bind_spmf wgen (\<lambda>W.
     map_spmf (jout chk) (exec_gpv (jorc md chk b K W) A (c0, (x0, {}, None)))))"

text \<open>The advantage against the protocol: real payloads, no refusal.\<close>

definition rk_adv where
  "rk_adv A = \<bar>spmf (jgame (\<lambda>_ _. True) False True A) True - spmf (jgame (\<lambda>_ _. True) False False A) True\<bar>"

text \<open>The step that is left: from the shares to the constant in the honest layers for \<open>vs\<close>, in
  the game that refuses to open such a layer.\<close>

definition layer_hop where
  "layer_hop b A = \<bar>spmf (jgame (\<lambda>_ _. True) True b A) True - spmf (jgame (\<lambda>_ _. False) True b A) True\<bar>"

text \<open>One layer at a time. \<open>hyb k\<close>: the layers of the dealers and rounds numbered below k (round
  times 3f+1 plus dealer) hold the constant, the others the share. \<open>layer_step k\<close>: the change
  in the layer numbered k alone.\<close>

definition hyb :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "hyb k p r \<longleftrightarrow> k \<le> r * nn + p"

definition layer_step where
  "layer_step k b A = \<bar>spmf (jgame (hyb k) True b A) True - spmf (jgame (hyb (Suc k)) True b A) True\<bar>"

section \<open>The protocol's copy of the consensus state is the state\<close>

text \<open>The protocol code keeps the consensus state itself and hands every event it accepts to
  the game of the slot keys, which runs the same system. The two never differ: what the code
  decides from its copy (which share may be read, whether the challenge is allowed, which layer
  is sent) is decided from the state the slot keys' exposure is defined on.\<close>

lemma (in coupled_release) prot_step_fst:
  assumes "(a, \<sigma>') \<in> set_spmf (prot_oracle False b K \<sigma> q)"
  shows "fst \<sigma>' = (case q of PStep e \<Rightarrow> (case cstep (fst \<sigma>) e of None \<Rightarrow> fst \<sigma> | Some c' \<Rightarrow> c') | _ \<Rightarrow> fst \<sigma>)"
  using assms by (cases q) (auto split: option.splits if_split_asm)

lemma cv_sync:
  assumes P: "\<And>a s s' q. (a, s') \<in> set_spmf (P s q)
      \<Longrightarrow> fst s' = (case q of PStep e \<Rightarrow> (case hstep f (fst s) e of None \<Rightarrow> fst s | Some c' \<Rightarrow> c') | _ \<Rightarrow> fst s)"
    and r: "((y, c'), s') \<in> set_spmf (exec_gpv P (cv md chk K W c q) s)" and e: "cx c = fst s"
  shows "cx c' = fst s'"
proof (cases q)
  case (JP pq)
  show ?thesis using r e unfolding JP
    by (cases pq) (auto simp add: cv_def answer_def split: option.splits if_split_asm dest!: P)
qed (use r e in \<open>auto simp add: cv_def\<close>)

lemma jorc_sync:
  assumes "(y, c', s') \<in> set_spmf (jorc md chk b K W (c, s) q)" "cx c = fst s"
  shows "cx c' = fst s'"
proof -
  from assms(1) have r: "((y, c'), s') \<in> set_spmf (exec_gpv (inn.prot_oracle False b K) (cv md chk K W c q) s)"
    by (auto simp add: jorc_def)
  have P: "fst s2 = (case q' of PStep e \<Rightarrow> (case hstep f (fst s1) e of None \<Rightarrow> fst s1 | Some c' \<Rightarrow> c') | _ \<Rightarrow> fst s1)"
    if "(a, s2) \<in> set_spmf (inn.prot_oracle False b K s1 q')" for a s1 s2 q'
    using that by (rule inn.prot_step_fst)
  show ?thesis by (rule cv_sync[where P = "inn.prot_oracle False b K", OF P r assms(2)])
qed

lemma jorc_sync_invariant: "callee_invariant_on (jorc md chk b K W) (\<lambda>cs. cx (fst cs) = fst (snd cs)) \<I>_full"
  apply unfold_locales
  subgoal for s x y s' by (cases s; cases s') (auto dest: jorc_sync)
  subgoal by simp
  done

theorem run_sync:
  assumes "(g, c, s) \<in> set_spmf (exec_gpv (jorc md chk b K W) A (c0, (x0, {}, None)))"
  shows "cx c = fst s"
  using callee_invariant_on.exec_gpv_invariant[OF jorc_sync_invariant assms] by (simp add: c0_def)

section \<open>The refusal is never taken in a run that counts\<close>

definition cnext where
  "cnext chk c q = (case q of
     JP pq \<Rightarrow> (case pq of
        PStep e \<Rightarrow> (case hstep f (cx c) e of
            None \<Rightarrow> {c}
          | Some x' \<Rightarrow> {if chk \<and> \<not> cdead c \<and> crossed f vs x' then c\<lparr>cdead := True\<rparr>
                        else c\<lparr>cx := x', cdead := cdead c \<or> crossed f vs x'\<rparr>})
      | PChallenge s \<Rightarrow> (if s = vs \<and> \<not> cch c \<and> lost vs (cx c) then {c\<lparr>cch := True\<rparr>, c\<lparr>cch := False\<rparr>} else {c})
      | _ \<Rightarrow> {c})
   | _ \<Rightarrow> {c})"

lemma cv_results:
  assumes "((a, c'), s') \<in> set_spmf (exec_gpv P (cv md chk K W c q) s)"
  shows "c' \<in> cnext chk c q"
proof (cases q)
  case (JP pq)
  show ?thesis using assms unfolding JP
    by (cases pq) (auto simp add: cv_def answer_def cnext_def split: option.splits if_split_asm ranswer.splits)
qed (use assms in \<open>auto simp add: cv_def cnext_def\<close>)

definition jinv :: "('v tstate \<times> (nat \<times> nat \<times> 'v) set) cstate \<Rightarrow> bool" where
  "jinv c \<longleftrightarrow> execution.reach hinit (hstep f) (cx c) \<and> (cch c \<longrightarrow> lost vs (cx c)) \<and> (cdead c \<longrightarrow> crossed f vs (cx c))"

lemma cnext_inv:
  assumes "jinv c" "c' \<in> cnext False c q"
  shows "jinv c'"
proof (cases q)
  case (JP pq)
  show ?thesis using assms unfolding JP
    by (cases pq) (auto simp add: cnext_def jinv_def split: option.splits if_split_asm
        intro: execution.reach_step lost_step crossed_step)
qed (use assms in \<open>auto simp add: cnext_def\<close>)

lemma cnext_sticky:
  assumes "cdead c" "c' \<in> cnext chk c q"
  shows "cdead c'"
proof (cases q)
  case (JP pq)
  show ?thesis using assms unfolding JP
    by (cases pq) (auto simp add: cnext_def split: option.splits if_split_asm)
qed (use assms in \<open>auto simp add: cnext_def\<close>)

lemma jorc_results:
  assumes "(y, c', s') \<in> set_spmf (jorc md chk b K W (c, s) q)"
  shows "c' \<in> cnext chk c q"
  using assms by (auto simp add: jorc_def dest: cv_results)

lemma jorc_until:
  assumes "\<not> cdead c"
  shows "jorc md True b K W (c, s) q \<bind> keep (\<lambda>(y, s'). \<not> cdead (fst s'))
       = jorc md False b K W (c, s) q \<bind> keep (\<lambda>(y, s'). \<not> cdead (fst s'))"
proof (cases "\<exists>e x'. q = JP (PStep e) \<and> hstep f (cx c) e = Some x' \<and> crossed f vs x'")
  case True
  then obtain e x' where q: "q = JP (PStep e)" and hx: "hstep f (cx c) e = Some x'" and cr: "crossed f vs x'"
    by blast
  have dead: "cdead c'" if "(y, c', s') \<in> set_spmf (jorc md chk b K W (c, s) q)" for chk y c' s'
    using jorc_results[OF that] assms cr by (auto simp add: cnext_def q hx split: if_split_asm)
  have "jorc md chk b K W (c, s) q \<bind> keep (\<lambda>(y, s'). \<not> cdead (fst s')) = return_pmf None" for chk
    unfolding bind_eq_return_pmf_None using dead[of _ _ _ chk] by (auto simp add: keep_def)
  then show ?thesis by simp
next
  case False
  have E: "cv md True K W c q = cv md False K W c q"
  proof (cases q)
    case (JP pq)
    show ?thesis using False assms unfolding JP
      by (cases pq) (auto simp add: cv_def answer_def split: option.splits)
  qed (simp_all add: cv_def)
  show ?thesis by (simp only: jorc_def prod.case E)
qed

lemma jorc_invariant: "callee_invariant_on (jorc md False b K W) (\<lambda>cs. jinv (fst cs)) \<I>_full"
  apply unfold_locales
  subgoal for s x y s' by (cases s; cases s') (auto dest!: jorc_results intro: cnext_inv)
  subgoal by simp
  done

lemma jinv_c0: "jinv c0" by (simp add: jinv_def c0_def x0_reach)

theorem gate: "spmf (jgame md False b A) True = spmf (jgame md True b A) True"
proof -
  define G :: "bool \<times> ('v tstate \<times> (nat \<times> nat \<times> 'v) set) cstate
      \<times> (('v tstate \<times> (nat \<times> nat \<times> 'v) set) \<times> 'v set \<times> ('v \<times> 'c) option) \<Rightarrow> bool"
    where "G = (\<lambda>(a, s'). \<not> cdead (fst s'))"
  have core: "spmf (map_spmf (jout False) (exec_gpv (jorc md False b K W) A (c0, (x0, {}, None)))) True
      = spmf (map_spmf (jout True) (exec_gpv (jorc md True b K W) A (c0, (x0, {}, None)))) True" for K W
  proof -
    let ?p = "exec_gpv (jorc md False b K W) A (c0, (x0, {}, None))"
    let ?q = "exec_gpv (jorc md True b K W) A (c0, (x0, {}, None))"
    have eq: "?q \<bind> keep G = ?p \<bind> keep G"
      unfolding G_def
    proof (rule exec_gpv_until[where bad = "\<lambda>s. cdead (fst s)"])
      show "jorc md True b K W s x \<bind> keep (\<lambda>(y, s'). \<not> cdead (fst s')) = jorc md False b K W s x \<bind> keep (\<lambda>(y, s'). \<not> cdead (fst s'))"
        if "\<not> cdead (fst s)" for s x using jorc_until[of "fst s" md b K W "snd s" x] that by simp
      show "cdead (fst s')" if "cdead (fst s)" "(y, s') \<in> set_spmf (jorc md True b K W s x)" for s x y s'
        using that jorc_results[of y "fst s'" "snd s'" md True b K W "fst s" "snd s" x] cnext_sticky by auto
      show "cdead (fst s')" if "cdead (fst s)" "(y, s') \<in> set_spmf (jorc md False b K W s x)" for s x y s'
        using that jorc_results[of y "fst s'" "snd s'" md False b K W "fst s" "snd s" x] cnext_sticky by auto
      show "\<not> cdead (fst (c0, (x0, {}, None)))" by (simp add: c0_def)
    qed
    have inv: "jinv (fst s')" if "(g, s') \<in> set_spmf ?p" for g s'
      by (rule callee_invariant_on.exec_gpv_invariant[OF jorc_invariant that]) (simp_all add: jinv_c0)
    have 1: "map_spmf (jout False) ?p = map_spmf (\<lambda>x. jout False x \<and> G x) ?p"
    proof (rule map_spmf_cong[OF refl])
      fix x assume x: "x \<in> set_spmf ?p"
      obtain g c s where xx: "x = (g, c, s)" by (cases x)
      have "jinv c" using inv[of g "(c, s)"] x unfolding xx by simp
      then have "\<not> (cch c \<and> cdead c)" using lost_not_crossed[of f "cx c" vs] by (auto simp add: jinv_def)
      then show "jout False x = (jout False x \<and> G x)" by (auto simp add: jout_def G_def xx)
    qed
    have 2: "(\<lambda>x. jout False x \<and> G x) = jout True" by (auto simp add: jout_def G_def fun_eq_iff)
    have "spmf (map_spmf (jout False) ?p) True = spmf (map_spmf (\<lambda>x. jout False x \<and> G x) ?p) True" by (simp only: 1)
    also have "\<dots> = spmf (map_spmf (\<lambda>x. jout False x \<and> G x) ?q) True" by (rule keep_event_eq[OF eq[symmetric]])
    finally show ?thesis by (simp only: 2)
  qed
  show ?thesis unfolding jgame_def by (simp only: spmf_bind core)
qed

section \<open>With the constant in the layers the game is the game of the slot keys\<close>

text \<open>The inner adversary: it draws the seeds and hashes itself and runs the protocol code
  around the adversary.\<close>

definition sim where
  "sim chk A = bind_gpv (lift_spmf wgen) (\<lambda>W. bind_gpv (inline (cv (\<lambda>_ _. False) chk undefined W) A c0)
     (\<lambda>(g, c). Done (g \<and> cch c \<and> (chk \<longrightarrow> \<not> cdead c))))"

lemma cv_dummy: "cv (\<lambda>_ _. False) chk K W = cv (\<lambda>_ _. False) chk undefined W"
proof (intro ext)
  fix c q
  show "cv (\<lambda>_ _. False) chk K W c q = cv (\<lambda>_ _. False) chk undefined W c q"
  proof (cases q)
    case (JP pq)
    show ?thesis unfolding JP by (cases pq) (auto simp add: cv_def answer_def split: option.split)
  qed (simp_all add: cv_def)
qed

theorem dummy_is_inner: "jgame (\<lambda>_ _. False) chk b A = inn.prot_game False b (sim chk A)"
proof -
  have "exec_gpv (inn.prot_oracle False b K) (sim chk A) (x0, {}, None) \<bind> (\<lambda>(b', _). return_spmf b')
      = wgen \<bind> (\<lambda>W. map_spmf (jout chk) (exec_gpv (jorc (\<lambda>_ _. False) chk b K W) A (c0, (x0, {}, None))))" for K
    unfolding sim_def jorc_def cv_dummy[of chk K]
    by (simp add: exec_gpv_bind exec_gpv_inline bind_spmf_assoc map_spmf_conv_bind_spmf split_def jout_def o_def)
  then show ?thesis unfolding jgame_def inn.prot_game_def by simp
qed

section \<open>The release theorem up to the layer step\<close>

text \<open>
  For the protocol as the code runs it, with the adversary driving the consensus and every
  honest layer of every round in its view: the advantage in telling the key of the slot of
  \<open>vs\<close> from a random key, once another value is decided, is at most the two layer steps plus
  the bound of \<open>coupled_secure_unchecked\<close> for the explicit adversary \<open>sim True A\<close>.
\<close>

theorem round_key_release:
  "rk_adv A \<le> layer_hop True A + layer_hop False A
     + length slot_list * cca_adv (release_reduction (inn.couple True (sim True A)))"
proof -
  have g: "spmf (jgame (\<lambda>_ _. True) False b A) True = spmf (jgame (\<lambda>_ _. True) True b A) True" for b by (rule gate)
  have i: "\<bar>spmf (inn.prot_game False True (sim True A)) True - spmf (inn.prot_game False False (sim True A)) True\<bar>
      \<le> length slot_list * cca_adv (release_reduction (inn.couple True (sim True A)))"
    using inn.coupled_secure_unchecked[of "sim True A"] unfolding inn.prot_adv_def .
  show ?thesis unfolding rk_adv_def layer_hop_def g dummy_is_inner using i by linarith
qed


section \<open>The layer step, one layer at a time\<close>

lemma lay_bounds:
  assumes "hstep f x e = Some x'" "lay x e = Some (p, r, v)"
  shows "p < nn \<and> r < Rn"
  using assms by (cases e) (auto simp add: hstep_def lay_def split: if_split_asm)

lemma answer_cong:
  assumes "hstep f x e = Some x'" and "\<And>p r. p < nn \<Longrightarrow> r < Rn \<Longrightarrow> md p r = md' p r"
  shows "(case lay x e of None \<Rightarrow> a | Some (p, r, v) \<Rightarrow> answer K W c' (md p r) p r v)
       = (case lay x e of None \<Rightarrow> a | Some (p, r, v) \<Rightarrow> answer K W c' (md' p r) p r v)"
  using lay_bounds[OF assms(1)] assms(2) by (auto split: option.split)

lemma cv_cong:
  assumes "\<And>p r. p < nn \<Longrightarrow> r < Rn \<Longrightarrow> md p r = md' p r"
  shows "cv md chk K W c q = cv md' chk K W c q"
proof (cases q)
  case (JP pq)
  show ?thesis
  proof (cases pq)
    case (PStep e)
    show ?thesis
    proof (cases "hstep f (cx c) e")
      case None then show ?thesis by (simp add: cv_def JP PStep)
    next
      case (Some x')
      show ?thesis by (simp add: cv_def JP PStep Some answer_cong[OF Some assms])
    qed
  qed (simp_all add: cv_def JP)
qed (simp_all add: cv_def)

lemma jgame_cong:
  assumes "\<And>p r. p < nn \<Longrightarrow> r < Rn \<Longrightarrow> md p r = md' p r"
  shows "jgame md chk b A = jgame md' chk b A"
  by (simp only: jgame_def jorc_def cv_cong[of md md', OF assms])

lemma hyb_first: "hyb 0 = (\<lambda>_ _. True)" by (simp add: hyb_def fun_eq_iff)

lemma hyb_last: "jgame (hyb (nn * Rn)) chk b A = jgame (\<lambda>_ _. False) chk b A"
proof (rule jgame_cong)
  fix p r assume p: "p < nn" and r: "r < Rn"
  have "r * nn + p < r * nn + nn" by (rule add_strict_left_mono) (rule p)
  also have "\<dots> = Suc r * nn" by (simp only: mult_Suc add.commute)
  also have "\<dots> \<le> Rn * nn" by (rule mult_le_mono1) (use r in simp)
  also have "\<dots> = nn * Rn" by (rule mult.commute)
  finally have lt: "r * nn + p < nn * Rn" .
  have "\<not> hyb (nn * Rn) p r" unfolding hyb_def not_le by (rule lt)
  then show "hyb (nn * Rn) p r = False" by simp
qed

lemma telescope:
  fixes g :: "nat \<Rightarrow> real"
  shows "\<bar>g 0 - g N\<bar> \<le> (\<Sum>k<N. \<bar>g k - g (Suc k)\<bar>)"
proof (induction N)
  case 0 show ?case by simp
next
  case (Suc N)
  have "\<bar>g 0 - g (Suc N)\<bar> \<le> \<bar>g 0 - g N\<bar> + \<bar>g N - g (Suc N)\<bar>" by linarith
  then show ?case using Suc by simp
qed

theorem layer_hop_steps: "layer_hop b A \<le> (\<Sum>k<nn * Rn. layer_step k b A)"
  using telescope[of "\<lambda>k. spmf (jgame (hyb k) True b A) True" "nn * Rn"]
  unfolding layer_hop_def layer_step_def hyb_last hyb_first .

text \<open>The release theorem with the layer step split over the 3f+1 dealers and the rounds that
  have a round key. A term \<open>layer_step k b A\<close> is the advantage in telling whether the one layer
  numbered k, if its dealer sends it for \<open>vs\<close> while honest, holds the dealer's share or the
  constant, in the game with the refusal; it is 0 when that layer is never sent.\<close>

corollary round_key_release_steps:
  "rk_adv A \<le> (\<Sum>k<nn * Rn. layer_step k True A) + (\<Sum>k<nn * Rn. layer_step k False A)
     + length slot_list * cca_adv (release_reduction (inn.couple True (sim True A)))"
  using round_key_release[of A] layer_hop_steps[of True A] layer_hop_steps[of False A] by linarith

end

end
