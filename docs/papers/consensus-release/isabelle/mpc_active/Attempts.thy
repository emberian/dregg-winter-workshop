theory Attempts
  imports MPC_Adaptive.Core_Protocol
begin

text \<open>
  Key generation in which a session can be aborted and run again.

  Every slot has up to \<open>\<kappa> + 1\<close> attempts. Before the opening the adversary makes two kinds of
  moves, each depending on everything it has seen so far: it corrupts a party (and then holds
  that party's whole state in the current attempt of every slot), or it aborts the current
  attempt of a slot. An aborted attempt is published in full (the dispute reveals every seed)
  and the slot starts its next attempt with fresh randomness. An attempt also carries a
  verdict \<open>ok\<close> (its checks passed, it has enough usable rows); the opening happens only if the
  current attempt of every slot is \<open>ok\<close>. After the opening there is no abort move: the
  adversary continues in the release game.

  This theory generalizes \<open>Adaptive_Core\<close> and \<open>Adaptive_Sim\<close>: the index an adversary reaches
  is a corrupted set together with the number of aborted attempts of every slot. The
  simulator still runs every attempt honestly and switches to the ideal key at the opening.
  A set \<open>C0\<close> of parties is corrupted from the start.
\<close>

section \<open>The index: corrupted set and abort counters\<close>

datatype amove = MCorrupt nat | MAbort nat

type_synonym aidx = "nat set \<times> (nat \<Rightarrow> nat)"

definition astep :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> aidx \<Rightarrow> amove \<Rightarrow> aidx option" where
  "astep n d M \<kappa> \<iota> mv = (case mv of
       MCorrupt j \<Rightarrow> (if j < n \<and> j \<notin> fst \<iota> \<and> card (fst \<iota>) < d then Some (insert j (fst \<iota>), snd \<iota>) else None)
     | MAbort i \<Rightarrow> (if i < M \<and> snd \<iota> i < \<kappa> then Some (fst \<iota>, (snd \<iota>)(i := Suc (snd \<iota> i))) else None))"

definition ale :: "aidx \<Rightarrow> aidx \<Rightarrow> bool" where
  "ale \<iota> \<iota>' \<longleftrightarrow> fst \<iota> \<subseteq> fst \<iota>' \<and> (\<forall>i. snd \<iota> i \<le> snd \<iota>' i)"

definition asets :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> aidx set" where
  "asets n d M \<kappa> C0 = {\<iota>. C0 \<subseteq> fst \<iota> \<and> fst \<iota> \<subseteq> {..<n} \<and> card (fst \<iota>) \<le> d
      \<and> (\<forall>i. snd \<iota> i \<le> \<kappa>) \<and> (\<forall>i. M \<le> i \<longrightarrow> snd \<iota> i = 0)}"

interpretation aidx: aindex ale "astep n d M \<kappa>" for n d M \<kappa>
proof
  show "ale \<iota> \<iota>" for \<iota> by (simp add: ale_def)
  show "ale a c" if "ale a b" "ale b c" for a b c
    using that unfolding ale_def by (meson order_trans subset_trans)
  show "ale \<iota> \<iota>'" if "astep n d M \<kappa> \<iota> x = Some \<iota>'" for \<iota> x \<iota>'
    using that by (auto simp add: ale_def astep_def split: amove.split_asm if_split_asm)
qed

lemma finite_asets: "finite (asets n d M \<kappa> C0)"
proof -
  let ?F = "{f :: nat \<Rightarrow> nat. (\<forall>i. f i \<le> \<kappa>) \<and> (\<forall>i. M \<le> i \<longrightarrow> f i = 0)}"
  have "?F \<subseteq> (\<lambda>as. \<lambda>i. if i < M then as ! i else 0) ` {as. set as \<subseteq> {..\<kappa>} \<and> length as = M}"
  proof
    fix f assume f: "f \<in> ?F"
    have "f = (\<lambda>i. if i < M then map f [0..<M] ! i else 0)" using f by (auto simp add: fun_eq_iff)
    moreover have "map f [0..<M] \<in> {as. set as \<subseteq> {..\<kappa>} \<and> length as = M}" using f by auto
    ultimately show "f \<in> (\<lambda>as. \<lambda>i. if i < M then as ! i else 0) ` {as. set as \<subseteq> {..\<kappa>} \<and> length as = M}"
      by (rule image_eqI)
  qed
  moreover have "finite {as :: nat list. set as \<subseteq> {..\<kappa>} \<and> length as = M}"
    by (rule finite_lists_length_eq) simp
  ultimately have fF: "finite ?F" by (meson finite_imageI finite_subset)
  have "asets n d M \<kappa> C0 \<subseteq> Pow {..<n} \<times> ?F" by (auto simp add: asets_def)
  moreover have "finite (Pow {..<n} \<times> ?F)" using fF by simp
  ultimately show ?thesis by (rule finite_subset)
qed

lemma astep_asets:
  assumes "\<iota> \<in> asets n d M \<kappa> C0" "astep n d M \<kappa> \<iota> mv = Some \<iota>'"
  shows "\<iota>' \<in> asets n d M \<kappa> C0"
proof (cases mv)
  case (MCorrupt j)
  with assms(2) have j: "j < n" "j \<notin> fst \<iota>" "card (fst \<iota>) < d" "\<iota>' = (insert j (fst \<iota>), snd \<iota>)"
    by (auto simp add: astep_def split: if_split_asm)
  have "finite (fst \<iota>)" using assms(1) by (auto simp add: asets_def intro: finite_subset)
  then have "card (insert j (fst \<iota>)) = Suc (card (fst \<iota>))" using j by simp
  then show ?thesis using j assms(1) by (auto simp add: asets_def)
next
  case (MAbort i)
  with assms(2) have i: "i < M" "snd \<iota> i < \<kappa>" "\<iota>' = (fst \<iota>, (snd \<iota>)(i := Suc (snd \<iota> i)))"
    by (auto simp add: astep_def split: if_split_asm)
  then show ?thesis using assms(1) by (auto simp add: asets_def)
qed

lemma arun_asets: "\<iota> \<in> asets n d M \<kappa> C0 \<Longrightarrow> arun \<sigma> (astep n d M \<kappa>) k \<iota> vw \<in> asets n d M \<kappa> C0"
proof (induction k arbitrary: \<iota>)
  case 0 then show ?case by simp
next
  case (Suc k)
  show ?case using Suc.prems by (auto split: option.split intro: Suc.IH astep_asets)
qed

section \<open>Independent repetition: one position and what precedes it\<close>

lemma iid_split_at:
  assumes ll: "lossless_spmf q"
  shows "a < N \<Longrightarrow> map_spmf (\<lambda>rs. (take a rs, rs ! a)) (iid N q) = pair_spmf (iid a q) q"
proof (induction a arbitrary: N)
  case 0
  then obtain N' where N: "N = Suc N'" by (cases N) auto
  have "map_spmf (\<lambda>rs. (take 0 rs, rs ! 0)) (iid (Suc N') q)
      = bind_spmf q (\<lambda>x. bind_spmf (iid N' q) (\<lambda>xs. return_spmf ([], x)))"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = bind_spmf q (\<lambda>x. return_spmf ([], x))"
    by (simp add: bind_spmf_const lossless_iid[OF ll] lossless_weight_spmfD)
  also have "\<dots> = pair_spmf (iid 0 q) q" by (simp add: pair_spmf_alt_def)
  finally show ?case unfolding N .
next
  case (Suc a)
  then obtain N' where N: "N = Suc N'" and a: "a < N'" by (cases N) auto
  have "map_spmf (\<lambda>rs. (take (Suc a) rs, rs ! Suc a)) (iid (Suc N') q)
      = q \<bind> (\<lambda>x. map_spmf (\<lambda>xs. (take a xs, xs ! a)) (iid N' q) \<bind> (\<lambda>ty. return_spmf (x # fst ty, snd ty)))"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = q \<bind> (\<lambda>x. pair_spmf (iid a q) q \<bind> (\<lambda>ty. return_spmf (x # fst ty, snd ty)))"
    by (simp only: Suc.IH[OF a])
  also have "\<dots> = pair_spmf (iid (Suc a) q) q"
    by (simp add: pair_spmf_alt_def bind_spmf_assoc)
  finally show ?case unfolding N .
qed

lemma pair_split_left:
  "map_spmf G (pair_spmf p (pair_spmf e q)) = e \<bind> (\<lambda>x. map_spmf (\<lambda>t. G (fst t, x, snd t)) (pair_spmf p q))"
proof -
  have "map_spmf G (pair_spmf p (pair_spmf e q)) = p \<bind> (\<lambda>a. e \<bind> (\<lambda>x. q \<bind> (\<lambda>c. return_spmf (G (a, x, c)))))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = e \<bind> (\<lambda>x. p \<bind> (\<lambda>a. q \<bind> (\<lambda>c. return_spmf (G (a, x, c)))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = e \<bind> (\<lambda>x. map_spmf (\<lambda>t. G (fst t, x, snd t)) (pair_spmf p q))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  finally show ?thesis .
qed

lemma pair_split_right:
  "map_spmf G (pair_spmf (pair_spmf e q) p) = e \<bind> (\<lambda>x. map_spmf (\<lambda>t. G ((x, fst t), snd t)) (pair_spmf q p))"
  by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)

text \<open>The attempt with number a, read so that it is defined for every list.\<close>

definition natt :: "'a list \<Rightarrow> nat \<Rightarrow> 'a" where
  "natt rs a = rs ! min a (length rs - 1)"

lemma natt_nth: "a < length rs \<Longrightarrow> natt rs a = rs ! a"
  by (auto simp add: natt_def min_def)

section \<open>The game\<close>

type_synonym ('pub, 'r, 'v) sv = "'pub \<times> 'r list \<times> 'v"
type_synonym ('o, 'ek, 'dk, 'sh) spo = "('o \<times> ('ek \<times> 'dk) \<times> 'sh list) option"
type_synonym ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2 =
  "aidx \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list \<Rightarrow> 'o list \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv"

locale attempt_game = threshold_release keygen encaps decaps kem_key_gen n d share slot_list
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and share :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list" +
  fixes pgen :: "'pub spmf"
    and pub :: "'ek \<Rightarrow> 'pub"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'r \<Rightarrow> bool"
    and kp :: "'pub \<Rightarrow> 'r \<Rightarrow> 'ek \<times> 'dk"
    and ssh :: "'pub \<Rightarrow> 'r \<Rightarrow> nat \<Rightarrow> 'sh"
    and opn :: "'pub \<Rightarrow> 'r \<Rightarrow> 'o"
    and aux :: "'x spmf"
    and sopn :: "nat set \<Rightarrow> 'r \<Rightarrow> 'ek \<Rightarrow> 'x \<Rightarrow> 'o"
    and tr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'sh \<Rightarrow> 'sh"
    and C0 :: "nat set"
    and \<kappa> :: nat
begin

abbreviation M :: nat where "M \<equiv> length slot_list"

text \<open>
  One slot, seen by the set C when a attempts have been aborted: the public seed, the aborted
  attempts in full, and the view of C in the current attempt.
\<close>

definition sview :: "nat set \<Rightarrow> nat \<Rightarrow> 'pub \<Rightarrow> 'r list \<Rightarrow> 'pub \<times> 'r list \<times> 'v" where
  "sview C a \<pi> rs = (\<pi>, take a rs, view C (natt rs a))"

definition sres :: "nat set \<Rightarrow> nat \<Rightarrow> 'pub \<times> 'r list \<times> 'v \<Rightarrow> 'pub \<times> 'r list \<times> 'v" where
  "sres C a t = (fst t, take a (fst (snd t)),
       if a < length (fst (snd t)) then view C (fst (snd t) ! a) else res C (snd (snd t)))"

text \<open>What an attempt hands to the release game if its verdict is \<open>ok\<close>: the opening, the key,
  all kept shares. On the simulator's side: the simulated opening, the ideal key, its shares
  translated.\<close>

definition spost :: "'pub \<Rightarrow> 'r \<Rightarrow> ('o \<times> ('ek \<times> 'dk) \<times> 'sh list) option" where
  "spost \<pi> r = (if ok r then Some (opn \<pi> r, kp \<pi> r, map (ssh \<pi> r) [0..<n]) else None)"

definition spost' :: "nat set \<Rightarrow> 'r \<Rightarrow> 'ek \<times> 'dk \<times> 'sh list \<Rightarrow> 'x \<Rightarrow> ('o \<times> ('ek \<times> 'dk) \<times> 'sh list) option" where
  "spost' C r k x = (if ok r then Some (sopn C r (fst k) x, (fst k, fst (snd k)),
       map (\<lambda>j. tr C (ssh (pub (fst k)) r) (\<lambda>i. snd (snd k) ! i) j (snd (snd k) ! j)) [0..<n]) else None)"

definition att :: "('pub \<times> 'r list) spmf" where
  "att = pair_spmf pgen (iid (Suc \<kappa>) \<mu>)"

definition att' :: "('r list \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x) spmf" where
  "att' = pair_spmf (iid (Suc \<kappa>) \<mu>) (pair_spmf key_and_shares aux)"

definition pview :: "aidx \<Rightarrow> ('pub \<times> 'r list) list \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list" where
  "pview \<iota> zs = map (\<lambda>i. sview (fst \<iota>) (snd \<iota> i) (fst (zs ! i)) (snd (zs ! i))) [0..<M]"

definition pres :: "aidx \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list" where
  "pres \<iota> vs = map (\<lambda>i. sres (fst \<iota>) (snd \<iota> i) (vs ! i)) [0..<M]"

definition pposts :: "aidx \<Rightarrow> ('pub \<times> 'r list) list \<Rightarrow> ('o \<times> ('ek \<times> 'dk) \<times> 'sh list) option list" where
  "pposts \<iota> zs = map (\<lambda>i. spost (fst (zs ! i)) (natt (snd (zs ! i)) (snd \<iota> i))) [0..<M]"

definition pview' :: "aidx \<Rightarrow> ('r list \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x) list \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list" where
  "pview' \<iota> ws = map (\<lambda>i. sview (fst \<iota>) (snd \<iota> i) (pub (fst (fst (snd (ws ! i))))) (fst (ws ! i))) [0..<M]"

definition pposts' :: "aidx \<Rightarrow> ('r list \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x) list \<Rightarrow> ('o \<times> ('ek \<times> 'dk) \<times> 'sh list) option list" where
  "pposts' \<iota> ws = map (\<lambda>i. spost' (fst \<iota>) (natt (fst (ws ! i)) (snd \<iota> i)) (fst (snd (ws ! i))) (snd (snd (ws ! i)))) [0..<M]"

definition opns_of :: "('o \<times> ('ek \<times> 'dk) \<times> 'sh list) option list \<Rightarrow> 'o list" where
  "opns_of ps = map (\<lambda>p. fst (the p)) ps"

definition K_of :: "('o \<times> ('ek \<times> 'dk) \<times> 'sh list) option list \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list))" where
  "K_of ps = map_of (zip slot_list (map (\<lambda>p. (fst (fst (snd (the p))), snd (fst (snd (the p))), snd (snd (the p)))) ps))"

definition aidx0 :: aidx where "aidx0 = (C0, \<lambda>_. 0)"

definition corr :: "(('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option) \<Rightarrow> ('pub \<times> 'r list) list \<Rightarrow> aidx" where
  "corr \<sigma> zs = arun \<sigma> (astep n d M \<kappa>) (d + M * \<kappa>) aidx0 (\<lambda>\<iota>. pview \<iota> zs)"

definition corr' :: "(('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option) \<Rightarrow> ('r list \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x) list \<Rightarrow> aidx" where
  "corr' \<sigma> ws = arun \<sigma> (astep n d M \<kappa>) (d + M * \<kappa>) aidx0 (\<lambda>\<iota>. pview' \<iota> ws)"

text \<open>The second stage: the release game on the keys of the attempts that opened, if every
  slot's current attempt is \<open>ok\<close>.\<close>

definition body2 :: "bool \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2 \<Rightarrow> aidx
    \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list \<Rightarrow> 'o list \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) \<Rightarrow> bool \<Rightarrow> bool spmf" where
  "body2 b \<A> \<iota> vs ops K' okb = (if okb then
      map_spmf fst (exec_gpv (game_oracle b None False K') (\<A> \<iota> vs ops) (rinit\<lparr>rcorrupted := fst \<iota>\<rparr>, Map.empty))
    else return_pmf None)"

definition body :: "bool \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2 \<Rightarrow> aidx
    \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list \<Rightarrow> ('o \<times> ('ek \<times> 'dk) \<times> 'sh list) option list \<Rightarrow> bool spmf" where
  "body b \<A> \<iota> vs ps = body2 b \<A> \<iota> vs (opns_of ps) (K_of ps) (list_all (\<lambda>p. p \<noteq> None) ps)"

definition real_game :: "bool \<Rightarrow> (('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option)
    \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2 \<Rightarrow> bool spmf" where
  "real_game b \<sigma> \<A> = do {
     zs \<leftarrow> iid M att;
     let \<iota> = corr \<sigma> zs;
     body b \<A> \<iota> (pview \<iota> zs) (pposts \<iota> zs) }"

definition real_adv :: "(('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option)
    \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2 \<Rightarrow> real" where
  "real_adv \<sigma> \<A> = \<bar>spmf (real_game True \<sigma> \<A>) True - spmf (real_game False \<sigma> \<A>) True\<bar>"

subsection \<open>The simulator\<close>

definition pv :: "aidx \<Rightarrow> 'ek list \<Rightarrow> 'r list list \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list" where
  "pv \<iota> eks rss = map (\<lambda>i. sview (fst \<iota>) (snd \<iota> i) (pub (eks ! i)) (rss ! i)) [0..<M]"

definition os :: "aidx \<Rightarrow> 'ek list \<Rightarrow> 'r list list \<Rightarrow> 'x list \<Rightarrow> 'o list" where
  "os \<iota> eks rss xs = map (\<lambda>i. sopn (fst \<iota>) (natt (rss ! i) (snd \<iota> i)) (eks ! i) (xs ! i)) [0..<M]"

definition oksim :: "aidx \<Rightarrow> 'r list list \<Rightarrow> bool" where
  "oksim \<iota> rss \<longleftrightarrow> (\<forall>i<M. ok (natt (rss ! i) (snd \<iota> i)))"

definition simf :: "aidx \<Rightarrow> 'ek list \<Rightarrow> 'r list list \<Rightarrow> ('slot \<Rightarrow> nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'slot \<Rightarrow> 'sh \<Rightarrow> 'sh" where
  "simf \<iota> eks rss g j s v = (case map_of (zip slot_list [0..<M]) s of
       Some i \<Rightarrow> tr (fst \<iota>) (ssh (pub (eks ! i)) (natt (rss ! i) (snd \<iota> i))) (g s) j v | None \<Rightarrow> v)"

definition ashq :: "nat set \<Rightarrow> ('slot, 'c) rquery list" where
  "ashq C = concat (map (\<lambda>s. map (\<lambda>j. QShare j s) (sorted_list_of_set C)) slot_list)"

text \<open>
  The simulator: read every public key; run all attempts of every slot honestly; let the
  adversary make its corruptions and aborts on that run (an aborted attempt is the simulator's
  own, so it publishes it truthfully); stop if some current attempt is not \<open>ok\<close>; repeat the
  corruptions towards the functionality; read the corrupted parties' ideal shares; publish
  the simulated openings; then pass every query through, translating shares.
\<close>

definition sim3 :: "('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2 \<Rightarrow> aidx \<Rightarrow> 'ek list \<Rightarrow> 'r list list \<Rightarrow> 'x list
    \<Rightarrow> ('slot \<Rightarrow> nat \<Rightarrow> 'sh) \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "sim3 \<A> \<iota> eks rss xs g = do {
     (b', _) \<leftarrow> inline (cv (simf \<iota> eks rss g)) (\<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs)) ();
     Done b' }"

definition sim2 :: "(('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option) \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2
    \<Rightarrow> 'ek list \<Rightarrow> 'r list list \<Rightarrow> 'x list \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "sim2 \<sigma> \<A> eks rss xs = (let \<iota> = arun \<sigma> (astep n d M \<kappa>) (d + M * \<kappa>) aidx0 (\<lambda>\<iota>. pv \<iota> eks rss) in
     if oksim \<iota> rss then
       corrupt_all (sorted_list_of_set (fst \<iota>))
         (ask_all (ashq (fst \<iota>)) Map.empty (\<lambda>T. sim3 \<A> \<iota> eks rss xs (\<lambda>s i. sh_ans (T (QShare i s)))))
     else Fail)"

definition sim :: "(('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option) \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2
    \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "sim \<sigma> \<A> = ask_all (map QEk slot_list) Map.empty (\<lambda>T. do {
     rx \<leftarrow> lift_spmf (pair_spmf (iid M (iid (Suc \<kappa>) \<mu>)) (iid M aux));
     sim2 \<sigma> \<A> (map (\<lambda>s. ek_ans (T (QEk s))) slot_list) (fst rx) (snd rx) })"

end

section \<open>What an attempt has to satisfy\<close>

text \<open>
  \<open>pre_open_ok\<close> is the fact of \<open>adaptive_keygen\<close> with the verdict added: for a fixed set C
  (containing C0, at most d parties) the view of C in one attempt together with what the
  attempt hands on if it is \<open>ok\<close> is distributed as the view of C in an independent attempt
  together with the simulated opening, a fresh ideal key and its translated shares.
\<close>

locale attempt_keygen = attempt_game keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub \<mu> view res ok kp ssh opn aux sopn tr C0 \<kappa>
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and share :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list"
    and pgen :: "'pub spmf"
    and pub :: "'ek \<Rightarrow> 'pub"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'r \<Rightarrow> bool"
    and kp :: "'pub \<Rightarrow> 'r \<Rightarrow> 'ek \<times> 'dk"
    and ssh :: "'pub \<Rightarrow> 'r \<Rightarrow> nat \<Rightarrow> 'sh"
    and opn :: "'pub \<Rightarrow> 'r \<Rightarrow> 'o"
    and aux :: "'x spmf"
    and sopn :: "nat set \<Rightarrow> 'r \<Rightarrow> 'ek \<Rightarrow> 'x \<Rightarrow> 'o"
    and tr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'sh \<Rightarrow> 'sh"
    and C0 :: "nat set"
    and \<kappa> :: nat +
  assumes view_res: "C \<subseteq> C' \<Longrightarrow> view C r = res C (view C' r)"
    and tr_local: "(\<And>j. j \<in> C \<Longrightarrow> g j = g' j) \<Longrightarrow> tr C w g = tr C w g'"
    and lossless_mu: "lossless_spmf \<mu>"
    and C0_ok: "C0 \<subseteq> {..<n}" "card C0 \<le> d"
    and pre_open_ok: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d \<rbrakk> \<Longrightarrow>
       map_spmf (\<lambda>z. (fst z, view C (snd z), spost (fst z) (snd z))) (pair_spmf pgen \<mu>)
     = map_spmf (\<lambda>w. (pub (fst (fst (snd w))), view C (fst w), spost' C (fst w) (fst (snd w)) (snd (snd w))))
         (pair_spmf \<mu> (pair_spmf key_and_shares aux))"
begin

lemma aidx0_asets: "aidx0 \<in> asets n d M \<kappa> C0"
  using C0_ok by (simp add: aidx0_def asets_def)

lemma sview_res:
  assumes "C \<subseteq> C'" "a \<le> a'"
  shows "sview C a \<pi> rs = sres C a (sview C' a' \<pi> rs)"
proof -
  have t: "take a (take a' rs) = take a rs" using assms(2) by (simp add: min_def)
  have v: "(if a < length (take a' rs) then view C (take a' rs ! a) else res C (view C' (natt rs a'))) = view C (natt rs a)"
  proof (cases "a < length (take a' rs)")
    case True
    then have "a < a'" "a < length rs" by simp_all
    then show ?thesis using True by (simp add: natt_nth)
  next
    case False
    have e1: "natt rs a' = natt rs a"
    proof (cases "a' \<le> length rs")
      case True
      then have "a = a'" using False assms(2) by simp
      then show ?thesis by simp
    next
      case f: False
      then have L: "length rs \<le> a" using False by simp
      have m1: "min a (length rs - 1) = length rs - 1" using L by arith
      have m2: "min a' (length rs - 1) = length rs - 1" using f by arith
      show ?thesis by (simp only: natt_def m1 m2)
    qed
    show ?thesis unfolding if_not_P[OF False] e1 by (rule view_res[OF assms(1), symmetric])
  qed
  show ?thesis unfolding sview_def sres_def fst_conv snd_conv t v by (rule refl)
qed

lemma pres_map:
  assumes "ale \<iota> \<iota>'"
  shows "pres \<iota> (map (\<lambda>i. sview (fst \<iota>') (snd \<iota>' i) (P i) (R i)) [0..<M])
       = map (\<lambda>i. sview (fst \<iota>) (snd \<iota> i) (P i) (R i)) [0..<M]"
  unfolding pres_def
proof (rule map_cong[OF refl])
  fix i assume "i \<in> set [0..<M]"
  then have i: "i < M" by simp
  have e: "sview (fst \<iota>) (snd \<iota> i) (P i) (R i) = sres (fst \<iota>) (snd \<iota> i) (sview (fst \<iota>') (snd \<iota>' i) (P i) (R i))"
    by (rule sview_res) (use assms in \<open>simp_all add: ale_def\<close>)
  show "sres (fst \<iota>) (snd \<iota> i) (map (\<lambda>i. sview (fst \<iota>') (snd \<iota>' i) (P i) (R i)) [0..<M] ! i)
      = sview (fst \<iota>) (snd \<iota> i) (P i) (R i)"
    using i by (simp add: e)
qed

subsection \<open>One slot and the pool, for a fixed index\<close>

lemma slot_static:
  assumes C: "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" and a: "a \<le> \<kappa>"
  shows "map_spmf (\<lambda>z. (sview C a (fst z) (snd z), spost (fst z) (natt (snd z) a))) att
       = map_spmf (\<lambda>w. (sview C a (pub (fst (fst (snd w)))) (fst w), spost' C (natt (fst w) a) (fst (snd w)) (snd (snd w)))) att'"
proof -
  let ?D = "iid (Suc \<kappa>) \<mu>"
  let ?KA = "pair_spmf key_and_shares aux"
  have sp: "map_spmf (\<lambda>rs. (take a rs, rs ! a)) ?D = pair_spmf (iid a \<mu>) \<mu>"
    by (rule iid_split_at[OF lossless_mu]) (use a in simp)
  have nat: "natt rs a = rs ! a" if "rs \<in> set_spmf ?D" for rs
    using set_iid_length[OF that] a by (simp add: natt_nth)
  have "map_spmf (\<lambda>z. (sview C a (fst z) (snd z), spost (fst z) (natt (snd z) a))) att
      = map_spmf (\<lambda>t. ((fst t, fst (snd t), view C (snd (snd t))), spost (fst t) (snd (snd t))))
          (pair_spmf pgen (map_spmf (\<lambda>rs. (take a rs, rs ! a)) ?D))"
    unfolding att_def pair_map_spmf2 spmf.map_comp
    by (rule map_spmf_cong[OF refl]) (auto simp add: sview_def nat)
  also have "\<dots> = iid a \<mu> \<bind> (\<lambda>disc. map_spmf (\<lambda>t. ((fst t, disc, fst (snd t)), snd (snd t)))
        (map_spmf (\<lambda>z. (fst z, view C (snd z), spost (fst z) (snd z))) (pair_spmf pgen \<mu>)))"
    unfolding sp pair_split_left by (simp add: spmf.map_comp o_def)
  also have "\<dots> = iid a \<mu> \<bind> (\<lambda>disc. map_spmf (\<lambda>t. ((fst t, disc, fst (snd t)), snd (snd t)))
        (map_spmf (\<lambda>w. (pub (fst (fst (snd w))), view C (fst w), spost' C (fst w) (fst (snd w)) (snd (snd w))))
           (pair_spmf \<mu> ?KA)))"
    by (simp only: pre_open_ok[OF C])
  also have "\<dots> = map_spmf (\<lambda>t. ((pub (fst (fst (snd t))), fst (fst t), view C (snd (fst t))),
          spost' C (snd (fst t)) (fst (snd t)) (snd (snd t))))
        (pair_spmf (map_spmf (\<lambda>rs. (take a rs, rs ! a)) ?D) ?KA)"
    unfolding sp pair_split_right by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (\<lambda>w. (sview C a (pub (fst (fst (snd w)))) (fst w), spost' C (natt (fst w) a) (fst (snd w)) (snd (snd w)))) att'"
    unfolding att'_def pair_map_spmf1 spmf.map_comp
    by (rule map_spmf_cong[OF refl]) (auto simp add: sview_def nat)
  finally show ?thesis .
qed

lemma pool_static:
  assumes \<iota>: "\<iota> \<in> asets n d M \<kappa> C0"
  shows "map_spmf (\<lambda>zs. (pview \<iota> zs, pposts \<iota> zs)) (iid M att)
       = map_spmf (\<lambda>ws. (pview' \<iota> ws, pposts' \<iota> ws)) (iid M att')"
proof -
  define f where "f = (\<lambda>(i :: nat) (z :: 'pub \<times> 'r list).
      (sview (fst \<iota>) (snd \<iota> i) (fst z) (snd z), spost (fst z) (natt (snd z) (snd \<iota> i))))"
  define g where "g = (\<lambda>(i :: nat) (w :: 'r list \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x).
      (sview (fst \<iota>) (snd \<iota> i) (pub (fst (fst (snd w)))) (fst w),
       spost' (fst \<iota>) (natt (fst w) (snd \<iota> i)) (fst (snd w)) (snd (snd w))))"
  have fg: "map_spmf (f i) att = map_spmf (g i) att'" for i
    unfolding f_def g_def by (rule slot_static) (use \<iota> in \<open>simp_all add: asets_def\<close>)
  have U: "map_spmf (\<lambda>zs. map (\<lambda>i. f i (zs ! i)) [0..<M]) (iid M att)
      = map_spmf (\<lambda>ws. map (\<lambda>i. g i (ws ! i)) [0..<M]) (iid M att')"
    by (rule iid_map_pos) (rule fg)
  have l: "(\<lambda>zs. (pview \<iota> zs, pposts \<iota> zs)) = (\<lambda>zs. (\<lambda>L. (map fst L, map snd L)) (map (\<lambda>i. f i (zs ! i)) [0..<M]))"
    by (rule ext) (simp add: pview_def pposts_def f_def o_def)
  have r: "(\<lambda>ws. (pview' \<iota> ws, pposts' \<iota> ws)) = (\<lambda>ws. (\<lambda>L. (map fst L, map snd L)) (map (\<lambda>i. g i (ws ! i)) [0..<M]))"
    by (rule ext) (simp add: pview'_def pposts'_def g_def o_def)
  have "map_spmf (\<lambda>zs. (\<lambda>L. (map fst L, map snd L)) (map (\<lambda>i. f i (zs ! i)) [0..<M])) (iid M att)
      = map_spmf (\<lambda>L. (map fst L, map snd L)) (map_spmf (\<lambda>zs. map (\<lambda>i. f i (zs ! i)) [0..<M]) (iid M att))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (\<lambda>L. (map fst L, map snd L)) (map_spmf (\<lambda>ws. map (\<lambda>i. g i (ws ! i)) [0..<M]) (iid M att'))"
    by (simp only: U)
  also have "\<dots> = map_spmf (\<lambda>ws. (\<lambda>L. (map fst L, map snd L)) (map (\<lambda>i. g i (ws ! i)) [0..<M])) (iid M att')"
    by (simp add: spmf.map_comp o_def)
  finally show ?thesis unfolding l r .
qed

text \<open>The pool for the index the adversary reaches.\<close>

lemma pool_adaptive:
  "map_spmf (\<lambda>zs. let \<iota> = corr \<sigma> zs in (\<iota>, pview \<iota> zs, pposts \<iota> zs)) (iid M att)
 = map_spmf (\<lambda>ws. let \<iota> = corr' \<sigma> ws in (\<iota>, pview' \<iota> ws, pposts' \<iota> ws)) (iid M att')"
  unfolding corr_def corr'_def
proof (rule aidx.adaptive_from_static[where J="asets n d M \<kappa> C0" and res=pres])
  show "finite (asets n d M \<kappa> C0)" by (rule finite_asets)
  show "arun \<sigma> (astep n d M \<kappa>) (d + M * \<kappa>) aidx0 vw \<in> asets n d M \<kappa> C0" for vw :: "aidx \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list"
    by (rule arun_asets) (rule aidx0_asets)
  show "pview \<iota> zs = pres \<iota> (pview \<iota>' zs)" if "ale \<iota> \<iota>'" for \<iota> \<iota>' zs
    using pres_map[OF that, of "\<lambda>i. fst (zs ! i)" "\<lambda>i. snd (zs ! i)"] by (simp add: pview_def)
  show "pview' \<iota> ws = pres \<iota> (pview' \<iota>' ws)" if "ale \<iota> \<iota>'" for \<iota> \<iota>' ws
    using pres_map[OF that, of "\<lambda>i. pub (fst (fst (snd (ws ! i))))" "\<lambda>i. fst (ws ! i)"] by (simp add: pview'_def)
  show "map_spmf (\<lambda>zs. (pview \<iota> zs, pposts \<iota> zs)) (iid M att)
      = map_spmf (\<lambda>ws. (pview' \<iota> ws, pposts' \<iota> ws)) (iid M att')"
    if "\<iota> \<in> asets n d M \<kappa> C0" for \<iota>
    using that by (rule pool_static)
qed

subsection \<open>What the simulator's run amounts to, for a fixed table of the functionality\<close>

lemma exec_sim2:
  assumes K: "\<And>s. s \<in> slots \<Longrightarrow> K s \<noteq> None"
  shows "map_spmf fst (exec_gpv (game_oracle b None False K) (sim2 \<sigma> \<A> eks rss xs) (rinit, Map.empty))
       = (let \<iota> = arun \<sigma> (astep n d M \<kappa>) (d + M * \<kappa>) aidx0 (\<lambda>\<iota>. pv \<iota> eks rss) in
          body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss))"
proof -
  define \<iota> where "\<iota> = arun \<sigma> (astep n d M \<kappa>) (d + M * \<kappa>) aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)"
  define C where "C = fst \<iota>"
  have "\<iota> \<in> asets n d M \<kappa> C0" unfolding \<iota>_def by (rule arun_asets) (rule aidx0_asets)
  then have Csub: "C \<subseteq> {..<n}" and Ccard: "card C \<le> d" by (simp_all add: asets_def C_def)
  have fC: "finite C" using Csub by (rule finite_subset) simp
  show ?thesis
  proof (cases "oksim \<iota> rss")
    case False
    then show ?thesis by (simp add: sim2_def \<iota>_def[symmetric] Let_def body2_def)
  next
    case True
    let ?st = "rinit\<lparr>rcorrupted := C\<rparr>"
    let ?k2 = "\<lambda>T :: ('slot, 'c) rquery \<rightharpoonup> ('ek, 'dk, 'sh, 'c, 'k) ranswer. sim3 \<A> \<iota> eks rss xs (\<lambda>s i. sh_ans (T (QShare i s)))"
    define ans2 :: "('slot, 'c) rquery \<Rightarrow> ('ek, 'dk, 'sh, 'c, 'k) ranswer"
      where "ans2 q = (case q of QShare j s \<Rightarrow> AShare (sh_of K s ! j) | _ \<Rightarrow> ARefused)" for q
    define T2 where "T2 = (\<lambda>q. if q \<in> set (ashq C) then Some (ans2 q) else None)"
    have s2: "sim2 \<sigma> \<A> eks rss xs = corrupt_all (sorted_list_of_set C) (ask_all (ashq C) Map.empty ?k2)"
      using True by (simp add: sim2_def \<iota>_def[symmetric] C_def Let_def)
    have r0: "rinit\<lparr>rcorrupted := rcorrupted rinit \<union> set (sorted_list_of_set C)\<rparr> = ?st"
      using fC by (simp add: rinit_def)
    have c0: "exec_gpv (game_oracle b None False K) (corrupt_all (sorted_list_of_set C) (ask_all (ashq C) Map.empty ?k2)) (rinit, Map.empty)
          = exec_gpv (game_oracle b None False K) (ask_all (ashq C) Map.empty ?k2)
              (rinit\<lparr>rcorrupted := rcorrupted rinit \<union> set (sorted_list_of_set C)\<rparr>, Map.empty)"
      using exec_corrupt_all[where js="sorted_list_of_set C" and st=rinit and L=Map.empty and b=b and K=K
          and g="ask_all (ashq C) Map.empty ?k2"] fC Csub Ccard
      by (simp add: rinit_def)
    have 1: "exec_gpv (game_oracle b None False K) (sim2 \<sigma> \<A> eks rss xs) (rinit, Map.empty)
          = exec_gpv (game_oracle b None False K) (ask_all (ashq C) Map.empty ?k2) (?st, Map.empty)"
      unfolding s2 using c0 by (simp only: r0)
    have 2: "exec_gpv (game_oracle b None False K) (ask_all (ashq C) Map.empty ?k2) (?st, Map.empty)
          = exec_gpv (game_oracle b None False K) (?k2 T2) (?st, Map.empty)"
      unfolding T2_def
    proof (rule exec_ask_all)
      fix q :: "('slot, 'c) rquery" assume "q \<in> set (ashq C)"
      then obtain j s where q: "q = QShare j s" "j \<in> C" "s \<in> slots" using fC by (auto simp add: ashq_def)
      show "game_oracle b None False K (?st, Map.empty) q = return_spmf (ans2 q, (?st, Map.empty))"
        by (simp add: q ans2_def get_share_def)
    qed
    have f: "simf \<iota> eks rss (\<lambda>s i. sh_ans (T2 (QShare i s))) = simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)"
    proof (intro ext)
      fix j s v
      show "simf \<iota> eks rss (\<lambda>s i. sh_ans (T2 (QShare i s))) j s v = simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i) j s v"
      proof (cases "map_of (zip slot_list [0..<M]) s")
        case None show ?thesis unfolding simf_def None by simp
      next
        case (Some i)
        then have s: "s \<in> slots" by (auto dest!: map_of_SomeD set_zip_leftD)
        have "tr C w (\<lambda>i. sh_ans (T2 (QShare i s))) = tr C w (\<lambda>i. sh_of K s ! i)" for w
          by (rule tr_local) (use s fC in \<open>auto simp add: T2_def ashq_def ans2_def\<close>)
        then show ?thesis unfolding simf_def Some by (simp add: C_def)
      qed
    qed
    have 3: "map_spmf fst (exec_gpv (game_oracle b None False K) (?k2 T2) (?st, Map.empty))
          = map_spmf fst (exec_gpv (game_oracle b None False (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K))
              (\<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs)) (?st, Map.empty))"
    proof -
      have "map_spmf fst (exec_gpv (game_oracle b None False K) (?k2 T2) (?st, Map.empty))
          = map_spmf (\<lambda>x. fst (fst x)) (exec_gpv (game_oracle b None False K)
              (inline (cv (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i))) (\<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs)) ()) (?st, Map.empty))"
        by (simp add: sim3_def f exec_gpv_bind map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
      also have "\<dots> = map_spmf fst (exec_gpv (game_oracle b None False (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K))
              (\<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs)) (?st, Map.empty))"
      proof (rule exec_cv[OF K])
        have "rcorrupted (rinit\<lparr>rcorrupted := C\<rparr>) = C" by (simp add: rinit_def)
        then show "rcorrupted (fst (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty :: nat \<rightharpoonup> 'sh)) \<subseteq> {..<n}"
          using Csub by simp
      qed
      finally show ?thesis .
    qed
    show ?thesis unfolding 1 2 3 using True by (simp add: \<iota>_def[symmetric] C_def Let_def body2_def)
  qed
qed

subsection \<open>Reading the slots by index\<close>

lemma by_index:
  assumes l: "length rss = M" "length ks = M" "length xs = M"
  shows "pview' \<iota> (zip rss (zip ks xs)) = pv \<iota> (map (ek_of (map_of (zip slot_list ks))) slot_list) rss"
    and "list_all (\<lambda>p. p \<noteq> None) (pposts' \<iota> (zip rss (zip ks xs))) \<longleftrightarrow> oksim \<iota> rss"
    and "oksim \<iota> rss \<Longrightarrow> opns_of (pposts' \<iota> (zip rss (zip ks xs))) = os \<iota> (map (ek_of (map_of (zip slot_list ks))) slot_list) rss xs"
    and "oksim \<iota> rss \<Longrightarrow> K_of (pposts' \<iota> (zip rss (zip ks xs)))
          = trK n (simf \<iota> (map (ek_of (map_of (zip slot_list ks))) slot_list) rss (\<lambda>s i. sh_of (map_of (zip slot_list ks)) s ! i))
              (map_of (zip slot_list ks))"
proof -
  define K where "K = map_of (zip slot_list ks)"
  define eks where "eks = map (ek_of K) slot_list"
  define ws where "ws = zip rss (zip ks xs)"
  have Kn: "K (slot_list ! i) = Some (ks ! i)" if "i < M" for i
    unfolding K_def using that l distinct_slots by (simp add: map_of_zip_nth)
  have ekn: "eks ! i = fst (ks ! i)" if "i < M" for i
    using that Kn[OF that] by (simp add: eks_def ek_of_def)
  have wn: "ws ! i = (rss ! i, ks ! i, xs ! i)" if "i < M" for i
    using that l by (simp add: ws_def)
  show "pview' \<iota> (zip rss (zip ks xs)) = pv \<iota> (map (ek_of (map_of (zip slot_list ks))) slot_list) rss"
    unfolding pview'_def pv_def ws_def[symmetric] K_def[symmetric] eks_def[symmetric]
    by (rule map_cong[OF refl]) (simp add: wn ekn)
  show "list_all (\<lambda>p. p \<noteq> None) (pposts' \<iota> (zip rss (zip ks xs))) \<longleftrightarrow> oksim \<iota> rss"
    unfolding ws_def[symmetric] by (auto simp add: pposts'_def oksim_def list_all_iff spost'_def wn)
  show "opns_of (pposts' \<iota> (zip rss (zip ks xs))) = os \<iota> (map (ek_of (map_of (zip slot_list ks))) slot_list) rss xs"
    if o: "oksim \<iota> rss"
    unfolding opns_of_def pposts'_def os_def map_map o_def ws_def[symmetric] K_def[symmetric] eks_def[symmetric]
    by (rule map_cong[OF refl]) (use o in \<open>simp add: spost'_def oksim_def wn ekn\<close>)
  show "K_of (pposts' \<iota> (zip rss (zip ks xs)))
          = trK n (simf \<iota> (map (ek_of (map_of (zip slot_list ks))) slot_list) rss (\<lambda>s i. sh_of (map_of (zip slot_list ks)) s ! i))
              (map_of (zip slot_list ks))"
    if o: "oksim \<iota> rss"
    unfolding ws_def[symmetric] K_def[symmetric] eks_def[symmetric]
  proof (rule ext)
    fix s
    show "K_of (pposts' \<iota> ws) s = trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K s"
    proof (cases "s \<in> slots")
      case False
      then have "K s = None" unfolding K_def using l by simp
      moreover have "K_of (pposts' \<iota> ws) s = None" using False by (simp add: K_of_def pposts'_def)
      ultimately show ?thesis by (simp add: trK_def)
    next
      case True
      then obtain i where i: "i < M" "s = slot_list ! i" by (auto simp add: in_set_conv_nth)
      have ix: "map_of (zip slot_list [0..<M]) s = Some i"
        using i distinct_slots by (simp add: map_of_zip_nth)
      have oki: "ok (natt (rss ! i) (snd \<iota> i))" using o i(1) by (simp add: oksim_def)
      have "K_of (pposts' \<iota> ws) s = Some (fst (ks ! i), fst (snd (ks ! i)),
          map (\<lambda>j. tr (fst \<iota>) (ssh (pub (fst (ks ! i))) (natt (rss ! i) (snd \<iota> i))) (\<lambda>i'. snd (snd (ks ! i)) ! i') j (snd (snd (ks ! i)) ! j)) [0..<n])"
        unfolding K_of_def pposts'_def i(2) using i(1) distinct_slots oki
        by (simp add: map_of_zip_nth spost'_def wn)
      then show ?thesis
        using Kn[OF i(1)] ekn[OF i(1)] ix i(1)
        by (simp add: trK_def simf_def i(2)[symmetric] sh_of_def)
    qed
  qed
qed

subsection \<open>The theorem\<close>

theorem attempts_real_is_ideal: "real_game b \<sigma> \<A> = release_game b (sim \<sigma> \<A>)"
proof -
  let ?D = "iid (Suc \<kappa>) \<mu>"
  let ?N = "d + M * \<kappa>"
  have R: "real_game b \<sigma> \<A> = iid M att' \<bind> (\<lambda>ws. let \<iota> = corr' \<sigma> ws in body b \<A> \<iota> (pview' \<iota> ws) (pposts' \<iota> ws))"
  proof -
    have "real_game b \<sigma> \<A>
        = map_spmf (\<lambda>zs. let \<iota> = corr \<sigma> zs in (\<iota>, pview \<iota> zs, pposts \<iota> zs)) (iid M att)
          \<bind> (\<lambda>t. body b \<A> (fst t) (fst (snd t)) (snd (snd t)))"
      by (simp add: real_game_def bind_map_spmf o_def Let_def)
    also have "\<dots> = map_spmf (\<lambda>ws. let \<iota> = corr' \<sigma> ws in (\<iota>, pview' \<iota> ws, pposts' \<iota> ws)) (iid M att')
          \<bind> (\<lambda>t. body b \<A> (fst t) (fst (snd t)) (snd (snd t)))"
      by (simp only: pool_adaptive)
    also have "\<dots> = iid M att' \<bind> (\<lambda>ws. let \<iota> = corr' \<sigma> ws in body b \<A> \<iota> (pview' \<iota> ws) (pposts' \<iota> ws))"
      by (simp add: bind_map_spmf o_def Let_def)
    finally show ?thesis .
  qed
  have U: "iid M att' \<bind> F
      = iid M key_and_shares \<bind> (\<lambda>ks. iid M ?D \<bind> (\<lambda>rss. iid M aux \<bind> (\<lambda>xs. F (zip rss (zip ks xs)))))"
    for F :: "('r list \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x) list \<Rightarrow> bool spmf"
  proof -
    have z: "iid M att' = map_spmf (\<lambda>(rss, kx). zip rss kx) (pair_spmf (iid M ?D)
            (map_spmf (\<lambda>(ks, xs). zip ks xs) (pair_spmf (iid M key_and_shares) (iid M aux))))"
      unfolding att'_def by (simp only: iid_unzip)
    have "iid M att' \<bind> F
        = iid M ?D \<bind> (\<lambda>rss. iid M key_and_shares \<bind> (\<lambda>ks. iid M aux \<bind> (\<lambda>xs. F (zip rss (zip ks xs)))))"
      unfolding z by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
    also have "\<dots> = iid M key_and_shares \<bind> (\<lambda>ks. iid M ?D \<bind> (\<lambda>rss. iid M aux \<bind> (\<lambda>xs. F (zip rss (zip ks xs)))))"
      by (rule bind_commute_spmf)
    finally show ?thesis .
  qed
  have I: "release_game b (sim \<sigma> \<A>) = iid M key_and_shares \<bind> (\<lambda>ks. iid M ?D \<bind> (\<lambda>rss. iid M aux \<bind> (\<lambda>xs.
        let K = map_of (zip slot_list ks); eks = map (ek_of K) slot_list;
            \<iota> = arun \<sigma> (astep n d M \<kappa>) ?N aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)
        in body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss))))"
  proof -
    have per: "map_spmf fst (exec_gpv (game_oracle b None False K) (sim \<sigma> \<A>) (rinit, Map.empty))
        = iid M ?D \<bind> (\<lambda>rss. iid M aux \<bind> (\<lambda>xs.
            let eks = map (ek_of K) slot_list; \<iota> = arun \<sigma> (astep n d M \<kappa>) ?N aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)
            in body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss)))"
      if K: "\<And>s. s \<in> slots \<Longrightarrow> K s \<noteq> None" for K
    proof -
      define ans1 :: "('slot, 'c) rquery \<Rightarrow> ('ek, 'dk, 'sh, 'c, 'k) ranswer"
        where "ans1 q = (case q of QEk s \<Rightarrow> AEk (ek_of K s) | _ \<Rightarrow> ARefused)" for q
      define T1 where "T1 = (\<lambda>q. if q \<in> set (map QEk slot_list) then Some (ans1 q) else None)"
      let ?k1 = "\<lambda>T :: ('slot, 'c) rquery \<rightharpoonup> ('ek, 'dk, 'sh, 'c, 'k) ranswer. do {
         rx \<leftarrow> lift_spmf (pair_spmf (iid M ?D) (iid M aux));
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
          = pair_spmf (iid M ?D) (iid M aux) \<bind> (\<lambda>rx. map_spmf fst (exec_gpv (game_oracle b None False K)
              (sim2 \<sigma> \<A> (map (ek_of K) slot_list) (fst rx) (snd rx)) (rinit, Map.empty)))"
        by (simp add: eks exec_gpv_bind map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
      also have "\<dots> = iid M ?D \<bind> (\<lambda>rss. iid M aux \<bind> (\<lambda>xs.
            let eks = map (ek_of K) slot_list; \<iota> = arun \<sigma> (astep n d M \<kappa>) ?N aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)
            in body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss)))"
        by (simp add: exec_sim2[OF K] pair_spmf_alt_def bind_spmf_assoc Let_def)
      finally show ?thesis unfolding a .
    qed
    have "release_game b (sim \<sigma> \<A>) = iid M key_and_shares \<bind> (\<lambda>ks.
        map_spmf fst (exec_gpv (game_oracle b None False (map_of (zip slot_list ks))) (sim \<sigma> \<A>) (rinit, Map.empty)))"
      by (simp add: release_game_def guessed_game_def f_keygen_def bind_map_spmf o_def split_def map_spmf_conv_bind_spmf)
    also have "\<dots> = iid M key_and_shares \<bind> (\<lambda>ks. iid M ?D \<bind> (\<lambda>rss. iid M aux \<bind> (\<lambda>xs.
        let K = map_of (zip slot_list ks); eks = map (ek_of K) slot_list;
            \<iota> = arun \<sigma> (astep n d M \<kappa>) ?N aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)
        in body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss))))"
    proof (rule bind_spmf_cong[OF refl])
      fix ks assume "ks \<in> set_spmf (iid M key_and_shares)"
      then have lk: "length ks = M" by (rule set_iid_length)
      show "map_spmf fst (exec_gpv (game_oracle b None False (map_of (zip slot_list ks))) (sim \<sigma> \<A>) (rinit, Map.empty))
          = iid M ?D \<bind> (\<lambda>rss. iid M aux \<bind> (\<lambda>xs.
        let K = map_of (zip slot_list ks); eks = map (ek_of K) slot_list;
            \<iota> = arun \<sigma> (astep n d M \<kappa>) ?N aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)
        in body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss)))"
        by (subst per) (use lk in \<open>simp_all add: Let_def\<close>)
    qed
    finally show ?thesis .
  qed
  show ?thesis unfolding R U I
  proof (intro bind_spmf_cong refl)
    fix ks rss xs
    assume "ks \<in> set_spmf (iid M key_and_shares)" "rss \<in> set_spmf (iid M ?D)" "xs \<in> set_spmf (iid M aux)"
    then have l: "length rss = M" "length ks = M" "length xs = M" by (auto dest: set_iid_length)
    have bb: "body b \<A> \<iota> (pv \<iota> (map (ek_of (map_of (zip slot_list ks))) slot_list) rss) (pposts' \<iota> (zip rss (zip ks xs)))
        = body2 b \<A> \<iota> (pv \<iota> (map (ek_of (map_of (zip slot_list ks))) slot_list) rss)
            (os \<iota> (map (ek_of (map_of (zip slot_list ks))) slot_list) rss xs)
            (trK n (simf \<iota> (map (ek_of (map_of (zip slot_list ks))) slot_list) rss (\<lambda>s i. sh_of (map_of (zip slot_list ks)) s ! i))
               (map_of (zip slot_list ks)))
            (oksim \<iota> rss)" for \<iota>
    proof (cases "oksim \<iota> rss")
      case True
      show ?thesis
        unfolding body_def by_index(2)[OF l] by_index(3)[OF l True] by_index(4)[OF l True] by (rule refl)
    next
      case False
      show ?thesis unfolding body_def by_index(2)[OF l] body2_def using False by simp
    qed
    show "(let \<iota> = corr' \<sigma> (zip rss (zip ks xs)) in body b \<A> \<iota> (pview' \<iota> (zip rss (zip ks xs))) (pposts' \<iota> (zip rss (zip ks xs))))
        = (let K = map_of (zip slot_list ks); eks = map (ek_of K) slot_list;
            \<iota> = arun \<sigma> (astep n d M \<kappa>) ?N aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)
        in body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss))"
      by (simp add: Let_def corr'_def bb by_index(1)[OF l])
  qed
qed

text \<open>
  With aborts and re-runs before the opening, adaptive corruptions and erasures, the protocol
  game is still bounded by the IND-CCA advantage of the release reduction run on the simulator.
\<close>

theorem attempts_secure:
  "real_adv \<sigma> \<A> \<le> M * cca_adv (release_reduction (sim \<sigma> \<A>))"
  unfolding real_adv_def attempts_real_is_ideal using release_secure[of "sim \<sigma> \<A>"] by (simp add: release_adv_def)

end

section \<open>Every session of \<open>adaptive_keygen\<close> is an instance\<close>

locale adaptive_attempts = adaptive_keygen keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub \<mu> view res kp ssh opn aux sopn tr
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and share :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list"
    and pgen :: "'pub spmf"
    and pub :: "'ek \<Rightarrow> 'pub"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and kp :: "'pub \<Rightarrow> 'r \<Rightarrow> 'ek \<times> 'dk"
    and ssh :: "'pub \<Rightarrow> 'r \<Rightarrow> nat \<Rightarrow> 'sh"
    and opn :: "'pub \<Rightarrow> 'r \<Rightarrow> 'o"
    and aux :: "'x spmf"
    and sopn :: "nat set \<Rightarrow> 'r \<Rightarrow> 'ek \<Rightarrow> 'x \<Rightarrow> 'o"
    and tr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'sh \<Rightarrow> 'sh" +
  fixes \<kappa> :: nat
  assumes aa_lossless: "lossless_spmf \<mu>"

sublocale adaptive_attempts \<subseteq> att: attempt_keygen keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub \<mu> view res "\<lambda>_. True" kp ssh opn aux sopn tr "{}" \<kappa>
proof
  interpret g: attempt_game keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub \<mu> view res "\<lambda>_. True" kp ssh opn aux sopn tr "{}" \<kappa> ..
  show "view C r = res C (view C' r)" if "C \<subseteq> C'" for C C' r using that by (rule view_res)
  show "tr C w g = tr C w g'" if "\<And>j. j \<in> C \<Longrightarrow> g j = g' j" for C g g' w using that by (rule tr_local)
  show "lossless_spmf \<mu>" by (rule aa_lossless)
  show "{} \<subseteq> {..<n}" "card ({} :: nat set) \<le> d" by simp_all
  show "map_spmf (\<lambda>z. (fst z, view C (snd z), g.spost (fst z) (snd z))) (pair_spmf pgen \<mu>)
     = map_spmf (\<lambda>w. (pub (fst (fst (snd w))), view C (fst w), g.spost' C (fst w) (fst (snd w)) (snd (snd w))))
         (pair_spmf \<mu> (pair_spmf key_and_shares aux))"
    if C: "C \<subseteq> {..<n}" "card C \<le> d" for C
  proof -
    define H where "H = (\<lambda>t :: 'pub \<times> 'v \<times> 'o \<times> ('ek \<times> 'dk) \<times> 'sh list. (fst t, fst (snd t), Some (snd (snd t))))"
    have "map_spmf (\<lambda>z. (fst z, view C (snd z), g.spost (fst z) (snd z))) (pair_spmf pgen \<mu>)
        = map_spmf H (map_spmf (\<lambda>(\<pi>, r). (\<pi>, view C r, opn \<pi> r, kp \<pi> r, map (ssh \<pi> r) [0..<n])) (pair_spmf pgen \<mu>))"
      by (simp add: spmf.map_comp o_def split_def H_def g.spost_def)
    also have "\<dots> = map_spmf H (map_spmf (\<lambda>(r, (ek, dk, sh), x). (pub ek, view C r, sopn C r ek x, (ek, dk),
            map (\<lambda>j. tr C (ssh (pub ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n]))
         (pair_spmf \<mu> (pair_spmf key_and_shares aux)))"
      by (simp only: pre_open_static[OF C])
    also have "\<dots> = map_spmf (\<lambda>w. (pub (fst (fst (snd w))), view C (fst w), g.spost' C (fst w) (fst (snd w)) (snd (snd w))))
         (pair_spmf \<mu> (pair_spmf key_and_shares aux))"
      by (simp add: spmf.map_comp o_def split_def H_def g.spost'_def)
    finally show ?thesis .
  qed
qed

text \<open>The core session with re-runs, and its instance.\<close>

locale core_attempts = core_session rho_gen enc rho_of that_of A Ls Le bl encaps decaps kem_key_gen n d slot_list
  for rho_gen :: "'rho spmf"
    and enc :: "'rho \<Rightarrow> ('m::finite \<Rightarrow> gf3329) \<Rightarrow> 'ek"
    and rho_of :: "'ek \<Rightarrow> 'rho"
    and that_of :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and A :: "'rho \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and Ls Le :: "('b::finite \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and bl :: "'b list"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m + 'w::finite \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list" +
  fixes \<kappa> :: nat

context core_session
begin

lemma smu_lossless: "lossless_spmf smu"
proof -
  have "(1 :: gf3329) \<in> gf_units" by (simp add: gf_units_def)
  then have "gf_units \<noteq> {}" by auto
  then have "lossless_spmf (spmf_of_set gf_units)" by simp
  then show ?thesis by (simp add: smu_def pair_spmf_alt_def lossless_iid)
qed

lemma smuz_lossless: "lossless_spmf (smuz :: ('b, 'w) zrand spmf)"
  by (simp add: smuz_def pair_spmf_alt_def smu_lossless lossless_rmu)

end

sublocale core_attempts \<subseteq> adaptive_attempts bits_keygen encaps decaps kem_key_gen n d "shamir_share (gf_points n) d" slot_list
    rho_gen rho_of smuz cviewz cresz ckpz csshz copnz caux csopnz ctrz \<kappa>
  by unfold_locales (rule smuz_lossless)

context core_attempts
begin

theorem core_attempts_real_is_ideal: "att.real_game b \<sigma> \<A> = release_game b (att.sim \<sigma> \<A>)"
  by (rule att.attempts_real_is_ideal)

theorem core_attempts_secure:
  "att.real_adv \<sigma> \<A> \<le> length slot_list * cca_adv (release_reduction (att.sim \<sigma> \<A>))"
  by (rule att.attempts_secure)

end

global_interpretation toy_attempts: core_attempts "return_spmf ()" "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek (v :: unit + unit \<Rightarrow> gf3329). toy_decaps (ek ()) (fst (vsplit v))" "spmf_of_set UNIV" 4 1 "[0, 1, 2 :: nat]" 2
  by (rule core_attempts.intro) (rule toy_core.core_session_axioms)

end
