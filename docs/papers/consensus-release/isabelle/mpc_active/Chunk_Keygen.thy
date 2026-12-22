theory Chunk_Keygen
  imports Session_Pool
begin

text \<open>
  Key generation by sessions that yield several keys each, with aborts, adaptive corruptions
  and erasures, composed with the release game of \<open>Threshold_Release\<close>.

  A session yields l keys (in the packed protocol: one key per slot point of every chunk). The
  release game has one slot per key, as before: a slot is released and challenged by itself.
  With S sessions the slot list has \<open>S * l\<close> entries, and slot number k is key \<open>k mod l\<close> of
  session \<open>k div l\<close>. A corruption before the opening gives the adversary the party's whole
  state in the current attempt of every session, which concerns all l keys of each; an abort
  discards an attempt, and so all l keys it would have yielded. A session publishes one
  opening for all its keys. After the opening a party holds, per key, the share it keeps.

  The obligation \<open>pre_open_chunk\<close> is \<open>pre_open_ok\<close> of \<open>Attempts\<close> for such a session: for a fixed
  set C, the view of C in one attempt, together with the opening, the l keys and all kept
  shares if the attempt is \<open>ok\<close>, is distributed as the view of C in an independent attempt
  together with the simulated opening, l independent keys of the ideal functionality, and
  their sharings translated key by key. It is an equality of distributions.

  For l = 1 this is \<open>attempt_keygen\<close> (\<open>Chunk_Instances\<close>).
\<close>

type_synonym ('o, 'ek, 'dk, 'sh) chand = "'o \<times> ('ek \<times> 'dk \<times> 'sh list) list"

locale chunk_game = threshold_release keygen encaps decaps kem_key_gen n d share slot_list
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and share :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list" +
  fixes l :: nat
    and pgen :: "'pub spmf"
    and pub :: "'ek list \<Rightarrow> 'pub"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'r \<Rightarrow> bool"
    and kp :: "'pub \<Rightarrow> 'r \<Rightarrow> nat \<Rightarrow> 'ek \<times> 'dk"
    and ssh :: "'pub \<Rightarrow> 'r \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'sh"
    and opn :: "'pub \<Rightarrow> 'r \<Rightarrow> 'o"
    and aux :: "'x spmf"
    and sopn :: "nat set \<Rightarrow> 'r \<Rightarrow> 'ek list \<Rightarrow> 'x \<Rightarrow> 'o"
    and tr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'sh \<Rightarrow> 'sh"
    and C0 :: "nat set"
    and \<kappa> :: nat
begin

abbreviation M :: nat where "M \<equiv> length slot_list"

text \<open>The number of sessions.\<close>

definition S :: nat where "S = M div l"

text \<open>
  What an attempt hands on: its opening, and for each of its l keys the entry of the key table
  (public key, secret key, the n kept shares). On the simulator's side: the simulated opening,
  and for key u the ideal key with its sharing translated by \<open>tr\<close>, which sees the shares the
  corrupted parties hold of key u in the simulator's run and in the ideal sharing.
\<close>

definition chand :: "'pub \<Rightarrow> 'r \<Rightarrow> ('o, 'ek, 'dk, 'sh) chand" where
  "chand \<pi> r = (opn \<pi> r, map (\<lambda>u. (fst (kp \<pi> r u), snd (kp \<pi> r u), map (ssh \<pi> r u) [0..<n])) [0..<l])"

definition cideal :: "(('ek \<times> 'dk \<times> 'sh list) list \<times> 'x) spmf" where
  "cideal = pair_spmf (iid l key_and_shares) aux"

definition cipub :: "('ek \<times> 'dk \<times> 'sh list) list \<times> 'x \<Rightarrow> 'pub" where
  "cipub w = pub (map fst (fst w))"

definition cshand :: "nat set \<Rightarrow> 'r \<Rightarrow> ('ek \<times> 'dk \<times> 'sh list) list \<times> 'x \<Rightarrow> ('o, 'ek, 'dk, 'sh) chand" where
  "cshand C r w = (sopn C r (map fst (fst w)) (snd w),
     map (\<lambda>u. (fst (fst w ! u), fst (snd (fst w ! u)),
        map (\<lambda>j. tr C (ssh (pub (map fst (fst w))) r u) (\<lambda>i. snd (snd (fst w ! u)) ! i) j (snd (snd (fst w ! u)) ! j)) [0..<n]))
       [0..<l])"

sublocale sd: session_defs n d S \<kappa> C0 pgen \<mu> view res ok chand cideal cipub cshand .

subsection \<open>The game\<close>

definition opns_of :: "('o, 'ek, 'dk, 'sh) chand option list \<Rightarrow> 'o list" where
  "opns_of ps = map (\<lambda>p. fst (the p)) ps"

text \<open>The key table: session i fills the slots \<open>i * l, \<dots>, i * l + l - 1\<close>.\<close>

definition K_of :: "('o, 'ek, 'dk, 'sh) chand option list \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list))" where
  "K_of ps = map_of (zip slot_list (concat (map (\<lambda>p. snd (the p)) ps)))"

definition body2 :: "bool \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2 \<Rightarrow> aidx
    \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list \<Rightarrow> 'o list \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list)) \<Rightarrow> bool \<Rightarrow> bool spmf" where
  "body2 b \<A> \<iota> vs ops K' okb = (if okb then
      map_spmf fst (exec_gpv (game_oracle b None False K') (\<A> \<iota> vs ops) (rinit\<lparr>rcorrupted := fst \<iota>\<rparr>, Map.empty))
    else return_pmf None)"

definition body :: "bool \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2 \<Rightarrow> aidx
    \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list \<Rightarrow> ('o, 'ek, 'dk, 'sh) chand option list \<Rightarrow> bool spmf" where
  "body b \<A> \<iota> vs ps = body2 b \<A> \<iota> vs (opns_of ps) (K_of ps) (list_all (\<lambda>p. p \<noteq> None) ps)"

text \<open>
  The protocol game. S sessions run. Before any opening the adversary (\<open>\<sigma>\<close>) corrupts parties
  and aborts attempts of sessions, each move depending on everything it has seen. If the
  current attempt of every session is \<open>ok\<close>, all sessions open and the adversary (\<open>\<A>\<close>, which
  gets the index reached, its views and the S openings) continues in the release game on the
  \<open>S * l\<close> keys, with the parties corrupted so far corrupted there.
\<close>

definition real_game :: "bool \<Rightarrow> (('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option)
    \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2 \<Rightarrow> bool spmf" where
  "real_game b \<sigma> \<A> = sd.pool_game (body b \<A>) \<sigma>"

definition real_adv :: "(('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option)
    \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2 \<Rightarrow> real" where
  "real_adv \<sigma> \<A> = \<bar>spmf (real_game True \<sigma> \<A>) True - spmf (real_game False \<sigma> \<A>) True\<bar>"

subsection \<open>The simulator\<close>

text \<open>The public keys of session i among the public keys of all slots.\<close>

definition seks :: "'ek list \<Rightarrow> nat \<Rightarrow> 'ek list" where
  "seks eks i = take l (drop (i * l) eks)"

definition pv :: "aidx \<Rightarrow> 'ek list \<Rightarrow> 'r list list \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list" where
  "pv \<iota> eks rss = map (\<lambda>i. sd.sview (fst \<iota>) (snd \<iota> i) (pub (seks eks i)) (rss ! i)) [0..<S]"

definition os :: "aidx \<Rightarrow> 'ek list \<Rightarrow> 'r list list \<Rightarrow> 'x list \<Rightarrow> 'o list" where
  "os \<iota> eks rss xs = map (\<lambda>i. sopn (fst \<iota>) (natt (rss ! i) (snd \<iota> i)) (seks eks i) (xs ! i)) [0..<S]"

definition oksim :: "aidx \<Rightarrow> 'r list list \<Rightarrow> bool" where
  "oksim \<iota> rss \<longleftrightarrow> (\<forall>i<S. ok (natt (rss ! i) (snd \<iota> i)))"

text \<open>The translation of a share of the slot with number k: key \<open>k mod l\<close> of session \<open>k div l\<close>.\<close>

definition simf :: "aidx \<Rightarrow> 'ek list \<Rightarrow> 'r list list \<Rightarrow> ('slot \<Rightarrow> nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'slot \<Rightarrow> 'sh \<Rightarrow> 'sh" where
  "simf \<iota> eks rss g j s v = (case map_of (zip slot_list [0..<M]) s of
       Some k \<Rightarrow> tr (fst \<iota>) (ssh (pub (seks eks (k div l))) (natt (rss ! (k div l)) (snd \<iota> (k div l))) (k mod l)) (g s) j v
     | None \<Rightarrow> v)"

definition ashq :: "nat set \<Rightarrow> ('slot, 'c) rquery list" where
  "ashq C = concat (map (\<lambda>s. map (\<lambda>j. QShare j s) (sorted_list_of_set C)) slot_list)"

text \<open>
  The simulator: read the public key of every slot; run all attempts of every session
  honestly, session i with the public parameters of the keys of its l slots; let the adversary
  make its corruptions and aborts on that run; stop if some current attempt is not \<open>ok\<close>;
  repeat the corruptions towards the functionality; read the corrupted parties' ideal shares
  of every slot; publish the S simulated openings; then pass every query through, translating
  shares.
\<close>

definition sim3 :: "('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2 \<Rightarrow> aidx \<Rightarrow> 'ek list \<Rightarrow> 'r list list \<Rightarrow> 'x list
    \<Rightarrow> ('slot \<Rightarrow> nat \<Rightarrow> 'sh) \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "sim3 \<A> \<iota> eks rss xs g = do {
     (b', _) \<leftarrow> inline (cv (simf \<iota> eks rss g)) (\<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs)) ();
     Done b' }"

definition sim2 :: "(('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option) \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2
    \<Rightarrow> 'ek list \<Rightarrow> 'r list list \<Rightarrow> 'x list \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "sim2 \<sigma> \<A> eks rss xs = (let \<iota> = arun \<sigma> (astep n d S \<kappa>) (d + S * \<kappa>) sd.aidx0 (\<lambda>\<iota>. pv \<iota> eks rss) in
     if oksim \<iota> rss then
       corrupt_all (sorted_list_of_set (fst \<iota>))
         (ask_all (ashq (fst \<iota>)) Map.empty (\<lambda>T. sim3 \<A> \<iota> eks rss xs (\<lambda>s i. sh_ans (T (QShare i s)))))
     else Fail)"

definition sim :: "(('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option) \<Rightarrow> ('pub, 'r, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) astage2
    \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'dk, 'sh, 'c, 'k) ranswer) gpv" where
  "sim \<sigma> \<A> = ask_all (map QEk slot_list) Map.empty (\<lambda>T. do {
     rx \<leftarrow> lift_spmf (pair_spmf (iid S (iid (Suc \<kappa>) \<mu>)) (iid S aux));
     sim2 \<sigma> \<A> (map (\<lambda>s. ek_ans (T (QEk s))) slot_list) (fst rx) (snd rx) })"

end

section \<open>What a session has to satisfy\<close>

locale chunk_keygen = chunk_game keygen encaps decaps kem_key_gen n d share slot_list
    l pgen pub \<mu> view res ok kp ssh opn aux sopn tr C0 \<kappa>
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and share :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list"
    and l :: nat
    and pgen :: "'pub spmf"
    and pub :: "'ek list \<Rightarrow> 'pub"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'r \<Rightarrow> bool"
    and kp :: "'pub \<Rightarrow> 'r \<Rightarrow> nat \<Rightarrow> 'ek \<times> 'dk"
    and ssh :: "'pub \<Rightarrow> 'r \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'sh"
    and opn :: "'pub \<Rightarrow> 'r \<Rightarrow> 'o"
    and aux :: "'x spmf"
    and sopn :: "nat set \<Rightarrow> 'r \<Rightarrow> 'ek list \<Rightarrow> 'x \<Rightarrow> 'o"
    and tr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'sh \<Rightarrow> 'sh"
    and C0 :: "nat set"
    and \<kappa> :: nat +
  assumes l_pos: "0 < l"
    and l_dvd: "l dvd length slot_list"
    and view_res: "C \<subseteq> C' \<Longrightarrow> view C r = res C (view C' r)"
    and tr_local: "(\<And>j. j \<in> C \<Longrightarrow> g j = g' j) \<Longrightarrow> tr C w g = tr C w g'"
    and lossless_mu: "lossless_spmf \<mu>"
    and C0_ok: "C0 \<subseteq> {..<n}" "card C0 \<le> d"
    and pre_open_chunk: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d \<rbrakk> \<Longrightarrow>
       map_spmf (\<lambda>z. (fst z, view C (snd z), if ok (snd z) then Some (chand (fst z) (snd z)) else None)) (pair_spmf pgen \<mu>)
     = map_spmf (\<lambda>w. (cipub (snd w), view C (fst w), if ok (fst w) then Some (cshand C (fst w) (snd w)) else None))
         (pair_spmf \<mu> (pair_spmf (iid l key_and_shares) aux))"

sublocale chunk_keygen \<subseteq> sp: session_pool n d S \<kappa> C0 pgen \<mu> view res ok chand cideal cipub cshand
proof
  show "view C r = res C (view C' r)" if "C \<subseteq> C'" for C C' r using that by (rule view_res)
  show "lossless_spmf \<mu>" by (rule lossless_mu)
  show "C0 \<subseteq> {..<n}" "card C0 \<le> d" by (rule C0_ok)+
  show "map_spmf (\<lambda>z. (fst z, view C (snd z), if ok (snd z) then Some (chand (fst z) (snd z)) else None)) (pair_spmf pgen \<mu>)
     = map_spmf (\<lambda>w. (cipub (snd w), view C (fst w), if ok (fst w) then Some (cshand C (fst w) (snd w)) else None))
         (pair_spmf \<mu> cideal)"
    if "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C
    unfolding cideal_def using that by (rule pre_open_chunk)
qed

context chunk_keygen
begin

lemma M_eq: "S * l = M"
  unfolding S_def using l_dvd by simp

lemma div_lt_S: "k < M \<Longrightarrow> k div l < S"
  using l_pos M_eq by (simp add: div_less_iff_less_mult)

subsection \<open>What the simulator's run amounts to, for a fixed table of the functionality\<close>

lemma exec_sim2:
  assumes K: "\<And>s. s \<in> slots \<Longrightarrow> K s \<noteq> None"
  shows "map_spmf fst (exec_gpv (game_oracle b None False K) (sim2 \<sigma> \<A> eks rss xs) (rinit, Map.empty))
       = (let \<iota> = arun \<sigma> (astep n d S \<kappa>) (d + S * \<kappa>) sd.aidx0 (\<lambda>\<iota>. pv \<iota> eks rss) in
          body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss))"
proof -
  define \<iota> where "\<iota> = arun \<sigma> (astep n d S \<kappa>) (d + S * \<kappa>) sd.aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)"
  define C where "C = fst \<iota>"
  have "\<iota> \<in> asets n d S \<kappa> C0" unfolding \<iota>_def by (rule arun_asets) (rule sp.aidx0_asets)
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
  assumes l: "length rss = S" "length ks = M" "length xs = S"
  defines "ws \<equiv> zip rss (zip (chop l S ks) xs)"
    and "K \<equiv> map_of (zip slot_list ks)"
  defines "eks \<equiv> map (ek_of K) slot_list"
  shows "sd.pview' \<iota> ws = pv \<iota> eks rss"
    and "list_all (\<lambda>p. p \<noteq> None) (sd.pposts' \<iota> ws) \<longleftrightarrow> oksim \<iota> rss"
    and "oksim \<iota> rss \<Longrightarrow> opns_of (sd.pposts' \<iota> ws) = os \<iota> eks rss xs"
    and "oksim \<iota> rss \<Longrightarrow> K_of (sd.pposts' \<iota> ws) = trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K"
proof -
  define ck where "ck i = take l (drop (i * l) ks)" for i
  have Kn: "K (slot_list ! k) = Some (ks ! k)" if "k < M" for k
    unfolding K_def using that l distinct_slots by (simp add: map_of_zip_nth)
  have eks: "eks = map fst ks"
    unfolding eks_def by (rule nth_equalityI) (use l Kn in \<open>simp_all add: ek_of_def\<close>)
  have sek: "seks eks i = map fst (ck i)" for i
    by (simp add: seks_def eks ck_def take_map drop_map)
  have wn: "ws ! i = (rss ! i, ck i, xs ! i)" if "i < S" for i
    using that l by (simp add: ws_def chop_nth ck_def)
  have ckn: "ck (k div l) ! (k mod l) = ks ! k" if "k < M" for k
  proof -
    have m: "k mod l < l" using l_pos by simp
    have le: "k div l * l \<le> length ks" using that l(2) div_times_less_eq_dividend[of k l] by linarith
    have "ck (k div l) ! (k mod l) = drop (k div l * l) ks ! (k mod l)" unfolding ck_def using m by simp
    also have "\<dots> = ks ! (k div l * l + k mod l)" using le by simp
    also have "\<dots> = ks ! k" by simp
    finally show ?thesis .
  qed
  show "sd.pview' \<iota> ws = pv \<iota> eks rss"
    unfolding sd.pview'_def pv_def
    by (rule map_cong[OF refl]) (simp add: wn cipub_def sek)
  show ok_iff: "list_all (\<lambda>p. p \<noteq> None) (sd.pposts' \<iota> ws) \<longleftrightarrow> oksim \<iota> rss"
    by (auto simp add: sd.pposts'_def oksim_def list_all_iff sd.spost'_def wn)
  show "opns_of (sd.pposts' \<iota> ws) = os \<iota> eks rss xs" if o: "oksim \<iota> rss"
    unfolding opns_of_def sd.pposts'_def os_def map_map o_def
    by (rule map_cong[OF refl]) (use o in \<open>simp add: sd.spost'_def oksim_def wn cshand_def sek\<close>)
  show "K_of (sd.pposts' \<iota> ws) = trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K" if o: "oksim \<iota> rss"
  proof (rule ext)
    fix s
    define ent where "ent i u = (fst (ck i ! u), fst (snd (ck i ! u)),
        map (\<lambda>j. tr (fst \<iota>) (ssh (pub (map fst (ck i))) (natt (rss ! i) (snd \<iota> i)) u)
               (\<lambda>i'. snd (snd (ck i ! u)) ! i') j (snd (snd (ck i ! u)) ! j)) [0..<n])" for i u
    have "map (\<lambda>p. snd (the p)) (sd.pposts' \<iota> ws) = map (\<lambda>i. map (ent i) [0..<l]) [0..<S]"
      unfolding sd.pposts'_def map_map o_def
      by (rule map_cong[OF refl]) (use o in \<open>simp add: sd.spost'_def oksim_def wn cshand_def ent_def\<close>)
    then have E: "concat (map (\<lambda>p. snd (the p)) (sd.pposts' \<iota> ws)) = map (\<lambda>k. ent (k div l) (k mod l)) [0..<M]"
      by (simp only: concat_map_upt[OF l_pos] M_eq)
    show "K_of (sd.pposts' \<iota> ws) s = trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K s"
    proof (cases "s \<in> slots")
      case False
      then have "K s = None" unfolding K_def using l by simp
      moreover have "K_of (sd.pposts' \<iota> ws) s = None" using False unfolding K_of_def E by simp
      ultimately show ?thesis by (simp add: trK_def)
    next
      case True
      then obtain k where k: "k < M" "s = slot_list ! k" by (auto simp add: in_set_conv_nth)
      have ix: "map_of (zip slot_list [0..<M]) s = Some k"
        using k distinct_slots by (simp add: map_of_zip_nth)
      have "K_of (sd.pposts' \<iota> ws) s = Some (ent (k div l) (k mod l))"
        unfolding K_of_def E k(2) using k(1) distinct_slots by (simp add: map_of_zip_nth)
      then show ?thesis
        using Kn[OF k(1)] ix k(1) ckn[OF k(1)]
        by (simp add: trK_def simf_def k(2)[symmetric] sh_of_def ent_def sek)
    qed
  qed
qed

subsection \<open>The theorem\<close>

theorem chunk_real_is_ideal: "real_game b \<sigma> \<A> = release_game b (sim \<sigma> \<A>)"
proof -
  let ?D = "iid (Suc \<kappa>) \<mu>"
  let ?N = "d + S * \<kappa>"
  have R: "real_game b \<sigma> \<A> = iid S sd.att' \<bind> (\<lambda>ws. let \<iota> = sd.corr' \<sigma> ws in body b \<A> \<iota> (sd.pview' \<iota> ws) (sd.pposts' \<iota> ws))"
    unfolding real_game_def by (rule sp.pool_game_ideal)
  have U: "iid S sd.att' \<bind> F
      = iid M key_and_shares \<bind> (\<lambda>ks. iid S ?D \<bind> (\<lambda>rss. iid S aux \<bind> (\<lambda>xs. F (zip rss (zip (chop l S ks) xs)))))"
    for F :: "('r list \<times> ('ek \<times> 'dk \<times> 'sh list) list \<times> 'x) list \<Rightarrow> bool spmf"
  proof -
    have z: "iid S sd.att' = map_spmf (\<lambda>(rss, kx). zip rss kx) (pair_spmf (iid S ?D)
            (map_spmf (\<lambda>(kss, xs). zip kss xs) (pair_spmf (iid S (iid l key_and_shares)) (iid S aux))))"
      unfolding sd.att'_def unfolding cideal_def by (simp only: iid_unzip)
    have "iid S sd.att' \<bind> F
        = iid S ?D \<bind> (\<lambda>rss. iid S (iid l key_and_shares) \<bind> (\<lambda>kss. iid S aux \<bind> (\<lambda>xs. F (zip rss (zip kss xs)))))"
      unfolding z by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
    also have "\<dots> = iid S (iid l key_and_shares) \<bind> (\<lambda>kss. iid S ?D \<bind> (\<lambda>rss. iid S aux \<bind> (\<lambda>xs. F (zip rss (zip kss xs)))))"
      by (rule bind_commute_spmf)
    also have "\<dots> = iid M key_and_shares \<bind> (\<lambda>ks. iid S ?D \<bind> (\<lambda>rss. iid S aux \<bind> (\<lambda>xs. F (zip rss (zip (chop l S ks) xs)))))"
      unfolding iid_chop M_eq by (simp add: bind_map_spmf o_def)
    finally show ?thesis .
  qed
  have I: "release_game b (sim \<sigma> \<A>) = iid M key_and_shares \<bind> (\<lambda>ks. iid S ?D \<bind> (\<lambda>rss. iid S aux \<bind> (\<lambda>xs.
        let K = map_of (zip slot_list ks); eks = map (ek_of K) slot_list;
            \<iota> = arun \<sigma> (astep n d S \<kappa>) ?N sd.aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)
        in body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss))))"
  proof -
    have per: "map_spmf fst (exec_gpv (game_oracle b None False K) (sim \<sigma> \<A>) (rinit, Map.empty))
        = iid S ?D \<bind> (\<lambda>rss. iid S aux \<bind> (\<lambda>xs.
            let eks = map (ek_of K) slot_list; \<iota> = arun \<sigma> (astep n d S \<kappa>) ?N sd.aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)
            in body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss)))"
      if K: "\<And>s. s \<in> slots \<Longrightarrow> K s \<noteq> None" for K
    proof -
      define ans1 :: "('slot, 'c) rquery \<Rightarrow> ('ek, 'dk, 'sh, 'c, 'k) ranswer"
        where "ans1 q = (case q of QEk s \<Rightarrow> AEk (ek_of K s) | _ \<Rightarrow> ARefused)" for q
      define T1 where "T1 = (\<lambda>q. if q \<in> set (map QEk slot_list) then Some (ans1 q) else None)"
      let ?k1 = "\<lambda>T :: ('slot, 'c) rquery \<rightharpoonup> ('ek, 'dk, 'sh, 'c, 'k) ranswer. do {
         rx \<leftarrow> lift_spmf (pair_spmf (iid S ?D) (iid S aux));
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
          = pair_spmf (iid S ?D) (iid S aux) \<bind> (\<lambda>rx. map_spmf fst (exec_gpv (game_oracle b None False K)
              (sim2 \<sigma> \<A> (map (ek_of K) slot_list) (fst rx) (snd rx)) (rinit, Map.empty)))"
        by (simp add: eks exec_gpv_bind map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
      also have "\<dots> = iid S ?D \<bind> (\<lambda>rss. iid S aux \<bind> (\<lambda>xs.
            let eks = map (ek_of K) slot_list; \<iota> = arun \<sigma> (astep n d S \<kappa>) ?N sd.aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)
            in body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss)))"
        by (simp add: exec_sim2[OF K] pair_spmf_alt_def bind_spmf_assoc Let_def)
      finally show ?thesis unfolding a .
    qed
    have "release_game b (sim \<sigma> \<A>) = iid M key_and_shares \<bind> (\<lambda>ks.
        map_spmf fst (exec_gpv (game_oracle b None False (map_of (zip slot_list ks))) (sim \<sigma> \<A>) (rinit, Map.empty)))"
      by (simp add: release_game_def guessed_game_def f_keygen_def bind_map_spmf o_def split_def map_spmf_conv_bind_spmf)
    also have "\<dots> = iid M key_and_shares \<bind> (\<lambda>ks. iid S ?D \<bind> (\<lambda>rss. iid S aux \<bind> (\<lambda>xs.
        let K = map_of (zip slot_list ks); eks = map (ek_of K) slot_list;
            \<iota> = arun \<sigma> (astep n d S \<kappa>) ?N sd.aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)
        in body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss))))"
    proof (rule bind_spmf_cong[OF refl])
      fix ks assume "ks \<in> set_spmf (iid M key_and_shares)"
      then have lk: "length ks = M" by (rule set_iid_length)
      show "map_spmf fst (exec_gpv (game_oracle b None False (map_of (zip slot_list ks))) (sim \<sigma> \<A>) (rinit, Map.empty))
          = iid S ?D \<bind> (\<lambda>rss. iid S aux \<bind> (\<lambda>xs.
        let K = map_of (zip slot_list ks); eks = map (ek_of K) slot_list;
            \<iota> = arun \<sigma> (astep n d S \<kappa>) ?N sd.aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)
        in body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss)))"
        by (subst per) (use lk in \<open>simp_all add: Let_def\<close>)
    qed
    finally show ?thesis .
  qed
  show ?thesis unfolding R U I
  proof (intro bind_spmf_cong refl)
    fix ks rss xs
    assume "ks \<in> set_spmf (iid M key_and_shares)" "rss \<in> set_spmf (iid S ?D)" "xs \<in> set_spmf (iid S aux)"
    then have l: "length rss = S" "length ks = M" "length xs = S" by (auto dest: set_iid_length)
    define ws where "ws = zip rss (zip (chop l S ks) xs)"
    define K where "K = map_of (zip slot_list ks)"
    define eks where "eks = map (ek_of K) slot_list"
    note bi = by_index[OF l, folded ws_def K_def, folded eks_def]
    have bb: "body b \<A> \<iota> (pv \<iota> eks rss) (sd.pposts' \<iota> ws)
        = body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss)" for \<iota>
    proof (cases "oksim \<iota> rss")
      case True
      show ?thesis unfolding body_def bi(2) bi(3)[OF True] bi(4)[OF True] by (rule refl)
    next
      case False
      show ?thesis unfolding body_def bi(2) body2_def using False by simp
    qed
    show "(let \<iota> = sd.corr' \<sigma> (zip rss (zip (chop l S ks) xs))
           in body b \<A> \<iota> (sd.pview' \<iota> (zip rss (zip (chop l S ks) xs))) (sd.pposts' \<iota> (zip rss (zip (chop l S ks) xs))))
        = (let K = map_of (zip slot_list ks); eks = map (ek_of K) slot_list;
            \<iota> = arun \<sigma> (astep n d S \<kappa>) ?N sd.aidx0 (\<lambda>\<iota>. pv \<iota> eks rss)
        in body2 b \<A> \<iota> (pv \<iota> eks rss) (os \<iota> eks rss xs) (trK n (simf \<iota> eks rss (\<lambda>s i. sh_of K s ! i)) K) (oksim \<iota> rss))"
      unfolding ws_def[symmetric] K_def[symmetric] Let_def eks_def[symmetric]
      by (simp add: sd.corr'_def bb bi(1))
  qed
qed

text \<open>
  Sessions that yield l keys each, with aborts and re-runs before the opening, adaptive
  corruptions and erasures: the protocol game is the release game on the single keys run by
  the simulator, so its advantage is at most the number of keys times the IND-CCA advantage
  of the release reduction run on the simulator.
\<close>

theorem chunk_secure:
  "real_adv \<sigma> \<A> \<le> M * cca_adv (release_reduction (sim \<sigma> \<A>))"
  unfolding real_adv_def chunk_real_is_ideal using release_secure[of "sim \<sigma> \<A>"] by (simp add: release_adv_def)

end

end
