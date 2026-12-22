theory Chunk_Instances
  imports Chunk_Keygen
begin

text \<open>
  Two instances of \<open>chunk_keygen\<close>.

  With one key per session it is \<open>attempt_keygen\<close>: every session of \<open>Attempts\<close> is a chunk
  session, its game and its simulator are the chunk game and the chunk simulator, and the
  theorem of \<open>Attempts\<close> is the chunk theorem.

  With two keys per session: a toy session in which the two secret keys are the two slot
  values of one sharing, so that a corrupted party's state (one share of that sharing) concerns
  both keys at once and the session is not a product of two one-key sessions.
\<close>

section \<open>One key per session\<close>

lemma iid_1: "iid (Suc 0) q = map_spmf (\<lambda>k. [k]) q"
  by (simp add: map_spmf_conv_bind_spmf)

definition one_hand :: "'o \<times> ('ek \<times> 'dk) \<times> 'sh list \<Rightarrow> ('o, 'ek, 'dk, 'sh) chand" where
  "one_hand t = (fst t, [(fst (fst (snd t)), snd (fst (snd t)), snd (snd t))])"

context attempt_keygen
begin

sublocale ch1: chunk_keygen keygen encaps decaps kem_key_gen n d share slot_list
    "Suc 0" pgen "\<lambda>eks. pub (hd eks)" \<mu> view res ok "\<lambda>\<pi> r u. kp \<pi> r" "\<lambda>\<pi> r u. ssh \<pi> r" opn aux
    "\<lambda>C r eks. sopn C r (hd eks)" tr C0 \<kappa>
proof
  interpret g: chunk_game keygen encaps decaps kem_key_gen n d share slot_list
    "Suc 0" pgen "\<lambda>eks. pub (hd eks)" \<mu> view res ok "\<lambda>\<pi> r u. kp \<pi> r" "\<lambda>\<pi> r u. ssh \<pi> r" opn aux
    "\<lambda>C r eks. sopn C r (hd eks)" tr C0 \<kappa> ..
  show "0 < Suc 0" by simp
  show "Suc 0 dvd length slot_list" by simp
  show "view C r = res C (view C' r)" if "C \<subseteq> C'" for C C' r using that by (rule view_res)
  show "tr C w g = tr C w g'" if "\<And>j. j \<in> C \<Longrightarrow> g j = g' j" for C g g' w using that by (rule tr_local)
  show "lossless_spmf \<mu>" by (rule lossless_mu)
  show "C0 \<subseteq> {..<n}" "card C0 \<le> d" by (rule C0_ok)+
  show "map_spmf (\<lambda>z. (fst z, view C (snd z), if ok (snd z) then Some (g.chand (fst z) (snd z)) else None)) (pair_spmf pgen \<mu>)
     = map_spmf (\<lambda>w. (g.cipub (snd w), view C (fst w), if ok (fst w) then Some (g.cshand C (fst w) (snd w)) else None))
         (pair_spmf \<mu> (pair_spmf (iid (Suc 0) key_and_shares) aux))"
    if C: "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C
  proof -
    define cp where "cp \<pi> r = (if ok r then Some (g.chand \<pi> r) else None)" for \<pi> r
    define cp' where "cp' r w = (if ok r then Some (g.cshand C r w) else None)" for r w
    define H where "H = (\<lambda>t :: 'pub \<times> 'v \<times> ('o \<times> ('ek \<times> 'dk) \<times> 'sh list) option.
        (fst t, fst (snd t), map_option one_hand (snd (snd t))))"
    have a: "cp \<pi> r = map_option one_hand (spost \<pi> r)" for \<pi> r
      by (simp add: cp_def one_hand_def spost_def g.chand_def)
    have b: "cp' r ([k], x) = map_option one_hand (spost' C r k x)" for r k x
      by (simp add: cp'_def one_hand_def spost'_def g.cshand_def)
    have c: "g.cipub ([k], x) = pub (fst k)" for k x
      by (simp add: g.cipub_def)
    have "map_spmf (\<lambda>z. (fst z, view C (snd z), cp (fst z) (snd z))) (pair_spmf pgen \<mu>)
        = map_spmf H (map_spmf (\<lambda>z. (fst z, view C (snd z), spost (fst z) (snd z))) (pair_spmf pgen \<mu>))"
      by (simp add: spmf.map_comp o_def H_def a)
    also have "\<dots> = map_spmf H (map_spmf (\<lambda>w. (pub (fst (fst (snd w))), view C (fst w), spost' C (fst w) (fst (snd w)) (snd (snd w))))
         (pair_spmf \<mu> (pair_spmf key_and_shares aux)))"
      by (simp only: pre_open_ok[OF C])
    also have "\<dots> = \<mu> \<bind> (\<lambda>r. key_and_shares \<bind> (\<lambda>k. aux \<bind> (\<lambda>x.
          return_spmf (g.cipub ([k], x), view C r, cp' r ([k], x)))))"
      by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc H_def b c)
    also have "\<dots> = map_spmf (\<lambda>w. (g.cipub (snd w), view C (fst w), cp' (fst w) (snd w)))
         (pair_spmf \<mu> (pair_spmf (iid (Suc 0) key_and_shares) aux))"
      by (simp add: iid_1 pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    finally show ?thesis by (simp only: cp_def cp'_def)
  qed
qed

lemma ch1_S: "ch1.S = M"
  by (simp add: ch1.S_def)

lemma ch1_spost: "ch1.sd.spost \<pi> r = map_option one_hand (spost \<pi> r)"
  by (simp add: ch1.sd.spost_def spost_def ch1.chand_def one_hand_def)

lemma ch1_pview: "ch1.sd.pview \<iota> zs = pview \<iota> zs"
  unfolding ch1.sd.pview_def ch1.sd.sview_def pview_def sview_def unfolding ch1_S by (rule refl)

lemma ch1_corr: "ch1.sd.corr \<sigma> zs = corr \<sigma> zs"
  unfolding ch1.sd.corr_def corr_def ch1.sd.aidx0_def aidx0_def unfolding ch1_pview unfolding ch1_S by (rule refl)

lemma ch1_pposts: "ch1.sd.pposts \<iota> zs = map (map_option one_hand) (pposts \<iota> zs)"
  unfolding ch1.sd.pposts_def pposts_def ch1_spost unfolding ch1_S by (simp add: o_def)

lemma ch1_att: "ch1.sd.att = att"
  by (simp add: ch1.sd.att_def att_def)

lemma ch1_body: "ch1.body b \<A> \<iota> vs (map (map_option one_hand) ps) = body b \<A> \<iota> vs ps"
proof (cases "list_all (\<lambda>p. p \<noteq> None) ps")
  case True
  have o: "ch1.opns_of (map (map_option one_hand) ps) = opns_of ps"
    unfolding ch1.opns_of_def opns_of_def map_map o_def
  proof (rule map_cong[OF refl])
    fix x assume "x \<in> set ps"
    then have "x \<noteq> None" using True unfolding list_all_iff by blast
    then obtain y where "x = Some y" by blast
    then show "fst (the (map_option one_hand x)) = fst (the x)" by (simp add: one_hand_def)
  qed
  have "concat (map (\<lambda>p. snd (the p)) (map (map_option one_hand) ps))
      = map (\<lambda>p. (fst (fst (snd (the p))), snd (fst (snd (the p))), snd (snd (the p)))) ps"
    using True by (induction ps) (auto simp add: one_hand_def)
  then have k: "ch1.K_of (map (map_option one_hand) ps) = K_of ps" by (simp add: ch1.K_of_def K_of_def)
  have a: "list_all (\<lambda>p. p \<noteq> None) (map (map_option one_hand) ps)"
    using True by (induction ps) auto
  show ?thesis unfolding ch1.body_def body_def o k using a True by (simp add: ch1.body2_def body2_def)
next
  case False
  then have a: "\<not> list_all (\<lambda>p. p \<noteq> None) (map (map_option one_hand) ps)"
    by (induction ps) auto
  show ?thesis unfolding ch1.body_def body_def using a False by (simp add: ch1.body2_def body2_def)
qed

text \<open>The chunk game with one key per session is the game of \<open>Attempts\<close>.\<close>

theorem ch1_real_game: "ch1.real_game b \<sigma> \<A> = real_game b \<sigma> \<A>"
  unfolding ch1.real_game_def ch1.sd.pool_game_def real_game_def
  unfolding ch1_att ch1_corr ch1_pview ch1_pposts
  unfolding ch1_body ch1_S by (rule refl)

lemma ch1_seks:
  assumes "i < length eks"
  shows "ch1.seks eks i = [eks ! i]"
proof -
  have "take 1 (drop i eks) = take 1 (eks ! i # drop (Suc i) eks)" by (simp only: Cons_nth_drop_Suc[OF assms])
  then show ?thesis by (simp add: ch1.seks_def)
qed

lemma ch1_pv: "length eks = M \<Longrightarrow> ch1.pv \<iota> eks rss = pv \<iota> eks rss"
  unfolding ch1.pv_def pv_def ch1_S by (rule map_cong[OF refl]) (simp add: ch1_seks ch1.sd.sview_def sview_def)

lemma ch1_os: "length eks = M \<Longrightarrow> ch1.os \<iota> eks rss xs = os \<iota> eks rss xs"
  unfolding ch1.os_def os_def ch1_S by (rule map_cong[OF refl]) (simp add: ch1_seks)

lemma ch1_oksim: "ch1.oksim \<iota> rss = oksim \<iota> rss"
  by (simp add: ch1.oksim_def oksim_def ch1_S)

lemma ch1_simf:
  assumes l: "length eks = M"
  shows "ch1.simf \<iota> eks rss g = simf \<iota> eks rss g"
proof (intro ext)
  fix j s v
  show "ch1.simf \<iota> eks rss g j s v = simf \<iota> eks rss g j s v"
  proof (cases "map_of (zip slot_list [0..<M]) s")
    case None show ?thesis unfolding ch1.simf_def simf_def None by simp
  next
    case (Some k)
    then have "k < M" by (auto dest!: map_of_SomeD set_zip_rightD)
    then show ?thesis using Some l by (simp add: ch1.simf_def simf_def ch1_seks)
  qed
qed

lemma ch1_sim3: "length eks = M \<Longrightarrow> ch1.sim3 \<A> \<iota> eks rss xs g = sim3 \<A> \<iota> eks rss xs g"
  by (simp add: ch1.sim3_def sim3_def ch1_pv ch1_os ch1_simf)

lemma ch1_sim2: "length eks = M \<Longrightarrow> ch1.sim2 \<sigma> \<A> eks rss xs = sim2 \<sigma> \<A> eks rss xs"
  by (simp add: ch1.sim2_def sim2_def ch1_sim3 ch1_pv ch1_oksim ch1_S
      ch1.sd.aidx0_def aidx0_def ch1.ashq_def ashq_def Let_def cong: if_cong)

text \<open>The chunk simulator with one key per session is the simulator of \<open>Attempts\<close>.\<close>

theorem ch1_sim: "ch1.sim \<sigma> \<A> = sim \<sigma> \<A>"
  unfolding ch1.sim_def sim_def ch1_S by (simp add: ch1_sim2)

text \<open>So the theorem of \<open>Attempts\<close> is the chunk theorem for l = 1.\<close>

theorem attempts_real_is_ideal_by_chunk: "real_game b \<sigma> \<A> = release_game b (sim \<sigma> \<A>)"
  using ch1.chunk_real_is_ideal[of b \<sigma> \<A>] by (simp add: ch1_real_game ch1_sim)

end

section \<open>The extension and deviation locales of one-key sessions are instances of the pool-level ones\<close>

sublocale leak_ext \<subseteq> sx: session_leak_ext n d base.ch1.S \<kappa> C0 pgen \<mu> view res ok
    base.ch1.chand base.ch1.cideal base.ch1.cipub base.ch1.cshand \<mu>' view' res' proj ok' lk G oke
proof
  show "view' C r' = res' C (view' C' r')" if "C \<subseteq> C'" for C C' r' using that by (rule view'_res)
  show "lossless_spmf \<mu>'" by (rule lossless_mu')
  show "map_spmf (\<lambda>r'. (view' C r', if ok' r' then Some (proj r') else None)) \<mu>'
     = map_spmf (\<lambda>t. (G C (view C (fst t)) (snd t), if oke (snd t) \<and> ok (fst t) then Some (fst t) else None))
         (pair_spmf \<mu> lk)"
    if "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C
    using that by (rule leak_ext.ext[OF leak_ext_axioms])
qed

sublocale active_checks \<subseteq> sa: session_active n d base.ch1.S \<kappa> C0 pgen \<mu>h coin view res ok
    base.ch1.chand base.ch1.cideal base.ch1.cipub base.ch1.cshand pre prev \<Delta> valid sh act dview dres
    "\<lambda>\<delta> \<pi> z. one_hand (dopn \<delta> \<pi> z, dkp \<delta> \<pi> z, map (dssh \<delta> \<pi> z) [0..<n])" pass \<epsilon>
proof
  show "finite (range pre)" by (rule fin_pre)
  show "prev (view C (h, \<gamma>)) = pre h" if "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C h \<gamma>
    using that by (rule pre_view)
  show "map_spmf (sh \<delta>) \<mu>h = \<mu>h" if "valid \<delta>" for \<delta> using that by (rule sh_inv)
  show "pre (sh \<delta> h) = act \<delta> (pre h)" if "valid \<delta>" "h \<in> set_spmf \<mu>h" for \<delta> h using that by (rule pre_sh)
  show "inj (act \<delta>)" if "valid \<delta>" for \<delta> using that by (rule act_inj)
  show "dview \<delta> C z = dres C (dview \<delta> C' z)" if "C \<subseteq> C'" for C C' \<delta> z using that by (rule dview_res)
  show "measure (measure_spmf coin) {\<gamma>. pass \<delta> h \<gamma>} \<le> \<epsilon>" if "\<not> valid \<delta>" for \<delta> h using that by (rule sound)
  show "0 \<le> \<epsilon>" by (rule eps_nonneg)
qed

section \<open>Two keys per session: one sharing with two slot values\<close>

text \<open>
  Four parties, degree 1, four slots, two sessions of two keys each. A session draws one
  polynomial P of degree 2 (three uniform coefficients). The secret key of key u is the value
  of P at the slot point of u (0 and the fifth point), the public key is that value plus 1 as
  in the toy KEM of \<open>GF3329\<close>. Party j holds P at its point; this one value is in its state for
  both keys. For storage every key gets a sharing of degree 1 of its own, with the secret at
  0, as the release game expects; the session's opening is the two public keys.
\<close>

type_synonym tv = "unit \<Rightarrow> gf3329"
type_synonym pkr = "tv list \<times> tv list \<times> tv list"
type_synonym pkv = "(nat \<Rightarrow> tv option) \<times> (nat \<Rightarrow> tv option) \<times> (nat \<Rightarrow> tv option)"
type_synonym tk = "(nat \<Rightarrow> tv option) \<times> tv \<times> tv list"
type_synonym pko = "unit \<times> pkv \<times> (gf3329 list, gf3329, tv, tv) chand option"

definition pk_keygen :: "(gf3329 \<times> tv) spmf" where
  "pk_keygen = map_spmf (\<lambda>s. (s () + 1, s)) (spmf_of_set UNIV)"

definition pk_pts :: "gf3329 list" where "pk_pts = gf_points 4"

definition pk_b1 :: gf3329 where "pk_b1 = gf_points 5 ! 4"

definition pk_mu :: "pkr spmf" where
  "pk_mu = pair_spmf (iid 3 (spmf_of_set UNIV)) (pair_spmf (iid (Suc 0) (spmf_of_set UNIV)) (iid (Suc 0) (spmf_of_set UNIV)))"

text \<open>The stored sharing of key u: its secret, a slot value of P, and its coefficients.\<close>

fun pk_q :: "pkr \<Rightarrow> nat \<Rightarrow> tv \<times> tv list" where
  "pk_q (cs, qc0, qc1) u = (pev cs (if u = 0 then 0 else pk_b1), if u = 0 then qc0 else qc1)"

fun pk_view :: "nat set \<Rightarrow> pkr \<Rightarrow> pkv" where
  "pk_view C (cs, qc0, qc1) = ((\<lambda>j. if j \<in> C then Some (pev cs (pk_pts ! j)) else None),
      kview pk_pts C (pev cs 0, qc0), kview pk_pts C (pev cs pk_b1, qc1))"

definition pk_res :: "nat set \<Rightarrow> pkv \<Rightarrow> pkv" where
  "pk_res C v = ((\<lambda>j. if j \<in> C then fst v j else None), (\<lambda>j. if j \<in> C then fst (snd v) j else None),
      (\<lambda>j. if j \<in> C then snd (snd v) j else None))"

definition pk_kp :: "unit \<Rightarrow> pkr \<Rightarrow> nat \<Rightarrow> gf3329 \<times> tv" where
  "pk_kp \<pi> r u = (fst (pk_q r u) () + 1, fst (pk_q r u))"

definition pk_ssh :: "unit \<Rightarrow> pkr \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> tv" where
  "pk_ssh \<pi> r u = ksh pk_pts (pk_q r u)"

definition pk_opn :: "unit \<Rightarrow> pkr \<Rightarrow> gf3329 list" where
  "pk_opn \<pi> r = [fst (pk_kp \<pi> r 0), fst (pk_kp \<pi> r (Suc 0))]"

definition pk_sopn :: "nat set \<Rightarrow> pkr \<Rightarrow> gf3329 list \<Rightarrow> unit \<Rightarrow> gf3329 list" where
  "pk_sopn C r eks x = eks"

definition pk_tr :: "nat set \<Rightarrow> (nat \<Rightarrow> tv) \<Rightarrow> (nat \<Rightarrow> tv) \<Rightarrow> nat \<Rightarrow> tv \<Rightarrow> tv" where
  "pk_tr C = trsh pk_pts (padl 4 (Suc 0) C) C"

interpretation pk_rel: gf3329_release pk_keygen toy_encaps toy_decaps "spmf_of_set UNIV" 4 "Suc 0" "[0, 1, 2, 3 :: nat]"
  by unfold_locales (simp_all add: pk_keygen_def)

global_interpretation toy_chunk: chunk_keygen pk_keygen toy_encaps toy_decaps "spmf_of_set UNIV" 4 "Suc 0"
    "shamir_share (gf_points 4) (Suc 0)" "[0, 1, 2, 3 :: nat]"
    2 "return_spmf ()" "\<lambda>_. ()" pk_mu pk_view pk_res "\<lambda>_. True" pk_kp pk_ssh pk_opn "return_spmf ()" pk_sopn pk_tr "{}" "Suc 0"
proof
  interpret g: chunk_game pk_keygen toy_encaps toy_decaps "spmf_of_set UNIV" 4 "Suc 0"
    "shamir_share (gf_points 4) (Suc 0)" "[0, 1, 2, 3 :: nat]"
    2 "return_spmf ()" "\<lambda>_. ()" pk_mu pk_view pk_res "\<lambda>_. True" pk_kp pk_ssh pk_opn "return_spmf ()" pk_sopn pk_tr "{}" "Suc 0" ..
  show "0 < (2 :: nat)" by simp
  show "2 dvd length [0, 1, 2, 3 :: nat]" by simp
  show "pk_view C r = pk_res C (pk_view C' r)" if "C \<subseteq> C'" for C C' r
    using that by (cases r) (auto simp add: pk_res_def kview_def fun_eq_iff)
  show "pk_tr C w g = pk_tr C w g'" if "\<And>j. j \<in> C \<Longrightarrow> g j = g' j" for C g g' w
    unfolding pk_tr_def using that by (rule trsh_local)
  show "lossless_spmf pk_mu" unfolding pk_mu_def pair_spmf_alt_def by (simp add: lossless_iid)
  show "{} \<subseteq> {..<4 :: nat}" "card ({} :: nat set) \<le> Suc 0" by simp_all
  show "map_spmf (\<lambda>z. (fst z, pk_view C (snd z), if True then Some (g.chand (fst z) (snd z)) else None)) (pair_spmf (return_spmf ()) pk_mu)
     = map_spmf (\<lambda>w. (g.cipub (snd w), pk_view C (fst w), if True then Some (g.cshand C (fst w) (snd w)) else None))
         (pair_spmf pk_mu (pair_spmf (iid 2 pk_rel.key_and_shares) (return_spmf ())))"
    if C: "{} \<subseteq> C" "C \<subseteq> {..<4}" "card C \<le> Suc 0" for C
  proof -
    let ?U = "spmf_of_set (UNIV :: tv set)"
    note bc = bind_spmf_cong[OF refl]
    define js where "js = padl 4 (Suc 0) C"
    have dn: "Suc 0 < 4" by simp
    note e = padl[OF C(2) C(3) dn, folded js_def]
    obtain j0 where j0: "js = [j0]" using e(3) by (cases js) auto
    have j04: "j0 < 4" using e(2) j0 by simp
    have Cj: "C \<subseteq> {j0}" using e(4) j0 by simp
    have gp: "distinct (gf_points 4)" "0 \<notin> set (gf_points 4)" "length (gf_points 4) = 4"
      by (rule gf_points, simp)+
    have g5: "distinct (gf_points 5)" "0 \<notin> set (gf_points 5)" "length (gf_points 5) = 5"
      by (rule gf_points, simp)+
    have ev: "evpts (map ((!) pk_pts) js)"
      unfolding js_def pk_pts_def by (rule padl_points[OF gp C(2) C(3) dn])
    have pt5: "pk_pts ! j0 = gf_points 5 ! j0" using j04 by (simp add: pk_pts_def gf_points_def)
    have dist: "distinct ([0, pk_b1] @ [pk_pts ! j0])"
    proof -
      have a: "gf_points 5 ! j0 \<in> set (gf_points 5)" "gf_points 5 ! 4 \<in> set (gf_points 5)"
        using j04 by (simp_all add: g5(3))
      have b: "gf_points 5 ! j0 \<noteq> gf_points 5 ! 4" using g5(1) j04 by (simp add: nth_eq_iff_index_eq g5(3))
      show ?thesis using a b g5(2) by (auto simp add: pk_b1_def pt5)
    qed

    define T :: "tv \<times> tv list \<Rightarrow> tk" where "T = (\<lambda>q. (kview pk_pts C q, fst q, map (ksh pk_pts q) [0..<4]))"
    define T' :: "(tv \<times> tv list) \<times> (tv \<times> tv list) \<Rightarrow> tk" where "T' = (\<lambda>qq. (kview pk_pts C (fst qq), fst (snd qq),
        map (\<lambda>k. trsh pk_pts js C (ksh pk_pts (fst qq)) (ksh pk_pts (snd qq)) k (ksh pk_pts (snd qq) k)) [0..<4]))"
    define KA :: "tv \<times> tv list \<Rightarrow> gf3329 \<times> tv \<times> tv list" where "KA = (\<lambda>q. (fst q () + 1, fst q, map (ksh pk_pts q) [0..<4]))"
    define W :: "tv \<Rightarrow> tk \<Rightarrow> tk \<Rightarrow> pko" where "W = (\<lambda>a t0 t1. ((), ((\<lambda>j. if j \<in> C then Some a else None), fst t0, fst t1),
        Some ([fst (snd t0) () + 1, fst (snd t1) () + 1],
              [(fst (snd t0) () + 1, fst (snd t0), snd (snd t0)), (fst (snd t1) () + 1, fst (snd t1), snd (snd t1))])))"
    define Z where "Z a s0' q0' s0 e0 s1' q1' s1 e1
        = return_spmf (W a (T' ((s0', [q0']), (s0, [e0]))) (T' ((s1', [q1']), (s1, [e1]))))"
      for a s0' q0' s0 e0 s1' q1' s1 e1 :: tv

    text \<open>The slot values of P and the share of the one party of the padded set are independent
      and uniform.\<close>
    have pk0: "map_spmf (\<lambda>cs. (map (pev cs) [0, pk_b1], map (pev cs) [pk_pts ! j0]))
          (iid (length [0, pk_b1] + length [pk_pts ! j0]) ?U)
        = pair_spmf (iid (length [0 :: gf3329, pk_b1]) ?U) (iid (length [pk_pts ! j0]) ?U)"
      by (rule packed_slots_shares_uniform[OF dist])
    have P: "?U \<bind> (\<lambda>c0. ?U \<bind> (\<lambda>c1. ?U \<bind> (\<lambda>c2.
               F (pev [c0, c1, c2] 0) (pev [c0, c1, c2] pk_b1) (pev [c0, c1, c2] (pk_pts ! j0)))))
           = ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>a. F s0 s1 a)))" for F :: "tv \<Rightarrow> tv \<Rightarrow> tv \<Rightarrow> pko spmf"
      using arg_cong[where f="\<lambda>m :: (tv list \<times> tv list) spmf. m \<bind> (\<lambda>t. F (fst t ! 0) (fst t ! 1) (snd t ! 0))", OF pk0]
      by (simp add: bind_map_spmf o_def pair_spmf_alt_def bind_spmf_assoc)

    text \<open>A stored sharing of a uniform secret, for a fixed set.\<close>
    have K0: "map_spmf T (pair_spmf ?U (iid (Suc 0) ?U))
        = map_spmf T' (pair_spmf (pair_spmf ?U (iid (Suc 0) ?U)) (pair_spmf ?U (iid (Suc 0) ?U)))"
      unfolding T_def T'_def using kept_sharing_static[OF ev e(1) e(4), where 'w=unit and n=4] by (simp add: e(3))
    have Kb: "?U \<bind> (\<lambda>s. ?U \<bind> (\<lambda>c. k (T (s, [c]))))
        = ?U \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>c'. ?U \<bind> (\<lambda>s. ?U \<bind> (\<lambda>c. k (T' ((s', [c']), (s, [c])))))))" for k :: "tk \<Rightarrow> pko spmf"
      using arg_cong[where f="\<lambda>m :: tk spmf. m \<bind> k", OF K0]
      by (simp add: bind_map_spmf o_def pair_spmf_alt_def bind_spmf_assoc)

    text \<open>The two sides at a point.\<close>
    have u2: "[0..<2] = [0, Suc 0]" by (simp add: numeral_2_eq_2)
    have v0: "(\<lambda>j. if j \<in> C then Some (pev cs (pk_pts ! j)) else None) = (\<lambda>j. if j \<in> C then Some (pev cs (pk_pts ! j0)) else None)"
      for cs :: "tv list"
      using Cj by (auto simp add: fun_eq_iff)
    have trl: "map (\<lambda>j. trsh pk_pts js C w (\<lambda>i. map g [0..<4] ! i) j (map g [0..<4] ! j)) [0..<4]
        = map (\<lambda>j. trsh pk_pts js C w g j (g j)) [0..<4]" for w g :: "nat \<Rightarrow> tv"
    proof -
      have t: "trsh pk_pts js C w (\<lambda>i. map g [0..<4] ! i) = trsh pk_pts js C w g"
        by (rule trsh_local) (use C(2) in auto)
      show ?thesis unfolding t by (rule map_cong[OF refl]) simp
    qed
    define LP :: "pkr \<Rightarrow> pko" where "LP r = ((), pk_view C r, Some (g.chand () r))" for r
    define RP :: "pkr \<Rightarrow> (gf3329 \<times> tv \<times> tv list) list \<times> unit \<Rightarrow> pko"
      where "RP r w = (g.cipub w, pk_view C r, Some (g.cshand C r w))" for r w
    have L0: "map_spmf (\<lambda>z. (fst z, pk_view C (snd z), if True then Some (g.chand (fst z) (snd z)) else None)) (pair_spmf (return_spmf ()) pk_mu)
        = map_spmf LP pk_mu"
      by (simp add: LP_def pair_spmf_alt_def map_spmf_conv_bind_spmf)
    have R0: "map_spmf (\<lambda>w. (g.cipub (snd w), pk_view C (fst w), if True then Some (g.cshand C (fst w) (snd w)) else None))
          (pair_spmf pk_mu (pair_spmf (iid 2 pk_rel.key_and_shares) (return_spmf ())))
        = map_spmf (\<lambda>w. RP (fst w) (snd w)) (pair_spmf pk_mu (pair_spmf (iid 2 pk_rel.key_and_shares) (return_spmf ())))"
      by (simp add: RP_def)
    have lhs_pt: "LP (cs, qc0, qc1) = W (pev cs (pk_pts ! j0)) (T (pev cs 0, qc0)) (T (pev cs pk_b1, qc1))" for cs qc0 qc1
      by (simp add: LP_def W_def T_def g.chand_def pk_opn_def pk_kp_def pk_ssh_def u2 v0)
    have rhs_pt: "RP (cs, qc0, qc1) ([KA q0, KA q1], ())
        = W (pev cs (pk_pts ! j0)) (T' ((pev cs 0, qc0), q0)) (T' ((pev cs pk_b1, qc1), q1))" for cs qc0 qc1 q0 q1
      by (simp add: RP_def W_def T'_def KA_def g.cipub_def g.cshand_def pk_sopn_def pk_tr_def js_def[symmetric] pk_ssh_def u2 v0 trl)
    have mp: "map f (gf_points 4) = map (\<lambda>k. f (pk_pts ! k)) [0..<4]" for f :: "gf3329 \<Rightarrow> tv"
      by (rule nth_equalityI) (simp_all add: pk_pts_def gp(3))
    have kasb: "pk_rel.key_and_shares = ?U \<bind> (\<lambda>s. ?U \<bind> (\<lambda>c. return_spmf (KA (s, [c]))))"
      unfolding pk_rel.key_and_shares_def
      by (simp add: pk_keygen_def shamir_share_def KA_def split_def bind_map_spmf o_def
          map_spmf_conv_bind_spmf bind_spmf_assoc mp ksh_def[abs_def])

    text \<open>The real side.\<close>
    define FL :: "tv \<Rightarrow> tv \<Rightarrow> tv \<Rightarrow> pko spmf"
      where "FL s0 s1 a = ?U \<bind> (\<lambda>q0. ?U \<bind> (\<lambda>q1. return_spmf (W a (T (s0, [q0])) (T (s1, [q1])))))" for s0 s1 a
    define FR :: "tv \<Rightarrow> tv \<Rightarrow> tv \<Rightarrow> pko spmf"
      where "FR s0' s1' a = ?U \<bind> (\<lambda>q0'. ?U \<bind> (\<lambda>q1'. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>e0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>e1.
            Z a s0' q0' s0 e0 s1' q1' s1 e1))))))" for s0' s1' a
    define KL :: "tv \<Rightarrow> tk \<Rightarrow> pko spmf"
      where "KL a t0 = ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>q1. return_spmf (W a t0 (T (s1, [q1])))))" for a t0
    define KR :: "tv \<Rightarrow> tk \<Rightarrow> tk \<Rightarrow> pko spmf"
      where "KR a t0 t1 = return_spmf (W a t0 t1)" for a t0 t1
    have PL: "?U \<bind> (\<lambda>c0. ?U \<bind> (\<lambda>c1. ?U \<bind> (\<lambda>c2.
               FL (pev [c0, c1, c2] 0) (pev [c0, c1, c2] pk_b1) (pev [c0, c1, c2] (pk_pts ! j0)))))
           = ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>a. FL s0 s1 a)))"
      using arg_cong[where f="\<lambda>m :: (tv list \<times> tv list) spmf. m \<bind> (\<lambda>t. FL (fst t ! 0) (fst t ! 1) (snd t ! 0))", OF pk0]
      by (simp add: bind_map_spmf o_def pair_spmf_alt_def bind_spmf_assoc)
    have PR: "?U \<bind> (\<lambda>c0. ?U \<bind> (\<lambda>c1. ?U \<bind> (\<lambda>c2.
               FR (pev [c0, c1, c2] 0) (pev [c0, c1, c2] pk_b1) (pev [c0, c1, c2] (pk_pts ! j0)))))
           = ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>a. FR s0 s1 a)))"
      using arg_cong[where f="\<lambda>m :: (tv list \<times> tv list) spmf. m \<bind> (\<lambda>t. FR (fst t ! 0) (fst t ! 1) (snd t ! 0))", OF pk0]
      by (simp add: bind_map_spmf o_def pair_spmf_alt_def bind_spmf_assoc)
    have "map_spmf (\<lambda>z. (fst z, pk_view C (snd z), if True then Some (g.chand (fst z) (snd z)) else None)) (pair_spmf (return_spmf ()) pk_mu)
        = ?U \<bind> (\<lambda>c0. ?U \<bind> (\<lambda>c1. ?U \<bind> (\<lambda>c2. ?U \<bind> (\<lambda>q0. ?U \<bind> (\<lambda>q1.
            return_spmf (W (pev [c0, c1, c2] (pk_pts ! j0)) (T (pev [c0, c1, c2] 0, [q0])) (T (pev [c0, c1, c2] pk_b1, [q1])))))))) "
      unfolding L0
      by (simp add: pk_mu_def numeral_3_eq_3 pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc lhs_pt)
    also have "\<dots> = ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>q0. ?U \<bind> (\<lambda>q1.
            return_spmf (W a (T (s0, [q0])) (T (s1, [q1]))))))))"
      using PL unfolding FL_def .
    also have "\<dots> = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>q0. ?U \<bind> (\<lambda>q1.
            return_spmf (W a (T (s0, [q0])) (T (s1, [q1]))))))))"
      by (rule bind3_rot)
    also have "\<dots> = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>q0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>q1.
            return_spmf (W a (T (s0, [q0])) (T (s1, [q1]))))))))"
      by (rule bc, rule bc, rule bind_commute_spmf)
    also have "\<dots> = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s0'. ?U \<bind> (\<lambda>q0'. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>e0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>q1.
            return_spmf (W a (T' ((s0', [q0']), (s0, [e0]))) (T (s1, [q1]))))))))))"
    proof (rule bc)
      fix a
      have KbL: "?U \<bind> (\<lambda>s. ?U \<bind> (\<lambda>c. KL a (T (s, [c]))))
          = ?U \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>c'. ?U \<bind> (\<lambda>s. ?U \<bind> (\<lambda>c. KL a (T' ((s', [c']), (s, [c])))))))"
        using arg_cong[where f="\<lambda>m :: tk spmf. m \<bind> KL a", OF K0]
        by (simp add: bind_map_spmf o_def pair_spmf_alt_def bind_spmf_assoc)
      show "?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>q0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>q1. return_spmf (W a (T (s0, [q0])) (T (s1, [q1])))))))
          = ?U \<bind> (\<lambda>s0'. ?U \<bind> (\<lambda>q0'. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>e0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>q1.
            return_spmf (W a (T' ((s0', [q0']), (s0, [e0]))) (T (s1, [q1])))))))))"
        using KbL unfolding KL_def .
    qed
    also have "\<dots> = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s0'. ?U \<bind> (\<lambda>q0'. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>e0. ?U \<bind> (\<lambda>s1'. ?U \<bind> (\<lambda>q1'.
            ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>e1. Z a s0' q0' s0 e0 s1' q1' s1 e1)))))))))"
    proof (rule bc, rule bc, rule bc, rule bc, rule bc)
      fix a s0' q0' s0 e0 :: tv
      have KbR: "?U \<bind> (\<lambda>s. ?U \<bind> (\<lambda>c. KR a (T' ((s0', [q0']), (s0, [e0]))) (T (s, [c]))))
          = ?U \<bind> (\<lambda>s'. ?U \<bind> (\<lambda>c'. ?U \<bind> (\<lambda>s. ?U \<bind> (\<lambda>c.
              KR a (T' ((s0', [q0']), (s0, [e0]))) (T' ((s', [c']), (s, [c])))))))"
        using arg_cong[where f="\<lambda>m :: tk spmf. m \<bind> KR a (T' ((s0', [q0']), (s0, [e0])))", OF K0]
        by (simp add: bind_map_spmf o_def pair_spmf_alt_def bind_spmf_assoc)
      show "?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>q1. return_spmf (W a (T' ((s0', [q0']), (s0, [e0]))) (T (s1, [q1])))))
          = ?U \<bind> (\<lambda>s1'. ?U \<bind> (\<lambda>q1'. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>e1. Z a s0' q0' s0 e0 s1' q1' s1 e1))))"
        unfolding Z_def using KbR unfolding KR_def .
    qed
    finally have Lc: "map_spmf (\<lambda>z. (fst z, pk_view C (snd z), if True then Some (g.chand (fst z) (snd z)) else None))
          (pair_spmf (return_spmf ()) pk_mu)
        = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s0'. ?U \<bind> (\<lambda>q0'. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>e0. ?U \<bind> (\<lambda>s1'. ?U \<bind> (\<lambda>q1'.
            ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>e1. Z a s0' q0' s0 e0 s1' q1' s1 e1)))))))))" .

    text \<open>The simulated side.\<close>
    have "map_spmf (\<lambda>w. (g.cipub (snd w), pk_view C (fst w), if True then Some (g.cshand C (fst w) (snd w)) else None))
          (pair_spmf pk_mu (pair_spmf (iid 2 pk_rel.key_and_shares) (return_spmf ())))
        = ?U \<bind> (\<lambda>c0. ?U \<bind> (\<lambda>c1. ?U \<bind> (\<lambda>c2. ?U \<bind> (\<lambda>q0'. ?U \<bind> (\<lambda>q1'. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>e0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>e1.
            Z (pev [c0, c1, c2] (pk_pts ! j0)) (pev [c0, c1, c2] 0) q0' s0 e0 (pev [c0, c1, c2] pk_b1) q1' s1 e1)))))))))"
      unfolding R0 unfolding Z_def kasb
      by (simp add: pk_mu_def numeral_3_eq_3 numeral_2_eq_2 pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc rhs_pt)
    also have "\<dots> = ?U \<bind> (\<lambda>s0'. ?U \<bind> (\<lambda>s1'. ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>q0'. ?U \<bind> (\<lambda>q1'. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>e0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>e1.
            Z a s0' q0' s0 e0 s1' q1' s1 e1)))))))))"
      using PR unfolding FR_def .
    also have "\<dots> = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s0'. ?U \<bind> (\<lambda>s1'. ?U \<bind> (\<lambda>q0'. ?U \<bind> (\<lambda>q1'. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>e0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>e1.
            Z a s0' q0' s0 e0 s1' q1' s1 e1)))))))))"
      by (rule bind3_rot)
    also have "\<dots> = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s0'. ?U \<bind> (\<lambda>q0'. ?U \<bind> (\<lambda>s1'. ?U \<bind> (\<lambda>q1'. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>e0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>e1.
            Z a s0' q0' s0 e0 s1' q1' s1 e1)))))))))"
      by (rule bc, rule bc, rule bind_commute_spmf)
    also have "\<dots> = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s0'. ?U \<bind> (\<lambda>q0'. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>s1'. ?U \<bind> (\<lambda>q1'. ?U \<bind> (\<lambda>e0. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>e1.
            Z a s0' q0' s0 e0 s1' q1' s1 e1)))))))))"
      by (rule bc, rule bc, rule bc, rule bind3_rot)
    also have "\<dots> = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s0'. ?U \<bind> (\<lambda>q0'. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>e0. ?U \<bind> (\<lambda>s1'. ?U \<bind> (\<lambda>q1'. ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>e1.
            Z a s0' q0' s0 e0 s1' q1' s1 e1)))))))))"
      by (rule bc, rule bc, rule bc, rule bc, rule bind3_rot)
    finally have Rc: "map_spmf (\<lambda>w. (g.cipub (snd w), pk_view C (fst w), if True then Some (g.cshand C (fst w) (snd w)) else None))
          (pair_spmf pk_mu (pair_spmf (iid 2 pk_rel.key_and_shares) (return_spmf ())))
        = ?U \<bind> (\<lambda>a. ?U \<bind> (\<lambda>s0'. ?U \<bind> (\<lambda>q0'. ?U \<bind> (\<lambda>s0. ?U \<bind> (\<lambda>e0. ?U \<bind> (\<lambda>s1'. ?U \<bind> (\<lambda>q1'.
            ?U \<bind> (\<lambda>s1. ?U \<bind> (\<lambda>e1. Z a s0' q0' s0 e0 s1' q1' s1 e1)))))))))" .
    show ?thesis by (simp only: Lc Rc)
  qed
qed

text \<open>The theorem for this instance: two sessions of two keys, one attempt may be aborted in
  each, at most one party corrupted at any time; the protocol game is the release game on the
  four keys run by the simulator.\<close>

theorem toy_chunk_real_is_ideal:
  "toy_chunk.real_game b \<sigma> \<A> = pk_rel.release_game b (toy_chunk.sim \<sigma> \<A>)"
  by (rule toy_chunk.chunk_real_is_ideal)

theorem toy_chunk_secure:
  "toy_chunk.real_adv \<sigma> \<A> \<le> 4 * pk_rel.cca_adv (pk_rel.release_reduction (toy_chunk.sim \<sigma> \<A>))"
  using toy_chunk.chunk_secure[of \<sigma> \<A>] by simp

text \<open>The two keys of a session are not independent given a corrupted party's state as the
  view shows it: the first component of the view is one value of the polynomial whose other
  two values are the two secret keys, and those three values fix it.\<close>

lemma toy_chunk_keys_linked:
  assumes "length cs = 3" "length cs' = 3"
    and "fst (pk_view {0} (cs, qc0, qc1)) = fst (pk_view {0} (cs', qc0', qc1'))"
    and "fst (pk_kp () (cs, qc0, qc1) 0) = fst (pk_kp () (cs', qc0', qc1') 0)"
    and "fst (pk_kp () (cs, qc0, qc1) (Suc 0)) = fst (pk_kp () (cs', qc0', qc1') (Suc 0))"
  shows "cs = cs'"
proof -
  have g5: "distinct (gf_points 5)" "0 \<notin> set (gf_points 5)" "length (gf_points 5) = 5"
    by (rule gf_points, simp)+
  have pt: "pk_pts ! 0 = gf_points 5 ! 0" by (simp add: pk_pts_def gf_points_def)
  have dist: "distinct ([0, pk_b1] @ [pk_pts ! 0])"
  proof -
    have a: "gf_points 5 ! 0 \<in> set (gf_points 5)" "gf_points 5 ! 4 \<in> set (gf_points 5)"
      by (simp_all add: g5(3))
    have b: "gf_points 5 ! 0 \<noteq> gf_points 5 ! 4" using g5(1) by (simp add: nth_eq_iff_index_eq g5(3))
    show ?thesis using a b g5(2) by (auto simp add: pk_b1_def pt)
  qed
  have v: "pev cs (pk_pts ! 0) = pev cs' (pk_pts ! 0)"
    using fun_cong[OF assms(3), of 0] by simp
  have k0: "pev cs 0 = pev cs' 0" using assms(4) by (auto simp add: pk_kp_def fun_eq_iff)
  have k1: "pev cs pk_b1 = pev cs' pk_b1" using assms(5) by (auto simp add: pk_kp_def fun_eq_iff)
  show ?thesis
    by (rule packed_fixed[OF dist]) (use assms(1,2) v k0 k1 in \<open>simp_all add: numeral_3_eq_3\<close>)
qed

end
