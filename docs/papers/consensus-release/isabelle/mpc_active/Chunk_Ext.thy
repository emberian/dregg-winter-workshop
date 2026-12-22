theory Chunk_Ext
  imports Chunk_Instances
begin

text \<open>
  \<open>Leak_Ext\<close> and \<open>Active_Checks\<close> for sessions that yield several keys: the pool-level
  statements of \<open>Session_Pool\<close> carried to \<open>chunk_keygen\<close> and to the release game.
\<close>

section \<open>More state for a corrupted party\<close>

locale chunk_leak_ext = base: chunk_keygen keygen encaps decaps kem_key_gen n d share slot_list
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
  fixes \<mu>' :: "'r2 spmf"
    and view' :: "nat set \<Rightarrow> 'r2 \<Rightarrow> 'v2"
    and res' :: "nat set \<Rightarrow> 'v2 \<Rightarrow> 'v2"
    and proj :: "'r2 \<Rightarrow> 'r"
    and ok' :: "'r2 \<Rightarrow> bool"
    and lk :: "'e spmf"
    and G :: "nat set \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'v2"
    and oke :: "'e \<Rightarrow> bool"
  assumes cview'_res: "C \<subseteq> C' \<Longrightarrow> view' C r' = res' C (view' C' r')"
    and clossless_mu': "lossless_spmf \<mu>'"
    and cext: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d \<rbrakk> \<Longrightarrow>
       map_spmf (\<lambda>r'. (view' C r', if ok' r' then Some (proj r') else None)) \<mu>'
     = map_spmf (\<lambda>t. (G C (view C (fst t)) (snd t), if oke (snd t) \<and> ok (fst t) then Some (fst t) else None))
         (pair_spmf \<mu> lk)"

sublocale chunk_leak_ext \<subseteq> sx: session_leak_ext n d base.S \<kappa> C0 pgen \<mu> view res ok
    base.chand base.cideal base.cipub base.cshand \<mu>' view' res' proj ok' lk G oke
proof
  show "view' C r' = res' C (view' C' r')" if "C \<subseteq> C'" for C C' r' using that by (rule cview'_res)
  show "lossless_spmf \<mu>'" by (rule clossless_mu')
  show "map_spmf (\<lambda>r'. (view' C r', if ok' r' then Some (proj r') else None)) \<mu>'
     = map_spmf (\<lambda>t. (G C (view C (fst t)) (snd t), if oke (snd t) \<and> ok (fst t) then Some (fst t) else None))
         (pair_spmf \<mu> lk)"
    if "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C
    using that by (rule cext)
qed

sublocale chunk_leak_ext \<subseteq> cx: chunk_keygen keygen encaps decaps kem_key_gen n d share slot_list
    l pgen pub \<mu>' view' res' ok' "\<lambda>\<pi> r'. kp \<pi> (proj r')" "\<lambda>\<pi> r'. ssh \<pi> (proj r')" "\<lambda>\<pi> r'. opn \<pi> (proj r')" aux
    "\<lambda>C r'. sopn C (proj r')" tr C0 \<kappa>
proof
  interpret g2: chunk_game keygen encaps decaps kem_key_gen n d share slot_list
    l pgen pub \<mu>' view' res' ok' "\<lambda>\<pi> r'. kp \<pi> (proj r')" "\<lambda>\<pi> r'. ssh \<pi> (proj r')" "\<lambda>\<pi> r'. opn \<pi> (proj r')" aux
    "\<lambda>C r'. sopn C (proj r')" tr C0 \<kappa> ..
  show "0 < l" by (rule base.l_pos)
  show "l dvd length slot_list" by (rule base.l_dvd)
  show "view' C r = res' C (view' C' r)" if "C \<subseteq> C'" for C C' r using that by (rule cview'_res)
  show "tr C w g = tr C w g'" if "\<And>j. j \<in> C \<Longrightarrow> g j = g' j" for C g g' w using that by (rule base.tr_local)
  show "lossless_spmf \<mu>'" by (rule clossless_mu')
  show "C0 \<subseteq> {..<n}" "card C0 \<le> d" by (rule base.C0_ok)+
  show "map_spmf (\<lambda>z. (fst z, view' C (snd z), if ok' (snd z) then Some (g2.chand (fst z) (snd z)) else None)) (pair_spmf pgen \<mu>')
     = map_spmf (\<lambda>w. (g2.cipub (snd w), view' C (fst w), if ok' (fst w) then Some (g2.cshand C (fst w) (snd w)) else None))
         (pair_spmf \<mu>' (pair_spmf (iid l base.key_and_shares) aux))"
    if C: "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C
  proof -
    have h: "g2.chand \<pi> r' = base.chand \<pi> (proj r')" for \<pi> r'
      by (simp add: g2.chand_def base.chand_def)
    have h': "g2.cshand C r' w = base.cshand C (proj r') w" for r' w
      by (simp add: g2.cshand_def base.cshand_def)
    show ?thesis unfolding h h' using sx.ext.pre_open[OF C] unfolding base.cideal_def .
  qed
qed

context chunk_leak_ext
begin

text \<open>The extended session that yields l keys is the release game on the single keys, run by
  the simulator that runs the extended session honestly.\<close>

theorem chunk_ext_real_is_ideal: "cx.real_game b \<sigma> \<A> = base.release_game b (cx.sim \<sigma> \<A>)"
  by (rule cx.chunk_real_is_ideal)

theorem chunk_ext_secure:
  "cx.real_adv \<sigma> \<A> \<le> length slot_list * base.cca_adv (base.release_reduction (cx.sim \<sigma> \<A>))"
  by (rule cx.chunk_secure)

end

section \<open>Parties that send wrong messages before the opening\<close>

locale chunk_active = base: chunk_keygen keygen encaps decaps kem_key_gen n d share slot_list
    l pgen pub "pair_spmf \<mu>h coin" view res ok kp ssh opn aux sopn tr C0 \<kappa>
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
    and \<mu>h :: "'h spmf"
    and coin :: "'g spmf"
    and view :: "nat set \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'h \<times> 'g \<Rightarrow> bool"
    and kp :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> nat \<Rightarrow> 'ek \<times> 'dk"
    and ssh :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'sh"
    and opn :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'o"
    and aux :: "'x spmf"
    and sopn :: "nat set \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'ek list \<Rightarrow> 'x \<Rightarrow> 'o"
    and tr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'sh \<Rightarrow> 'sh"
    and C0 :: "nat set"
    and \<kappa> :: nat +
  fixes pre :: "'h \<Rightarrow> 'w"
    and prev :: "'v \<Rightarrow> 'w"
    and \<Delta> :: "'w \<Rightarrow> 'dv"
    and valid :: "'dv \<Rightarrow> bool"
    and sh :: "'dv \<Rightarrow> 'h \<Rightarrow> 'h"
    and act :: "'dv \<Rightarrow> 'w \<Rightarrow> 'w"
    and dview :: "'dv \<Rightarrow> nat set \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'u"
    and dres :: "nat set \<Rightarrow> 'u \<Rightarrow> 'u"
    and dkp :: "'dv \<Rightarrow> 'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> nat \<Rightarrow> 'ek \<times> 'dk"
    and dssh :: "'dv \<Rightarrow> 'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'sh"
    and dopn :: "'dv \<Rightarrow> 'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'o"
    and pass :: "'dv \<Rightarrow> 'h \<Rightarrow> 'g \<Rightarrow> bool"
    and \<epsilon> :: real
  assumes cfin_pre: "finite (range pre)"
    and cpre_view: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d \<rbrakk> \<Longrightarrow> prev (view C (h, \<gamma>)) = pre h"
    and csh_inv: "valid \<delta> \<Longrightarrow> map_spmf (sh \<delta>) \<mu>h = \<mu>h"
    and cpre_sh: "valid \<delta> \<Longrightarrow> h \<in> set_spmf \<mu>h \<Longrightarrow> pre (sh \<delta> h) = act \<delta> (pre h)"
    and cact_inj: "valid \<delta> \<Longrightarrow> inj (act \<delta>)"
    and cdview_res: "C \<subseteq> C' \<Longrightarrow> dview \<delta> C z = dres C (dview \<delta> C' z)"
    and csound: "\<not> valid \<delta> \<Longrightarrow> measure (measure_spmf coin) {\<gamma>. pass \<delta> h \<gamma>} \<le> \<epsilon>"
    and ceps_nonneg: "0 \<le> \<epsilon>"

sublocale chunk_active \<subseteq> sa: session_active n d base.S \<kappa> C0 pgen \<mu>h coin view res ok
    base.chand base.cideal base.cipub base.cshand pre prev \<Delta> valid sh act dview dres
    "\<lambda>\<delta> \<pi> z. (dopn \<delta> \<pi> z, map (\<lambda>u. (fst (dkp \<delta> \<pi> z u), snd (dkp \<delta> \<pi> z u), map (dssh \<delta> \<pi> z u) [0..<n])) [0..<l])" pass \<epsilon>
proof
  show "finite (range pre)" by (rule cfin_pre)
  show "prev (view C (h, \<gamma>)) = pre h" if "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C h \<gamma>
    using that by (rule cpre_view)
  show "map_spmf (sh \<delta>) \<mu>h = \<mu>h" if "valid \<delta>" for \<delta> using that by (rule csh_inv)
  show "pre (sh \<delta> h) = act \<delta> (pre h)" if "valid \<delta>" "h \<in> set_spmf \<mu>h" for \<delta> h using that by (rule cpre_sh)
  show "inj (act \<delta>)" if "valid \<delta>" for \<delta> using that by (rule cact_inj)
  show "dview \<delta> C z = dres C (dview \<delta> C' z)" if "C \<subseteq> C'" for C C' \<delta> z using that by (rule cdview_res)
  show "measure (measure_spmf coin) {\<gamma>. pass \<delta> h \<gamma>} \<le> \<epsilon>" if "\<not> valid \<delta>" for \<delta> h using that by (rule csound)
  show "0 \<le> \<epsilon>" by (rule ceps_nonneg)
qed

text \<open>The exact game is a chunk session.\<close>

sublocale chunk_active \<subseteq> ex: chunk_keygen keygen encaps decaps kem_key_gen n d share slot_list
    l pgen pub "pair_spmf \<mu>h coin" sa.aview sa.ares sa.okx "\<lambda>\<pi> z. kp \<pi> (sa.eff z)" "\<lambda>\<pi> z. ssh \<pi> (sa.eff z)"
    "\<lambda>\<pi> z. opn \<pi> (sa.eff z)" aux "\<lambda>C z. sopn C (sa.eff z)" tr C0 \<kappa>
proof
  interpret gx: chunk_game keygen encaps decaps kem_key_gen n d share slot_list
    l pgen pub "pair_spmf \<mu>h coin" sa.aview sa.ares sa.okx "\<lambda>\<pi> z. kp \<pi> (sa.eff z)" "\<lambda>\<pi> z. ssh \<pi> (sa.eff z)"
    "\<lambda>\<pi> z. opn \<pi> (sa.eff z)" aux "\<lambda>C z. sopn C (sa.eff z)" tr C0 \<kappa> ..
  show "0 < l" by (rule base.l_pos)
  show "l dvd length slot_list" by (rule base.l_dvd)
  show "sa.aview C z = sa.ares C (sa.aview C' z)" if "C \<subseteq> C'" for C C' z using that by (rule sa.ex.view_res)
  show "tr C w g = tr C w g'" if "\<And>j. j \<in> C \<Longrightarrow> g j = g' j" for C g g' w using that by (rule base.tr_local)
  show "lossless_spmf (pair_spmf \<mu>h coin)" by (rule base.lossless_mu)
  show "C0 \<subseteq> {..<n}" "card C0 \<le> d" by (rule base.C0_ok)+
  show "map_spmf (\<lambda>z. (fst z, sa.aview C (snd z), if sa.okx (snd z) then Some (gx.chand (fst z) (snd z)) else None))
           (pair_spmf pgen (pair_spmf \<mu>h coin))
     = map_spmf (\<lambda>w. (gx.cipub (snd w), sa.aview C (fst w), if sa.okx (fst w) then Some (gx.cshand C (fst w) (snd w)) else None))
         (pair_spmf (pair_spmf \<mu>h coin) (pair_spmf (iid l base.key_and_shares) aux))"
    if C: "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C
  proof -
    have h: "gx.chand \<pi> z = base.chand \<pi> (sa.eff z)" for \<pi> z
      by (simp add: gx.chand_def base.chand_def)
    have h': "gx.cshand C z w = base.cshand C (sa.eff z) w" for z w
      by (simp add: gx.cshand_def base.cshand_def)
    show ?thesis unfolding h h' using sa.ex.pre_open[OF C] unfolding base.cideal_def .
  qed
qed

context chunk_active
begin

text \<open>What an attempt hands on in the protocol game: the honest run on the transformed tapes
  after a valid deviation, and whatever \<open>dkp\<close>, \<open>dssh\<close>, \<open>dopn\<close> say after an invalid one.\<close>

definition kpr :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> nat \<Rightarrow> 'ek \<times> 'dk" where
  "kpr \<pi> z = (if valid (sa.dv z) then kp \<pi> (sa.eff z) else dkp (sa.dv z) \<pi> z)"

definition sshr :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'sh" where
  "sshr \<pi> z = (if valid (sa.dv z) then ssh \<pi> (sa.eff z) else dssh (sa.dv z) \<pi> z)"

definition opnr :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'o" where
  "opnr \<pi> z = (if valid (sa.dv z) then opn \<pi> (sa.eff z) else dopn (sa.dv z) \<pi> z)"

end

sublocale chunk_active \<subseteq> rl: chunk_game keygen encaps decaps kem_key_gen n d share slot_list
    l pgen pub "pair_spmf \<mu>h coin" sa.aview sa.ares sa.okr kpr sshr opnr aux "\<lambda>C z. sopn C (sa.eff z)" tr C0 \<kappa> ..

context chunk_active
begin

lemma rl_hand: "rl.chand = sa.handr"
  by (auto simp add: fun_eq_iff rl.chand_def sa.handr_def base.chand_def kpr_def sshr_def opnr_def)

lemma ex_hand: "ex.chand = (\<lambda>\<pi> z. base.chand \<pi> (sa.eff z))"
  by (simp add: fun_eq_iff ex.chand_def base.chand_def)

lemma rl_game: "rl.real_game b \<sigma> \<A> = sa.rl.pool_game (rl.body b \<A>) \<sigma>"
  unfolding rl.real_game_def by (simp only: rl_hand)

text \<open>The second stage \<open>body\<close> does not mention views, verdicts or what a session hands on:
  \<open>ex.body\<close> and \<open>rl.body\<close> are one term.\<close>

lemma ex_game: "ex.real_game b \<sigma> \<A> = sa.ex.pool_game (rl.body b \<A>) \<sigma>"
  unfolding ex.real_game_def by (simp only: ex_hand)

text \<open>The protocol game and the exact game differ only when an attempt with an invalid
  deviation passes: once per attempt of every session, whatever the number of keys.\<close>

theorem chunk_close:
  "\<bar>spmf (rl.real_game b \<sigma> \<A>) x - spmf (ex.real_game b \<sigma> \<A>) x\<bar> \<le> real base.S * (real (Suc \<kappa>) * \<epsilon>)"
  unfolding rl_game ex_game by (rule sa.pool_close)

theorem chunk_exact_is_ideal: "ex.real_game b \<sigma> \<A> = base.release_game b (ex.sim \<sigma> \<A>)"
  by (rule ex.chunk_real_is_ideal)

theorem chunk_active_secure:
  "rl.real_adv \<sigma> \<A> \<le> real (length slot_list) * base.cca_adv (base.release_reduction (ex.sim \<sigma> \<A>))
      + 2 * (real base.S * (real (Suc \<kappa>) * \<epsilon>))"
proof -
  have x: "\<bar>spmf (ex.real_game True \<sigma> \<A>) True - spmf (ex.real_game False \<sigma> \<A>) True\<bar>
      \<le> real (length slot_list) * base.cca_adv (base.release_reduction (ex.sim \<sigma> \<A>))"
    using ex.chunk_secure[of \<sigma> \<A>] by (simp add: ex.real_adv_def)
  show ?thesis unfolding rl.real_adv_def
    using chunk_close[of True \<sigma> \<A> True] chunk_close[of False \<sigma> \<A> True] x by linarith
qed

end

section \<open>Instances\<close>

text \<open>The toy session of two keys with a public coin added to every party's view.\<close>

global_interpretation toy_chunk_ext: chunk_leak_ext pk_keygen toy_encaps toy_decaps "spmf_of_set UNIV" 4 "Suc 0"
    "shamir_share (gf_points 4) (Suc 0)" "[0, 1, 2, 3 :: nat]"
    2 "return_spmf ()" "\<lambda>_. ()" pk_mu pk_view pk_res "\<lambda>_. True" pk_kp pk_ssh pk_opn "return_spmf ()" pk_sopn pk_tr "{}" "Suc 0"
    "pair_spmf pk_mu coin_spmf" "\<lambda>C r'. (pk_view C (fst r'), snd r')" "\<lambda>C v. (pk_res C (fst v), snd v)" fst "\<lambda>_. True"
    coin_spmf "\<lambda>C v e. (v, e)" "\<lambda>_. True"
proof
  show "(pk_view C (fst r'), snd r') = (pk_res C (fst (pk_view C' (fst r'), snd r')), snd (pk_view C' (fst r'), snd r'))"
    if "C \<subseteq> C'" for C C' and r' :: "pkr \<times> bool"
    using toy_chunk.view_res[OF that, of "fst r'"] by simp
  show "lossless_spmf (pair_spmf pk_mu coin_spmf)"
    using toy_chunk.lossless_mu by (simp add: pair_spmf_alt_def)
  show "map_spmf (\<lambda>r'. ((pk_view C (fst r'), snd r'), if True then Some (fst r') else None)) (pair_spmf pk_mu coin_spmf)
     = map_spmf (\<lambda>t. ((pk_view C (fst t), snd t), if True \<and> True then Some (fst t) else None)) (pair_spmf pk_mu coin_spmf)"
    for C by simp
qed

text \<open>On that session: a deviating set whose deviation is always invalid, with a check that
  passes exactly when the public coin is True.\<close>

lemma coin_true_half: "measure (measure_spmf coin_spmf) {\<gamma>. \<gamma>} \<le> 1 / 2"
proof -
  have e: "{\<gamma>. \<gamma>} = {True}" by auto
  show ?thesis by (simp add: e spmf_conv_measure_spmf[symmetric] spmf_of_set)
qed

global_interpretation toy_chunk_active: chunk_active pk_keygen toy_encaps toy_decaps "spmf_of_set UNIV" 4 "Suc 0"
    "shamir_share (gf_points 4) (Suc 0)" "[0, 1, 2, 3 :: nat]"
    2 "return_spmf ()" "\<lambda>_. ()" pk_mu coin_spmf "\<lambda>C r'. (pk_view C (fst r'), snd r')" "\<lambda>C v. (pk_res C (fst v), snd v)" "\<lambda>_. True"
    "\<lambda>\<pi> r'. pk_kp \<pi> (fst r')" "\<lambda>\<pi> r'. pk_ssh \<pi> (fst r')" "\<lambda>\<pi> r'. pk_opn \<pi> (fst r')" "return_spmf ()"
    "\<lambda>C r'. pk_sopn C (fst r')" pk_tr "{}" "Suc 0"
    "\<lambda>_. ()" "\<lambda>_. ()" "\<lambda>_. False" "\<lambda>\<delta>. \<delta>" "\<lambda>\<delta> h. h" "\<lambda>\<delta> w. w" "\<lambda>\<delta> C z. ()" "\<lambda>C u. u"
    "\<lambda>\<delta> \<pi> r'. pk_kp \<pi> (fst r')" "\<lambda>\<delta> \<pi> r'. pk_ssh \<pi> (fst r')" "\<lambda>\<delta> \<pi> r'. pk_opn \<pi> (fst r')" "\<lambda>\<delta> h \<gamma>. \<gamma>" "1 / 2"
proof
  show "measure (measure_spmf coin_spmf) {\<gamma>. \<gamma>} \<le> 1 / 2" if "\<not> \<delta>" for \<delta> :: bool
    by (rule coin_true_half)
  show "inj (\<lambda>w :: unit. w)" if "\<delta>" for \<delta> :: bool
    by (rule injI) simp
qed simp_all

theorem toy_chunk_active_secure:
  "toy_chunk_active.rl.real_adv \<sigma> \<A>
   \<le> 4 * pk_rel.cca_adv (pk_rel.release_reduction (toy_chunk_active.ex.sim \<sigma> \<A>)) + 2 * (2 * (2 * (1 / 2)))"
proof -
  have S2: "chunk_game.S [0, Suc 0, 2, 3 :: nat] 2 = 2"
    using toy_chunk.S_def by simp
  show ?thesis using toy_chunk_active.chunk_active_secure[of \<sigma> \<A>] by (simp add: S2)
qed

end
