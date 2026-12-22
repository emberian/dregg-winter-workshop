theory Active_Checks
  imports Leak_Ext Check_Sound
begin

text \<open>
  Parties that send wrong messages before the opening.

  A set \<open>C0\<close> of parties is corrupted from the start and deviates in every attempt of every
  slot. Parties corrupted later give up their state and can cause aborts, as in \<open>Attempts\<close>.
  The randomness of an attempt is a pair: the honest parties' tapes h and the public challenge
  \<gamma> of the checks, drawn after everything it tests is fixed.

  What the deviating parties do in an attempt is a value \<open>\<delta> = \<Delta> (pre h)\<close>, chosen by an arbitrary
  rule \<open>\<Delta>\<close> from what they have received when they must commit (\<open>pre h\<close>, so the rule may depend
  on the honest parties' messages to them: the adversary is rushing). It does not depend on \<gamma>.
  A deviation is of one of two kinds.
  \<^item> \<open>valid \<delta>\<close>: the deviation is a choice of the corrupted parties' own inputs. The honest
    parties end in the state of an honest run on the tapes \<open>sh \<delta> h\<close>. The assumptions say
    that \<open>sh \<delta>\<close> preserves the distribution of the tapes and moves what the corrupted
    parties received by an injective map: the choice is invisible in the honest state.
  \<^item> otherwise the honest parties' checked values carry an error. The check passes with
    probability at most \<open>\<epsilon>\<close> over \<gamma>, for every h (\<open>sound\<close>). What such an attempt hands
    on if it passes (key, kept shares, opening) is given by three functions \<open>dkp\<close>, \<open>dssh\<close>,
    \<open>dopn\<close> of the deviation, on which nothing is assumed: the bound holds whatever the
    honest parties end up holding after an undetected error.

  A failed verdict does not by itself start the next attempt. The strategy \<open>\<sigma>\<close> sees the
  verdict (it is a function of its view in every instance here) and aborts the attempt, which
  publishes it and starts the next one, as the code does after a failed check; a strategy that
  does not abort a failed attempt gets no output from the game. The budget \<open>\<kappa>\<close> counts both
  kinds of abort. The rule \<open>\<Delta>\<close> is one function for every attempt of every slot: it sees what
  the deviating parties received in that attempt and nothing of earlier attempts.

  Two games are compared. In the protocol game the verdict of an attempt with an invalid
  deviation is the real check \<open>pass\<close>. In the exact game such an attempt always fails. The exact
  game is an instance of \<open>attempt_keygen\<close>, so it equals the release game run by a simulator;
  the two games differ only when some attempt with an invalid deviation passes, which has
  probability at most \<open>\<epsilon>\<close> per attempt.
\<close>

locale active_checks = base: attempt_keygen keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub "pair_spmf \<mu>h coin" view res ok kp ssh opn aux sopn tr C0 \<kappa>
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and share :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list"
    and pgen :: "'pub spmf"
    and pub :: "'ek \<Rightarrow> 'pub"
    and \<mu>h :: "'h spmf"
    and coin :: "'g spmf"
    and view :: "nat set \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'h \<times> 'g \<Rightarrow> bool"
    and kp :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'ek \<times> 'dk"
    and ssh :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> nat \<Rightarrow> 'sh"
    and opn :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'o"
    and aux :: "'x spmf"
    and sopn :: "nat set \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'ek \<Rightarrow> 'x \<Rightarrow> 'o"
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
    and dkp :: "'dv \<Rightarrow> 'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'ek \<times> 'dk"
    and dssh :: "'dv \<Rightarrow> 'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> nat \<Rightarrow> 'sh"
    and dopn :: "'dv \<Rightarrow> 'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'o"
    and pass :: "'dv \<Rightarrow> 'h \<Rightarrow> 'g \<Rightarrow> bool"
    and \<epsilon> :: real
  assumes fin_pre: "finite (range pre)"
    and pre_view: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d \<rbrakk> \<Longrightarrow> prev (view C (h, \<gamma>)) = pre h"
    and sh_inv: "valid \<delta> \<Longrightarrow> map_spmf (sh \<delta>) \<mu>h = \<mu>h"
    and pre_sh: "valid \<delta> \<Longrightarrow> h \<in> set_spmf \<mu>h \<Longrightarrow> pre (sh \<delta> h) = act \<delta> (pre h)"
    and act_inj: "valid \<delta> \<Longrightarrow> inj (act \<delta>)"
    and dview_res: "C \<subseteq> C' \<Longrightarrow> dview \<delta> C z = dres C (dview \<delta> C' z)"
    and sound: "\<not> valid \<delta> \<Longrightarrow> measure (measure_spmf coin) {\<gamma>. pass \<delta> h \<gamma>} \<le> \<epsilon>"
    and eps_nonneg: "0 \<le> \<epsilon>"
begin

definition Zc :: "('h \<times> 'g) spmf" where "Zc = pair_spmf \<mu>h coin"
definition KAc :: "(('ek \<times> 'dk \<times> 'sh list) \<times> 'x) spmf" where "KAc = pair_spmf base.key_and_shares aux"

definition dv :: "'h \<times> 'g \<Rightarrow> 'dv" where "dv z = \<Delta> (pre (fst z))"

definition eff :: "'h \<times> 'g \<Rightarrow> 'h \<times> 'g" where "eff z = (sh (dv z) (fst z), snd z)"

text \<open>What a corrupted set sees: what the deviating parties had received, and then either the
  honest view of the run they turned the attempt into, or the view of a run with an error.\<close>

definition aview :: "nat set \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'w \<times> ('v + 'u)" where
  "aview C z = (pre (fst z), if valid (dv z) then Inl (view C (eff z)) else Inr (dview (dv z) C z))"

definition ares :: "nat set \<Rightarrow> 'w \<times> ('v + 'u) \<Rightarrow> 'w \<times> ('v + 'u)" where
  "ares C t = (fst t, case snd t of Inl v \<Rightarrow> Inl (res C v) | Inr u \<Rightarrow> Inr (dres C u))"

definition okx :: "'h \<times> 'g \<Rightarrow> bool" where
  "okx z \<longleftrightarrow> valid (dv z) \<and> ok (eff z)"

definition okr :: "'h \<times> 'g \<Rightarrow> bool" where
  "okr z \<longleftrightarrow> (if valid (dv z) then ok (eff z) else pass (dv z) (fst z) (snd z))"

definition badz :: "'h \<times> 'g \<Rightarrow> bool" where
  "badz z \<longleftrightarrow> \<not> valid (dv z) \<and> pass (dv z) (fst z) (snd z)"

text \<open>What an attempt hands on in the protocol game: the honest run on the transformed tapes
  after a valid deviation, and whatever \<open>dkp\<close>, \<open>dssh\<close>, \<open>dopn\<close> say after an invalid one.\<close>

definition kpr :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'ek \<times> 'dk" where
  "kpr \<pi> z = (if valid (dv z) then kp \<pi> (eff z) else dkp (dv z) \<pi> z)"

definition sshr :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> nat \<Rightarrow> 'sh" where
  "sshr \<pi> z = (if valid (dv z) then ssh \<pi> (eff z) else dssh (dv z) \<pi> z)"

definition opnr :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'o" where
  "opnr \<pi> z = (if valid (dv z) then opn \<pi> (eff z) else dopn (dv z) \<pi> z)"

lemma lossless_Zc: "lossless_spmf Zc"
  unfolding Zc_def by (rule base.lossless_mu)

text \<open>The public seed of the ideal key has the distribution of the protocol's seed.\<close>

lemma pub_marginal:
  "map_spmf (\<lambda>s. (pub (fst (fst (snd s))), fst s)) (pair_spmf Zc KAc) = pair_spmf pgen Zc"
proof -
  note e = base.pre_open_ok[OF subset_refl base.C0_ok, folded Zc_def KAc_def]
  have l: "map_spmf fst (map_spmf (\<lambda>z. (fst z, view C0 (snd z), base.spost (fst z) (snd z))) (pair_spmf pgen Zc)) = pgen"
    by (simp add: spmf.map_comp o_def lossless_Zc lossless_weight_spmfD)
  have r: "map_spmf fst (map_spmf (\<lambda>w. (pub (fst (fst (snd w))), view C0 (fst w), base.spost' C0 (fst w) (fst (snd w)) (snd (snd w))))
          (pair_spmf Zc KAc))
      = map_spmf (\<lambda>ka. pub (fst (fst ka))) KAc"
  proof -
    have "map_spmf (\<lambda>w. pub (fst (fst (snd w)))) (pair_spmf Zc KAc) = bind_spmf Zc (\<lambda>_. map_spmf (\<lambda>ka. pub (fst (fst ka))) KAc)"
      by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = map_spmf (\<lambda>ka. pub (fst (fst ka))) KAc"
      by (simp add: bind_spmf_const lossless_Zc lossless_weight_spmfD)
    finally show ?thesis by (simp add: spmf.map_comp o_def)
  qed
  from arg_cong[where f="map_spmf fst", OF e]
  have pg: "pgen = map_spmf (\<lambda>ka. pub (fst (fst ka))) KAc" unfolding l r .
  have "map_spmf (\<lambda>s. (pub (fst (fst (snd s))), fst s)) (pair_spmf Zc KAc)
      = Zc \<bind> (\<lambda>z. map_spmf (\<lambda>\<pi>. (\<pi>, z)) (map_spmf (\<lambda>ka. pub (fst (fst ka))) KAc))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = Zc \<bind> (\<lambda>z. map_spmf (\<lambda>\<pi>. (\<pi>, z)) pgen)" by (simp only: pg[symmetric])
  also have "\<dots> = bind_spmf pgen (\<lambda>\<pi>. bind_spmf Zc (\<lambda>z. return_spmf (\<pi>, z)))"
    unfolding map_spmf_conv_bind_spmf by (rule bind_commute_spmf)
  also have "\<dots> = pair_spmf pgen Zc" by (simp add: pair_spmf_alt_def)
  finally show ?thesis .
qed

end

text \<open>The exact game satisfies the interface of \<open>Attempts\<close>.\<close>

sublocale active_checks \<subseteq> ex: attempt_keygen keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub "pair_spmf \<mu>h coin" aview ares okx "\<lambda>\<pi> z. kp \<pi> (eff z)" "\<lambda>\<pi> z. ssh \<pi> (eff z)" "\<lambda>\<pi> z. opn \<pi> (eff z)" aux
    "\<lambda>C z. sopn C (eff z)" tr C0 \<kappa>
proof
  interpret gx: attempt_game keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub "pair_spmf \<mu>h coin" aview ares okx "\<lambda>\<pi> z. kp \<pi> (eff z)" "\<lambda>\<pi> z. ssh \<pi> (eff z)" "\<lambda>\<pi> z. opn \<pi> (eff z)" aux
    "\<lambda>C z. sopn C (eff z)" tr C0 \<kappa> ..
  show "aview C z = ares C (aview C' z)" if "C \<subseteq> C'" for C C' z
    by (simp add: aview_def ares_def base.view_res[OF that] dview_res[OF that])
  show "tr C w g = tr C w g'" if "\<And>j. j \<in> C \<Longrightarrow> g j = g' j" for C g g' w using that by (rule base.tr_local)
  show "lossless_spmf (pair_spmf \<mu>h coin)" by (rule base.lossless_mu)
  show "C0 \<subseteq> {..<n}" "card C0 \<le> d" by (rule base.C0_ok)+
  show "map_spmf (\<lambda>z. (fst z, aview C (snd z), gx.spost (fst z) (snd z))) (pair_spmf pgen (pair_spmf \<mu>h coin))
     = map_spmf (\<lambda>w. (pub (fst (fst (snd w))), aview C (fst w), gx.spost' C (fst w) (fst (snd w)) (snd (snd w))))
         (pair_spmf (pair_spmf \<mu>h coin) (pair_spmf base.key_and_shares aux))"
    if C: "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C
  proof -
    let ?L = "\<lambda>t :: 'pub \<times> ('h \<times> 'g). (fst t, aview C (snd t), gx.spost (fst t) (snd t))"
    let ?R = "\<lambda>s :: ('h \<times> 'g) \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x.
        (pub (fst (fst (snd s))), aview C (fst s), gx.spost' C (fst s) (fst (snd s)) (snd (snd s)))"
    note base_eq = base.pre_open_ok[OF C, folded Zc_def KAc_def]
    have "pair_spmf pgen Zc \<bind> (\<lambda>t. return_spmf (?L t)) = pair_spmf Zc KAc \<bind> (\<lambda>s. return_spmf (?R s))"
    proof (rule bind_spmf_split_finite[where J="range pre" and I="\<lambda>t. pre (fst (snd t))" and I'="\<lambda>s. pre (fst (fst s))"])
      show "finite (range pre)" by (rule fin_pre)
      show "pre (fst (snd t)) \<in> range pre" for t :: "'pub \<times> ('h \<times> 'g)" by simp
      show "pre (fst (fst s)) \<in> range pre" for s :: "('h \<times> 'g) \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x" by simp
      fix w assume "w \<in> range pre"
      show "pair_spmf pgen Zc \<bind> (\<lambda>t. if pre (fst (snd t)) = w then return_spmf (?L t) else return_pmf None)
          = pair_spmf Zc KAc \<bind> (\<lambda>s. if pre (fst (fst s)) = w then return_spmf (?R s) else return_pmf None)"
      proof (cases "valid (\<Delta> w)")
        case True
        define S where "S z = (sh (\<Delta> w) (fst z), snd z)" for z :: "'h \<times> 'g"
        define kk where "kk t = (if prev (fst (snd t)) = act (\<Delta> w) w
            then return_spmf (fst t, (w, (Inl (fst (snd t)) :: 'v + 'u)), snd (snd t)) else return_pmf None)"
          for t :: "'pub \<times> 'v \<times> ('o \<times> ('ek \<times> 'dk) \<times> 'sh list) option"
        have Sap: "S = apfst (sh (\<Delta> w))" by (auto simp add: S_def fun_eq_iff)
        have SZ: "map_spmf S Zc = Zc"
          unfolding Sap Zc_def pair_map_spmf1[symmetric] by (simp only: sh_inv[OF True])
        have iff: "prev (view C (S z)) = act (\<Delta> w) w \<longleftrightarrow> pre (fst z) = w" if z: "z \<in> set_spmf Zc" for z
        proof -
          have "fst z \<in> set_spmf \<mu>h" using z by (auto simp add: Zc_def)
          then have "prev (view C (S z)) = act (\<Delta> w) (pre (fst z))"
            using pre_view[OF C, of "sh (\<Delta> w) (fst z)" "snd z"] pre_sh[OF True, of "fst z"] by (simp add: S_def)
          then show ?thesis by (simp add: inj_eq[OF act_inj[OF True]])
        qed
        have ef: "eff z = S z" if "pre (fst z) = w" for z
          using that by (simp add: eff_def dv_def S_def)
        have ox: "okx z \<longleftrightarrow> ok (S z)" if "pre (fst z) = w" for z
          using that True by (simp add: okx_def dv_def ef[OF that])
        have av: "aview C z = (w, Inl (view C (S z)))" if "pre (fst z) = w" for z
          using that True by (simp add: aview_def dv_def ef[OF that])
        have ptL: "(if pre (fst z) = w then return_spmf (?L (\<pi>, z)) else return_pmf None)
            = kk (\<pi>, view C (S z), base.spost \<pi> (S z))" if z: "z \<in> set_spmf Zc" for \<pi> z
        proof (cases "pre (fst z) = w")
          case e: True
          have sp: "gx.spost \<pi> z = base.spost \<pi> (S z)"
            unfolding gx.spost_def base.spost_def ef[OF e] ox[OF e] by (rule refl)
          show ?thesis using iff[OF z] e by (simp add: kk_def sp av[OF e])
        next
          case False
          then show ?thesis using iff[OF z] by (simp add: kk_def)
        qed
        have ptR: "(if pre (fst z) = w then return_spmf (?R (z, ka)) else return_pmf None)
            = kk (pub (fst (fst ka)), view C (S z), base.spost' C (S z) (fst ka) (snd ka))" if z: "z \<in> set_spmf Zc" for z ka
        proof (cases "pre (fst z) = w")
          case e: True
          have sp: "gx.spost' C z (fst ka) (snd ka) = base.spost' C (S z) (fst ka) (snd ka)"
            unfolding gx.spost'_def base.spost'_def ef[OF e] ox[OF e] by (rule refl)
          show ?thesis using iff[OF z] e by (simp add: kk_def sp av[OF e])
        next
          case False
          then show ?thesis using iff[OF z] by (simp add: kk_def)
        qed
        have "pair_spmf pgen Zc \<bind> (\<lambda>t. if pre (fst (snd t)) = w then return_spmf (?L t) else return_pmf None)
            = pair_spmf pgen Zc \<bind> (\<lambda>t. kk (fst t, view C (S (snd t)), base.spost (fst t) (S (snd t))))"
        proof (rule bind_spmf_cong[OF refl])
          fix t assume "t \<in> set_spmf (pair_spmf pgen Zc)"
          then have zt: "snd t \<in> set_spmf Zc" by auto
          obtain \<pi> z where t: "t = (\<pi>, z)" by (cases t)
          show "(if pre (fst (snd t)) = w then return_spmf (?L t) else return_pmf None)
              = kk (fst t, view C (S (snd t)), base.spost (fst t) (S (snd t)))"
            unfolding t using ptL[of z \<pi>] zt by (simp add: t)
        qed
        also have "\<dots> = map_spmf (\<lambda>t. (fst t, view C (snd t), base.spost (fst t) (snd t))) (pair_spmf pgen (map_spmf S Zc)) \<bind> kk"
          by (simp add: pair_map_spmf2 bind_map_spmf o_def)
        also have "\<dots> = map_spmf (\<lambda>s. (pub (fst (fst (snd s))), view C (fst s), base.spost' C (fst s) (fst (snd s)) (snd (snd s))))
              (pair_spmf (map_spmf S Zc) KAc) \<bind> kk"
          unfolding SZ by (simp only: base_eq)
        also have "\<dots> = pair_spmf Zc KAc \<bind> (\<lambda>s. kk (pub (fst (fst (snd s))), view C (S (fst s)), base.spost' C (S (fst s)) (fst (snd s)) (snd (snd s))))"
          by (simp add: pair_map_spmf1 bind_map_spmf o_def)
        also have "\<dots> = pair_spmf Zc KAc \<bind> (\<lambda>s. if pre (fst (fst s)) = w then return_spmf (?R s) else return_pmf None)"
        proof (rule bind_spmf_cong[OF refl])
          fix s assume "s \<in> set_spmf (pair_spmf Zc KAc)"
          then have zs: "fst s \<in> set_spmf Zc" by auto
          obtain z ka where s: "s = (z, ka)" by (cases s)
          show "kk (pub (fst (fst (snd s))), view C (S (fst s)), base.spost' C (S (fst s)) (fst (snd s)) (snd (snd s)))
              = (if pre (fst (fst s)) = w then return_spmf (?R s) else return_pmf None)"
            unfolding s using ptR[of z ka] zs by (simp add: s)
        qed
        finally show ?thesis .
      next
        case False
        define kk2 where "kk2 t = (if pre (fst (snd t)) = w
            then return_spmf (fst t, (w, (Inr (dview (\<Delta> w) C (snd t)) :: 'v + 'u)), (None :: ('o \<times> ('ek \<times> 'dk) \<times> 'sh list) option))
            else return_pmf None)"
          for t :: "'pub \<times> ('h \<times> 'g)"
        have "pair_spmf pgen Zc \<bind> (\<lambda>t. if pre (fst (snd t)) = w then return_spmf (?L t) else return_pmf None)
            = pair_spmf pgen Zc \<bind> kk2"
          by (rule bind_spmf_cong[OF refl]) (use False in \<open>auto simp add: kk2_def aview_def gx.spost_def okx_def dv_def\<close>)
        also have "\<dots> = map_spmf (\<lambda>s. (pub (fst (fst (snd s))), fst s)) (pair_spmf Zc KAc) \<bind> kk2"
          by (simp only: pub_marginal)
        also have "\<dots> = pair_spmf Zc KAc \<bind> (\<lambda>s. kk2 (pub (fst (fst (snd s))), fst s))"
          by (simp add: bind_map_spmf o_def)
        also have "\<dots> = pair_spmf Zc KAc \<bind> (\<lambda>s. if pre (fst (fst s)) = w then return_spmf (?R s) else return_pmf None)"
          by (rule bind_spmf_cong[OF refl]) (use False in \<open>auto simp add: kk2_def aview_def gx.spost'_def okx_def dv_def\<close>)
        finally show ?thesis .
      qed
    qed
    then show ?thesis by (simp add: map_spmf_conv_bind_spmf Zc_def KAc_def)
  qed
qed

text \<open>The protocol game: the same attempts and views, with the real check as the verdict and
  with the outputs of an attempt that passed with an error.\<close>

sublocale active_checks \<subseteq> rl: attempt_game keygen encaps decaps kem_key_gen n d share slot_list
    pgen pub "pair_spmf \<mu>h coin" aview ares okr kpr sshr opnr aux
    "\<lambda>C z. sopn C (eff z)" tr C0 \<kappa> ..

lemma natt_mem: "rs \<noteq> [] \<Longrightarrow> natt rs a \<in> set rs"
proof -
  assume "rs \<noteq> []"
  then have "min a (length rs - 1) < length rs" by (cases rs) (auto simp add: min_def)
  then show ?thesis unfolding natt_def by (rule nth_mem)
qed

context active_checks
begin

lemma spost_agree: "\<not> badz z \<Longrightarrow> rl.spost \<pi> z = ex.spost \<pi> z"
  by (auto simp add: rl.spost_def ex.spost_def okr_def okx_def badz_def kpr_def sshr_def opnr_def)

lemma pposts_agree:
  assumes zs: "zs \<in> set_spmf (iid (length slot_list) rl.att)"
    and nb: "\<not> (\<exists>t\<in>set zs. \<exists>z\<in>set (snd t). badz z)"
  shows "rl.pposts \<iota> zs = ex.pposts \<iota> zs"
  unfolding rl.pposts_def ex.pposts_def
proof (rule map_cong[OF refl])
  fix i assume "i \<in> set [0..<length slot_list]"
  then have i: "i < length zs" using set_iid_length[OF zs] by simp
  then have m: "zs ! i \<in> set zs" by (rule nth_mem)
  then have "zs ! i \<in> set_spmf rl.att" using zs by (rule set_iid_set[rotated])
  then have "snd (zs ! i) \<in> set_spmf (iid (Suc \<kappa>) (pair_spmf \<mu>h coin))" by (auto simp add: rl.att_def)
  then have "length (snd (zs ! i)) = Suc \<kappa>" by (rule set_iid_length)
  then have "snd (zs ! i) \<noteq> []" by auto
  then have "natt (snd (zs ! i)) (snd \<iota> i) \<in> set (snd (zs ! i))" by (rule natt_mem)
  then have "\<not> badz (natt (snd (zs ! i)) (snd \<iota> i))" using nb m by blast
  then show "rl.spost (fst (zs ! i)) (natt (snd (zs ! i)) (snd \<iota> i)) = ex.spost (fst (zs ! i)) (natt (snd (zs ! i)) (snd \<iota> i))"
    by (rule spost_agree)
qed

lemma bad_bound:
  "measure (measure_spmf (iid (length slot_list) rl.att)) {zs. \<exists>t\<in>set zs. \<exists>z\<in>set (snd t). badz z}
   \<le> real (length slot_list) * (real (Suc \<kappa>) * \<epsilon>)"
proof -
  have "measure (measure_spmf (pair_spmf \<mu>h coin)) {z. (\<lambda>h \<gamma>. \<not> valid (\<Delta> (pre h)) \<and> pass (\<Delta> (pre h)) h \<gamma>) (fst z) (snd z)} \<le> \<epsilon>"
  proof (rule pair_dep_bound)
    fix h assume "h \<in> set_spmf \<mu>h"
    show "measure (measure_spmf coin) {\<gamma>. \<not> valid (\<Delta> (pre h)) \<and> pass (\<Delta> (pre h)) h \<gamma>} \<le> \<epsilon>"
    proof (cases "valid (\<Delta> (pre h))")
      case True then show ?thesis using eps_nonneg by simp
    next
      case False then show ?thesis using sound[OF False, of h] by simp
    qed
  qed (rule eps_nonneg)
  then have z: "measure (measure_spmf (pair_spmf \<mu>h coin)) {z. badz z} \<le> \<epsilon>" by (simp add: badz_def dv_def)
  have "measure (measure_spmf rl.att) {t. (\<lambda>rs. \<exists>z\<in>set rs. badz z) (snd t)}
      \<le> measure (measure_spmf (iid (Suc \<kappa>) (pair_spmf \<mu>h coin))) {rs. \<exists>z\<in>set rs. badz z}"
    unfolding rl.att_def by (rule pair_snd_bound)
  also have "\<dots> \<le> real (Suc \<kappa>) * measure (measure_spmf (pair_spmf \<mu>h coin)) {z. badz z}" by (rule iid_union_bound)
  also have "\<dots> \<le> real (Suc \<kappa>) * \<epsilon>" using z by (simp add: mult_left_mono)
  finally have a: "measure (measure_spmf rl.att) {t. \<exists>z\<in>set (snd t). badz z} \<le> real (Suc \<kappa>) * \<epsilon>" .
  have "measure (measure_spmf (iid (length slot_list) rl.att)) {zs. \<exists>t\<in>set zs. (\<lambda>t. \<exists>z\<in>set (snd t). badz z) t}
      \<le> real (length slot_list) * measure (measure_spmf rl.att) {t. \<exists>z\<in>set (snd t). badz z}"
    by (rule iid_union_bound)
  also have "\<dots> \<le> real (length slot_list) * (real (Suc \<kappa>) * \<epsilon>)" using a by (simp add: mult_left_mono)
  finally show ?thesis .
qed

text \<open>The two games are close: they differ only when an attempt with an invalid deviation passes.\<close>

lemma real_close:
  "\<bar>spmf (rl.real_game b \<sigma> \<A>) x - spmf (ex.real_game b \<sigma> \<A>) x\<bar> \<le> real (length slot_list) * (real (Suc \<kappa>) * \<epsilon>)"
proof -
  let ?p = "iid (length slot_list) rl.att"
  have r: "rl.real_game b \<sigma> \<A> = ?p \<bind> (\<lambda>zs. let \<iota> = rl.corr \<sigma> zs in rl.body b \<A> \<iota> (rl.pview \<iota> zs) (rl.pposts \<iota> zs))"
    by (rule rl.real_game_def)
  text \<open>Attempts, views, the index reached and the second stage do not mention the verdict, so
    they are the same constants in both games.\<close>
  have e: "ex.real_game b \<sigma> \<A> = ?p \<bind> (\<lambda>zs. let \<iota> = rl.corr \<sigma> zs in rl.body b \<A> \<iota> (rl.pview \<iota> zs) (ex.pposts \<iota> zs))"
    by (rule ex.real_game_def)
  have "\<bar>spmf (rl.real_game b \<sigma> \<A>) x - spmf (ex.real_game b \<sigma> \<A>) x\<bar>
      \<le> measure (measure_spmf ?p) {zs. \<exists>t\<in>set zs. \<exists>z\<in>set (snd t). badz z}"
    unfolding r e
  proof (rule spmf_bind_until_bad)
    fix zs assume zs: "zs \<in> set_spmf ?p" and nb: "\<not> (\<exists>t\<in>set zs. \<exists>z\<in>set (snd t). badz z)"
    show "(let \<iota> = rl.corr \<sigma> zs in rl.body b \<A> \<iota> (rl.pview \<iota> zs) (rl.pposts \<iota> zs))
        = (let \<iota> = rl.corr \<sigma> zs in rl.body b \<A> \<iota> (rl.pview \<iota> zs) (ex.pposts \<iota> zs))"
      by (simp add: pposts_agree[OF zs nb])
  qed
  then show ?thesis using bad_bound by simp
qed

text \<open>
  Against parties that deviate before the opening, with adaptive corruptions, aborts and
  erasures: the advantage is at most the IND-CCA term of the simulator of the exact game plus
  twice the soundness error of the checks, once per attempt of every slot. The right-hand
  side does not mention \<open>dkp\<close>, \<open>dssh\<close>, \<open>dopn\<close>.
\<close>

theorem active_secure:
  "rl.real_adv \<sigma> \<A> \<le> real (length slot_list) * base.cca_adv (base.release_reduction (ex.sim \<sigma> \<A>))
      + 2 * (real (length slot_list) * (real (Suc \<kappa>) * \<epsilon>))"
proof -
  have x: "\<bar>spmf (ex.real_game True \<sigma> \<A>) True - spmf (ex.real_game False \<sigma> \<A>) True\<bar>
      \<le> real (length slot_list) * base.cca_adv (base.release_reduction (ex.sim \<sigma> \<A>))"
    using ex.attempts_secure[of \<sigma> \<A>] by (simp add: ex.real_adv_def)
  show ?thesis unfolding rl.real_adv_def
    using real_close[of True \<sigma> \<A> True] real_close[of False \<sigma> \<A> True] x by linarith
qed

theorem exact_is_ideal: "ex.real_game b \<sigma> \<A> = base.release_game b (ex.sim \<sigma> \<A>)"
  by (rule ex.attempts_real_is_ideal)

end

end
