theory Complete_Unpacked
  imports Check_Complete Wire_Active Consensus_Coupling.Dispute
begin

text \<open>
  The honest program of the unpacked key generation as a function, and the hypothesis
  \<open>complete\<close> of locale \<open>dispute\<close> for it: if every participant's messages and posts are those
  of its program (on any seeds), the public check passes.

  Code (pqtr-mpc \<open>protocol.rs\<close>): \<open>Party::step\<close> for the rounds of the unpacked key generation,
  \<open>Party::deal\<close>, \<open>Party::receive_deals\<close>, \<open>Party::squares\<close>, \<open>Party::pair_mask\<close>,
  \<open>Party::announce\<close>, \<open>Party::commit\<close>, \<open>Party::reveal\<close>, \<open>Party::check\<close>, \<open>derive_view\<close>,
  \<open>public_coin\<close>, \<open>check_values\<close>. What is modelled and how:
  \<^item> Rounds: point-to-point \<open>UDeal\<close>, \<open>USquare\<close>; public \<open>UAnnounce\<close>, \<open>UCommit\<close>, \<open>UReveal\<close>,
    \<open>UCheck\<close>. Two families of rows: type 0 (degree d) and type 1 (zero sharings, degree 2d).
  \<^item> A seed gives, per type and chunk, the coefficients of the dealt polynomial (the code draws
    them from the seed's tape: the secret and \<open>degree + 1 - slots\<close> randomisers, the secret 0 for
    a zero sharing), the pair seeds the party sends, and its coin. Every seed gives polynomials
    of the right shape (\<open>dpoly\<close>), so nothing is assumed of the tape.
  \<^item> Extraction: row \<open>\<rho>\<close> of type t is \<open>\<Sum>i. V t (ex t \<rho>) i * share of dealer i of chunk chk t \<rho>\<close>
    (\<open>receive_deals\<close>: \<open>dot(vmat[r], col)\<close>, chunk-major).
  \<^item> Squares: the member a of the basis \<open>Bs q\<close> of collector q sends, for each row m that q
    collects (\<open>col m = q\<close>), \<open>lag0 * x_m(a)^2 + zmask\<close> with the pair masks of \<open>Wire_Active\<close>;
    the mask of a pair is the stream of the pair's seed, which the pair's sender (\<open>psnd\<close>, the
    code's \<open>pair_seed_sender\<close>) carries in its deal message to the other.
  \<^item> The coin: commitment \<open>com p v\<close> and reveal v; the challenges are a function \<open>gam\<close> of the
    reveals (\<open>public_coin\<close>, \<open>derive_view\<close>); no check post without a valid coin.
  \<^item> \<open>Party::check\<close>: per coordinate of the extension, blind row plus the challenge combination of
    the other rows of the type (types 0 and 1), and blind plus combination of \<open>x_m^2 - y_m\<close>;
    the complaint flag for a missing deal message, a missing square message (collectors) or a
    missing announced square. The extension's 13 coordinates are the type \<open>'kk\<close>.
  \<^item> \<open>check_values\<close> (\<open>ucheck_fails\<close>): a check post of a participant missing or with its flag
    set, or for some coordinate the type-0 values not on degree d over the participants, or the
    type-1 or square values not on degree 2d with value 0 at 0, or too few participants.
  Message bodies are structured values, not the flat field vectors of the code; a body of the
  wrong length (on which the code raises the complaint flag) is not representable here.
  \<open>ext_degree_and_value\<close> (interpolation on the first \<open>degree + 1\<close> points, comparison on the
  rest) is taken as the test "on degree k over the participants" (\<open>deg_on\<close>, \<open>deg0_on\<close>), as in
  \<open>Degree_Check\<close>; that the two agree is not proved here.
\<close>

datatype urnd = UDeal | USquare

datatype upub = UAnnounce | UCommit | UReveal | UCheck

datatype 'ps ubody = DealB "nat \<Rightarrow> nat \<Rightarrow> gf3329" "'ps option" | SqB "nat \<Rightarrow> gf3329"

datatype ('c, 'v, 'kk) upost = PAnn "nat \<Rightarrow> gf3329" | PCom 'c | PRev 'v
  | PChk "'kk \<Rightarrow> gf3329" "'kk \<Rightarrow> gf3329" "'kk \<Rightarrow> gf3329" bool

record ('ps, 'v) useed =
  coeffs :: "nat \<Rightarrow> nat \<Rightarrow> gf3329 list"
  pseeds :: "nat \<Rightarrow> 'ps"
  coinv :: 'v

locale uplan =
  fixes parts :: "nat set" and pt :: "nat \<Rightarrow> gf3329" and d :: nat
    and V :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> gf3329" and chk ex :: "nat \<Rightarrow> nat \<Rightarrow> nat"
    and bl0 bl1 sb :: "'kk::finite \<Rightarrow> nat" and C0 C1 :: "nat set" and xr :: "nat \<Rightarrow> nat" and main :: nat
    and col :: "nat \<Rightarrow> nat" and Bs :: "nat \<Rightarrow> nat set" and psnd :: "nat \<Rightarrow> nat \<Rightarrow> nat"
    and mstream :: "'ps \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> gf3329" and zseed :: 'ps
    and com :: "nat \<Rightarrow> 'v \<Rightarrow> 'c"
    and gam :: "(nat \<Rightarrow> 'v) \<Rightarrow> ('kk \<Rightarrow> nat \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> nat \<Rightarrow> gf3329) \<times> ('kk \<Rightarrow> nat \<Rightarrow> gf3329)"
    and rel :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes fin_parts: "finite parts" and inj_pt: "inj_on pt parts" and room: "2 * d < card parts"
    and col_parts: "\<And>m. m < main \<Longrightarrow> col m \<in> parts"
    and Bs_parts: "\<And>q. q \<in> parts \<Longrightarrow> Bs q \<subseteq> parts"
    and Bs_card: "\<And>q. q \<in> parts \<Longrightarrow> 2 * d < card (Bs q)"
    and psnd_sym: "\<And>a b. psnd a b = psnd b a" and psnd_in: "\<And>a b. psnd a b = a \<or> psnd a b = b"
    and fin_C: "finite C0" "finite C1"
begin

subsection \<open>The program\<close>

definition expects :: "urnd \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "expects r a q \<longleftrightarrow> a \<in> parts \<and> q \<in> parts \<and> (case r of UDeal \<Rightarrow> True | USquare \<Rightarrow> a \<in> Bs q \<and> (\<exists>m<main. col m = q))"

definition collects :: "nat \<Rightarrow> bool" where "collects p \<longleftrightarrow> (\<exists>m<main. col m = p)"

lemma collects_col: "m < main \<Longrightarrow> collects (col m)"
  unfolding collects_def by blast

definition dpoly :: "('ps, 'v) useed \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> gf3329 poly" where
  "dpoly s t c = (if t = 0 then Poly (take (Suc d) (coeffs s 0 c)) else pCons 0 (Poly (take (2 * d) (coeffs s t c))))"

definition dealt :: "('ps, 'v) useed \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'ps ubody" where
  "dealt s p q = DealB (\<lambda>t c. poly (dpoly s t c) (pt q)) (if psnd p q = p \<and> q \<noteq> p then Some (pseeds s q) else None)"

definition shareof :: "(urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> gf3329" where
  "shareof I i t c = (case I UDeal i of Some (DealB f _) \<Rightarrow> f t c | _ \<Rightarrow> 0)"

definition row :: "(urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> gf3329" where
  "row I t \<rho> = (\<Sum>i\<in>parts. V t (ex t \<rho>) i * shareof I i t (chk t \<rho>))"

definition pseed :: "('ps, 'v) useed \<Rightarrow> (urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'ps" where
  "pseed s I p ob = (if psnd p ob = p then pseeds s ob
     else (case I UDeal ob of Some (DealB _ (Some z)) \<Rightarrow> z | _ \<Rightarrow> zseed))"

definition sqv :: "('ps, 'v) useed \<Rightarrow> (urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> gf3329" where
  "sqv s I p q m = lag0 pt (Bs q) p * (row I 0 (xr m) * row I 0 (xr m))
     + zmask (\<lambda>a ob. mstream (pseed s I a ob) q m) (Bs q) p"

definition annval :: "(urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> gf3329" where
  "annval I q m = (\<Sum>a\<in>Bs q. case I USquare a of Some (SqB f) \<Rightarrow> f m | _ \<Rightarrow> 0)"

definition deal_ok :: "(urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<Rightarrow> nat \<Rightarrow> bool" where
  "deal_ok I p \<longleftrightarrow> (\<forall>i\<in>parts. \<exists>f z. I UDeal i = Some (DealB f z) \<and> (z \<noteq> None \<longleftrightarrow> psnd i p = i \<and> p \<noteq> i))"

definition sq_ok :: "(urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<Rightarrow> nat \<Rightarrow> bool" where
  "sq_ok I p \<longleftrightarrow> (\<forall>a\<in>Bs p. \<exists>f. I USquare a = Some (SqB f))"

definition coin_ok :: "(upub \<Rightarrow> nat \<Rightarrow> ('c, 'v, 'kk) upost option) \<Rightarrow> bool" where
  "coin_ok P \<longleftrightarrow> (\<forall>q\<in>parts. \<exists>v. P UReveal q = Some (PRev v) \<and> P UCommit q = Some (PCom (com q v)))"

definition revs :: "(upub \<Rightarrow> nat \<Rightarrow> ('c, 'v, 'kk) upost option) \<Rightarrow> nat \<Rightarrow> 'v" where
  "revs P q = (if q \<in> parts then (case P UReveal q of Some (PRev v) \<Rightarrow> v | _ \<Rightarrow> undefined) else undefined)"

definition yv :: "(upub \<Rightarrow> nat \<Rightarrow> ('c, 'v, 'kk) upost option) \<Rightarrow> nat \<Rightarrow> gf3329" where
  "yv P m = (case P UAnnounce (col m) of Some (PAnn f) \<Rightarrow> f m | _ \<Rightarrow> 0)"

definition y_ok :: "(upub \<Rightarrow> nat \<Rightarrow> ('c, 'v, 'kk) upost option) \<Rightarrow> bool" where
  "y_ok P \<longleftrightarrow> (\<forall>m<main. \<exists>f. P UAnnounce (col m) = Some (PAnn f))"

definition chkpost :: "(urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<Rightarrow> (upub \<Rightarrow> nat \<Rightarrow> ('c, 'v, 'kk) upost option) \<Rightarrow> nat
    \<Rightarrow> ('c, 'v, 'kk) upost" where
  "chkpost I P p = (case gam (revs P) of (g0, g1, gs) \<Rightarrow>
     PChk (\<lambda>c. row I 0 (bl0 c) + (\<Sum>\<rho>\<in>C0. g0 c \<rho> * row I 0 \<rho>))
          (\<lambda>c. row I 1 (bl1 c) + (\<Sum>\<rho>\<in>C1. g1 c \<rho> * row I 1 \<rho>))
          (\<lambda>c. row I 1 (sb c) + (\<Sum>m<main. gs c m * (row I 0 (xr m) * row I 0 (xr m) - yv P m)))
          (\<not> deal_ok I p \<or> (collects p \<and> \<not> sq_ok I p) \<or> \<not> y_ok P))"

text \<open>The party reads only the messages it expects (\<open>inbox.get(d)\<close> for the dealers, the basis
  members of its collection): its program is run on its inbox restricted to those.\<close>

definition restr :: "nat \<Rightarrow> (urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<Rightarrow> urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option" where
  "restr p I r a = (if expects r a p then I r a else None)"

definition prog0 :: "nat \<Rightarrow> ('ps, 'v) useed \<Rightarrow> (urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<Rightarrow> (upub \<Rightarrow> nat \<Rightarrow> ('c, 'v, 'kk) upost option)
    \<Rightarrow> (urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<times> (upub \<Rightarrow> ('c, 'v, 'kk) upost option)" where
  "prog0 p s I P =
     ((\<lambda>r q. case r of
         UDeal \<Rightarrow> if q \<in> parts then Some (dealt s p q) else None
       | USquare \<Rightarrow> if q \<in> parts \<and> p \<in> Bs q \<and> collects q then Some (SqB (\<lambda>m. if col m = q then sqv s I p q m else 0)) else None),
      (\<lambda>k. case k of
         UAnnounce \<Rightarrow> if collects p then Some (PAnn (\<lambda>m. if col m = p then annval I p m else 0)) else None
       | UCommit \<Rightarrow> Some (PCom (com p (coinv s)))
       | UReveal \<Rightarrow> Some (PRev (coinv s))
       | UCheck \<Rightarrow> if coin_ok P then Some (chkpost I P p) else None))"

definition uprog :: "nat \<Rightarrow> ('ps, 'v) useed \<Rightarrow> (urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<Rightarrow> (upub \<Rightarrow> nat \<Rightarrow> ('c, 'v, 'kk) upost option)
    \<Rightarrow> (urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option) \<times> (upub \<Rightarrow> ('c, 'v, 'kk) upost option)" where
  "uprog p s I P = (if p \<in> parts then prog0 p s (restr p I) P else (\<lambda>_ _. None, \<lambda>_. None))"

definition chk0 :: "('c, 'v, 'kk) upost option \<Rightarrow> 'kk \<Rightarrow> gf3329" where
  "chk0 x c = (case x of Some (PChk a _ _ _) \<Rightarrow> a c | _ \<Rightarrow> 0)"
definition chk1 :: "('c, 'v, 'kk) upost option \<Rightarrow> 'kk \<Rightarrow> gf3329" where
  "chk1 x c = (case x of Some (PChk _ a _ _) \<Rightarrow> a c | _ \<Rightarrow> 0)"
definition chks :: "('c, 'v, 'kk) upost option \<Rightarrow> 'kk \<Rightarrow> gf3329" where
  "chks x c = (case x of Some (PChk _ _ a _) \<Rightarrow> a c | _ \<Rightarrow> 0)"
definition flagged :: "('c, 'v, 'kk) upost option \<Rightarrow> bool" where
  "flagged x = (case x of Some (PChk _ _ _ fl) \<Rightarrow> fl | _ \<Rightarrow> True)"

definition ucheck_fails :: "(upub \<Rightarrow> nat \<Rightarrow> ('c, 'v, 'kk) upost option) \<Rightarrow> bool" where
  "ucheck_fails P \<longleftrightarrow> \<not> 2 * d < card parts \<or> (\<exists>p\<in>parts. flagged (P UCheck p))
     \<or> (\<exists>c. (\<lambda>j. chk0 (P UCheck j) c) \<notin> deg_on d parts pt)
     \<or> (\<exists>c. (\<lambda>j. chk1 (P UCheck j) c) \<notin> deg0_on (2 * d) parts pt)
     \<or> (\<exists>c. (\<lambda>j. chks (P UCheck j) c) \<notin> deg0_on (2 * d) parts pt)"

definition ucoin_fault :: "(upub \<Rightarrow> nat \<Rightarrow> ('c, 'v, 'kk) upost option) \<Rightarrow> nat \<Rightarrow> upub option" where
  "ucoin_fault P p = (if p \<notin> parts then None else
     (case P UCommit p of
        Some (PCom c) \<Rightarrow> (case P UReveal p of Some (PRev v) \<Rightarrow> if com p v = c then None else Some UReveal | _ \<Rightarrow> Some UReveal)
      | _ \<Rightarrow> Some UCommit))"

definition uvalid :: "(urnd, nat, 'ps ubody, unit) msg \<Rightarrow> bool" where
  "uvalid m \<longleftrightarrow> mfrom m \<in> parts"

subsection \<open>An honest run\<close>

text \<open>The polynomials of the rows: the extraction applied to the dealt polynomials.\<close>

definition RP :: "(nat \<Rightarrow> ('ps, 'v) useed) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> gf3329 poly" where
  "RP \<sigma> t \<rho> = (\<Sum>i\<in>parts. smult (V t (ex t \<rho>) i) (dpoly (\<sigma> i) t (chk t \<rho>)))"

lemma degree_dpoly0: "degree (dpoly s 0 c) \<le> d"
  unfolding dpoly_def by (simp, rule degree_le) (simp add: nth_default_def)

lemma degree_dpoly1:
  assumes "t \<noteq> 0"
  shows "degree (dpoly s t c) \<le> 2 * d"
proof -
  have e: "dpoly s t c = pCons 0 (Poly (take (2 * d) (coeffs s t c)))" using assms by (simp add: dpoly_def)
  show ?thesis unfolding e by (rule degree_le) (auto simp add: coeff_pCons nth_default_def split: nat.split)
qed

lemma poly_dpoly1: "t \<noteq> 0 \<Longrightarrow> poly (dpoly s t c) 0 = 0"
  by (simp add: dpoly_def)

lemma degree_RP0: "degree (RP \<sigma> 0 \<rho>) \<le> d"
  unfolding RP_def
  by (rule degree_sum_le[OF fin_parts]) (rule order_trans[OF degree_smult_le degree_dpoly0])

lemma degree_RP1: "t \<noteq> 0 \<Longrightarrow> degree (RP \<sigma> t \<rho>) \<le> 2 * d"
  unfolding RP_def
  by (rule degree_sum_le[OF fin_parts]) (rule order_trans[OF degree_smult_le degree_dpoly1])

lemma poly_RP1: "t \<noteq> 0 \<Longrightarrow> poly (RP \<sigma> t \<rho>) 0 = 0"
  unfolding RP_def by (simp add: poly_sum poly_dpoly1)

context
  fixes \<sigma> :: "nat \<Rightarrow> ('ps, 'v) useed" and I :: "nat \<Rightarrow> urnd \<Rightarrow> nat \<Rightarrow> 'ps ubody option"
    and P :: "upub \<Rightarrow> nat \<Rightarrow> ('c, 'v, 'kk) upost option"
  assumes msgs: "\<And>p r q b. p \<in> parts \<Longrightarrow> fst (uprog p (\<sigma> p) (I p) P) r q = Some b \<Longrightarrow> I q r p = Some b"
    and pubs: "\<And>p k x. p \<in> parts \<Longrightarrow> snd (uprog p (\<sigma> p) (I p) P) k = Some x \<Longrightarrow> P k p = Some x"
begin

lemma deal_in: "i \<in> parts \<Longrightarrow> p \<in> parts \<Longrightarrow> I p UDeal i = Some (dealt (\<sigma> i) i p)"
  by (rule msgs) (simp_all add: uprog_def prog0_def)

lemma rdeal: "i \<in> parts \<Longrightarrow> p \<in> parts \<Longrightarrow> restr p (I p) UDeal i = Some (dealt (\<sigma> i) i p)"
  by (simp add: restr_def expects_def deal_in)

lemma row_honest: "p \<in> parts \<Longrightarrow> row (restr p (I p)) t \<rho> = poly (RP \<sigma> t \<rho>) (pt p)"
  unfolding row_def RP_def poly_sum
  by (rule sum.cong) (simp_all add: shareof_def rdeal dealt_def)

text \<open>Both members of a pair use the seed of the pair's sender.\<close>

definition PS :: "nat \<Rightarrow> nat \<Rightarrow> 'ps" where
  "PS a ob = pseeds (\<sigma> (psnd a ob)) (if psnd a ob = a then ob else a)"

lemma PS_sym: "PS a ob = PS ob a"
  using psnd_in[of a ob] by (auto simp add: PS_def psnd_sym[of ob a])

lemma pseed_honest:
  assumes "a \<in> parts" "ob \<in> parts" "a \<noteq> ob"
  shows "pseed (\<sigma> a) (restr a (I a)) a ob = PS a ob"
proof (cases "psnd a ob = a")
  case True
  then show ?thesis by (simp add: pseed_def PS_def)
next
  case False
  then have ob: "psnd a ob = ob" using psnd_in[of a ob] by simp
  then have "psnd ob a = ob" by (simp add: psnd_sym)
  then show ?thesis using False ob assms by (simp add: pseed_def PS_def rdeal dealt_def)
qed

definition XP :: "nat \<Rightarrow> gf3329 poly" where "XP m = RP \<sigma> 0 (xr m)"

lemma sq_in:
  assumes q: "q \<in> parts" "collects q" and a: "a \<in> Bs q"
  shows "I q USquare a = Some (SqB (\<lambda>m. if col m = q then sqv (\<sigma> a) (restr a (I a)) a q m else 0))"
proof -
  have ap: "a \<in> parts" using Bs_parts[OF q(1)] a by blast
  show ?thesis by (rule msgs[OF ap]) (simp add: uprog_def prog0_def ap q a)
qed

lemma sqv_honest:
  assumes q: "q \<in> parts" and a: "a \<in> Bs q"
  shows "sqv (\<sigma> a) (restr a (I a)) a q m = sqmsg pt (Bs q) (\<lambda>a ob. mstream (PS a ob) q m) (\<lambda>j. poly (XP m) (pt j)) a"
proof -
  have ap: "a \<in> parts" using Bs_parts[OF q] a by blast
  have z: "zmask (\<lambda>a' ob. mstream (pseed (\<sigma> a) (restr a (I a)) a' ob) q m) (Bs q) a
      = zmask (\<lambda>a' ob. mstream (PS a' ob) q m) (Bs q) a"
    unfolding zmask_def
  proof (rule sum.cong[OF refl])
    fix ob assume "ob \<in> Bs q - {a}"
    then have "ob \<in> parts" "ob \<noteq> a" using Bs_parts[OF q] by auto
    then show "(if a < ob then mstream (pseed (\<sigma> a) (restr a (I a)) a ob) q m else - mstream (pseed (\<sigma> a) (restr a (I a)) a ob) q m)
        = (if a < ob then mstream (PS a ob) q m else - mstream (PS a ob) q m)"
      using pseed_honest[OF ap] by simp
  qed
  show ?thesis unfolding sqv_def sqmsg_def z by (simp add: row_honest[OF ap] XP_def)
qed

lemma annval_honest:
  assumes q: "q \<in> parts" "collects q" and m: "col m = q"
  shows "annval (restr q (I q)) q m = poly (XP m) 0 * poly (XP m) 0"
proof -
  have fB: "finite (Bs q)" using Bs_parts[OF q(1)] fin_parts by (rule finite_subset)
  have iB: "inj_on pt (Bs q)" using inj_pt Bs_parts[OF q(1)] by (rule inj_on_subset)
  have dX: "degree (XP m) \<le> d" by (simp add: XP_def degree_RP0)
  have r: "restr q (I q) USquare a = I q USquare a" if "a \<in> Bs q" for a
    using that q Bs_parts[OF q(1)] by (auto simp add: restr_def expects_def collects_def)
  have "annval (restr q (I q)) q m = (\<Sum>a\<in>Bs q. sqmsg pt (Bs q) (\<lambda>a ob. mstream (PS a ob) q m) (\<lambda>j. poly (XP m) (pt j)) a)"
    unfolding annval_def by (rule sum.cong[OF refl]) (simp add: r sq_in[OF q] m sqv_honest[OF q(1)])
  also have "\<dots> = announced (Bs q) {} (\<lambda>_. None) (sqmsg pt (Bs q) (\<lambda>a ob. mstream (PS a ob) q m) (\<lambda>j. poly (XP m) (pt j)))"
    by (simp add: announced_def)
  also have "\<dots> = poly (XP m) 0 * poly (XP m) 0"
    by (rule announce_no_error[OF fB iB Bs_card[OF q(1)] dX]) (simp_all add: PS_sym)
  finally show ?thesis .
qed

lemma coin_honest: "coin_ok P"
  unfolding coin_ok_def
proof
  fix q assume q: "q \<in> parts"
  have "P UReveal q = Some (PRev (coinv (\<sigma> q)))" by (rule pubs[OF q]) (simp add: uprog_def prog0_def q)
  moreover have "P UCommit q = Some (PCom (com q (coinv (\<sigma> q))))" by (rule pubs[OF q]) (simp add: uprog_def prog0_def q)
  ultimately show "\<exists>v. P UReveal q = Some (PRev v) \<and> P UCommit q = Some (PCom (com q v))" by blast
qed

lemma ann_in: "m < main \<Longrightarrow> P UAnnounce (col m) = Some (PAnn (\<lambda>m'. if col m' = col m then annval (restr (col m) (I (col m))) (col m) m' else 0))"
  by (rule pubs[OF col_parts]) (simp_all add: uprog_def prog0_def col_parts collects_col)

lemma y_honest: "m < main \<Longrightarrow> yv P m = poly (XP m) 0 * poly (XP m) 0"
  by (simp add: yv_def ann_in annval_honest col_parts collects_col)

lemma y_ok_honest: "y_ok P"
  unfolding y_ok_def using ann_in by blast

lemma check_in: "p \<in> parts \<Longrightarrow> P UCheck p = Some (chkpost (restr p (I p)) P p)"
  by (rule pubs) (simp_all add: uprog_def prog0_def coin_honest)

lemma flag_honest: "p \<in> parts \<Longrightarrow> \<not> flagged (P UCheck p)"
proof -
  assume p: "p \<in> parts"
  have dok: "deal_ok (restr p (I p)) p"
    unfolding deal_ok_def using p psnd_sym by (auto simp add: rdeal dealt_def)
  have sok: "sq_ok (restr p (I p)) p" if "collects p"
    unfolding sq_ok_def
  proof
    fix a assume a: "a \<in> Bs p"
    have "restr p (I p) USquare a = I p USquare a"
      using a p that Bs_parts[OF p] by (auto simp add: restr_def expects_def collects_def)
    then show "\<exists>f. restr p (I p) USquare a = Some (SqB f)" using sq_in[OF p that a] by simp
  qed
  show ?thesis using dok sok y_ok_honest
    by (simp add: check_in[OF p] chkpost_def flagged_def split: prod.split)
qed

theorem checks_pass: "\<not> ucheck_fails P"
proof -
  obtain g0 g1 gs where g: "gam (revs P) = (g0, g1, gs)" by (cases "gam (revs P)") auto
  define Q0 where "Q0 c = RP \<sigma> 0 (bl0 c) + (\<Sum>\<rho>\<in>C0. smult (g0 c \<rho>) (RP \<sigma> 0 \<rho>))" for c
  define Q1 where "Q1 c = RP \<sigma> 1 (bl1 c) + (\<Sum>\<rho>\<in>C1. smult (g1 c \<rho>) (RP \<sigma> 1 \<rho>))" for c
  define Qs where "Qs c = RP \<sigma> 1 (sb c) + (\<Sum>m<main. smult (gs c m) (XP m * XP m - [:poly (XP m) 0 * poly (XP m) 0:]))" for c
  have v0: "chk0 (P UCheck j) c = poly (Q0 c) (pt j)" if "j \<in> parts" for j c
    using that by (simp add: chk0_def check_in chkpost_def g Q0_def row_honest poly_sum)
  have v1: "chk1 (P UCheck j) c = poly (Q1 c) (pt j)" if "j \<in> parts" for j c
    using that by (simp add: chk1_def check_in chkpost_def g Q1_def row_honest poly_sum)
  have vs: "chks (P UCheck j) c = poly (Qs c) (pt j)" if "j \<in> parts" for j c
  proof -
    have "(\<Sum>m<main. gs c m * (row (restr j (I j)) 0 (xr m) * row (restr j (I j)) 0 (xr m) - yv P m))
        = (\<Sum>m<main. gs c m * (poly (XP m) (pt j) * poly (XP m) (pt j) - poly (XP m) 0 * poly (XP m) 0))"
      by (rule sum.cong[OF refl]) (simp add: row_honest[OF that] y_honest XP_def)
    then show ?thesis using that by (simp add: chks_def check_in chkpost_def g Qs_def row_honest poly_sum)
  qed
  have dQ0: "degree (Q0 c) \<le> d" for c
  proof -
    have "degree (\<Sum>\<rho>\<in>C0. smult (g0 c \<rho>) (RP \<sigma> 0 \<rho>)) \<le> d"
      by (rule degree_sum_le[OF fin_C(1)]) (rule order_trans[OF degree_smult_le degree_RP0])
    then show ?thesis unfolding Q0_def by (rule degree_add_le[OF degree_RP0])
  qed
  have one: "(1 :: nat) \<noteq> 0" by simp
  have dQ1: "degree (Q1 c) \<le> 2 * d \<and> poly (Q1 c) 0 = 0" for c
  proof -
    have "degree (\<Sum>\<rho>\<in>C1. smult (g1 c \<rho>) (RP \<sigma> 1 \<rho>)) \<le> 2 * d"
      by (rule degree_sum_le[OF fin_C(2)]) (rule order_trans[OF degree_smult_le degree_RP1[OF one]])
    then have "degree (Q1 c) \<le> 2 * d" unfolding Q1_def by (rule degree_add_le[OF degree_RP1[OF one]])
    moreover have "poly (Q1 c) 0 = 0" by (simp add: Q1_def poly_sum poly_RP1)
    ultimately show ?thesis ..
  qed
  have dX: "degree (XP m) \<le> d" for m by (simp add: XP_def degree_RP0)
  have dsq: "degree (XP m * XP m - [:poly (XP m) 0 * poly (XP m) 0:]) \<le> 2 * d" for m
  proof -
    have "degree (XP m * XP m) \<le> 2 * d" using degree_mult_le[of "XP m" "XP m"] dX[of m] by simp
    then show ?thesis by (rule degree_diff_le) simp
  qed
  have dQs: "degree (Qs c) \<le> 2 * d \<and> poly (Qs c) 0 = 0" for c
  proof -
    have "degree (\<Sum>m<main. smult (gs c m) (XP m * XP m - [:poly (XP m) 0 * poly (XP m) 0:])) \<le> 2 * d"
      by (rule degree_sum_le) (simp_all add: dsq)
    then have "degree (Qs c) \<le> 2 * d" unfolding Qs_def by (rule degree_add_le[OF degree_RP1[OF one]])
    moreover have "poly (Qs c) 0 = 0" by (simp add: Qs_def poly_sum poly_RP1)
    ultimately show ?thesis ..
  qed
  have c0: "(\<lambda>j. chk0 (P UCheck j) c) \<in> deg_on d parts pt" for c
    unfolding deg_on_def using dQ0 v0 by blast
  have c1: "(\<lambda>j. chk1 (P UCheck j) c) \<in> deg0_on (2 * d) parts pt" for c
    unfolding deg0_on_def using dQ1 v1 by blast
  have cs: "(\<lambda>j. chks (P UCheck j) c) \<in> deg0_on (2 * d) parts pt" for c
    unfolding deg0_on_def using dQs vs by blast
  show ?thesis unfolding ucheck_fails_def using room flag_honest c0 c1 cs by blast
qed

end

subsection \<open>The dispute rules hold of the program, and so does \<open>complete\<close>\<close>

theorem unpacked_complete:
  assumes "\<And>p r q b. p \<in> parts \<Longrightarrow> fst (uprog p (\<sigma> p) (I p) P) r q = Some b \<Longrightarrow> I q r p = Some b"
    and "\<And>p k x. p \<in> parts \<Longrightarrow> snd (uprog p (\<sigma> p) (I p) P) k = Some x \<Longrightarrow> P k p = Some x"
  shows "\<not> ucheck_fails P"
  by (rule checks_pass[OF assms])

end

sublocale uplan \<subseteq> ud: dispute uvalid rel expects parts uprog ucoin_fault ucheck_fails
proof
  show "mfrom m \<in> parts" if "uvalid m" for m using that by (simp add: uvalid_def)
  show "expects r p q" if "fst (uprog p s I P) r q = Some b" for p s I P r q b
    using that by (auto simp add: uprog_def prog0_def expects_def collects_def split: urnd.splits if_splits)
  show "uprog p s I P = uprog p s I' P" if "\<And>r a. expects r a p \<Longrightarrow> I r a = I' r a" for p s I I' P
  proof -
    have "restr p I = restr p I'" using that by (auto simp add: restr_def fun_eq_iff)
    then show ?thesis by (simp add: uprog_def)
  qed
  show "a \<in> parts \<and> q \<in> parts" if "expects r a q" for r a q using that by (simp add: expects_def)
  show "snd (uprog p s I P') k \<noteq> None" if "ucoin_fault P p = Some k" for P p k s I P'
    using that by (auto simp add: ucoin_fault_def uprog_def prog0_def split: if_splits option.splits upost.splits upub.splits)
  show "\<exists>k' y. P k' p = Some y \<and> snd (uprog p s I P') k' \<noteq> Some y"
    if f: "ucoin_fault P p = Some k" and x: "P k p = Some x" for P p k x s I P'
  proof -
    have p: "p \<in> parts" using f by (simp add: ucoin_fault_def split: if_splits)
    have cm: "snd (uprog p s I P') UCommit = Some (PCom (com p (coinv s)))"
      and rv: "snd (uprog p s I P') UReveal = Some (PRev (coinv s))" using p by (simp_all add: uprog_def prog0_def)
    show ?thesis
    proof (cases "P UCommit p")
      case None
      then have "k = UCommit" using f p by (simp add: ucoin_fault_def)
      with None x show ?thesis by simp
    next
      case (Some y)
      show ?thesis
      proof (cases "\<exists>c. y = PCom c")
        case False
        then show ?thesis using Some cm by (intro exI[of _ UCommit] exI[of _ y]) auto
      next
        case True
        then obtain c where y: "y = PCom c" by blast
        show ?thesis
        proof (cases "com p (coinv s) = c")
          case False
          then show ?thesis using Some y cm by (intro exI[of _ UCommit] exI[of _ y]) auto
        next
          case True
          have "k = UReveal" using f p Some y by (auto simp add: ucoin_fault_def split: option.splits upost.splits if_splits)
          then have xr: "P UReveal p = Some x" using x by simp
          have "x \<noteq> PRev (coinv s)"
          proof
            assume "x = PRev (coinv s)"
            then have "ucoin_fault P p = None" using p Some y xr True by (simp add: ucoin_fault_def)
            with f show False by simp
          qed
          then show ?thesis using xr rv by (intro exI[of _ UReveal] exI[of _ x]) auto
        qed
      qed
    qed
  qed
  show "\<not> ucheck_fails P"
    if "\<And>p r q b. p \<in> parts \<Longrightarrow> fst (uprog p (\<sigma> p) (I p) P) r q = Some b \<Longrightarrow> I q r p = Some b"
      "\<And>p k x. p \<in> parts \<Longrightarrow> snd (uprog p (\<sigma> p) (I p) P) k = Some x \<Longrightarrow> P k p = Some x" for \<sigma> I P
    by (rule unpacked_complete[OF that])
qed

text \<open>So in the unpacked key generation a failed check names somebody, with no hypothesis
  left on the programs: \<open>failed_check_names_someone\<close> of \<open>Dispute\<close> for this instance.\<close>

theorem (in uplan) unpacked_failed_check_names_someone:
  "ucheck_fails (posts C) \<Longrightarrow> \<exists>p. ud.blamed C p \<or> ud.silent C p"
  by (rule ud.failed_check_names_someone)

subsection \<open>An instance\<close>

text \<open>The code's rule for who sends a pair's mask seed (\<open>Plan::pair_seed_sender\<close>) meets the two
  assumptions on \<open>psnd\<close>.\<close>

definition code_psnd :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "code_psnd a b = (if (min a b + max a b) mod 2 = 0 then min a b else max a b)"

lemma code_psnd_sym: "code_psnd a b = code_psnd b a"
  by (simp add: code_psnd_def min.commute max.commute)

lemma code_psnd_in: "code_psnd a b = a \<or> code_psnd a b = b"
  by (auto simp add: code_psnd_def min_def max_def)

text \<open>Three participants, degree 1, one collector (party 0) with basis all three, one main row,
  the pair seeds chosen by the code's rule; the coin, the commitment and the streams are trivial.\<close>

global_interpretation toy_uplan: uplan "{0, 1, 2}" "\<lambda>j. gf_points 3 ! j" 1 "\<lambda>_ _ _. 1" "\<lambda>_ _. 0" "\<lambda>_ _. 0"
  "\<lambda>_ :: unit. 0" "\<lambda>_. 0" "\<lambda>_. 1" "{1}" "{1}" "\<lambda>_. 1" 1 "\<lambda>_. 0" "\<lambda>_. {0, 1, 2}" code_psnd
  "\<lambda>(_ :: unit) _ _. 0" "()" "\<lambda>_ (v :: unit). v" "\<lambda>_. (\<lambda>_ _. 0, \<lambda>_ _. 0, \<lambda>_ _. 0)" "\<lambda>_ _. False"
proof unfold_locales
  have g: "distinct (gf_points 3)" "length (gf_points 3) = 3" using gf_points[of 3] by simp_all
  show "inj_on (\<lambda>j. gf_points 3 ! j) {0, 1, 2 :: nat}"
    using g by (auto simp add: inj_on_def nth_eq_iff_index_eq)
qed (simp_all add: code_psnd_sym code_psnd_in)

end
