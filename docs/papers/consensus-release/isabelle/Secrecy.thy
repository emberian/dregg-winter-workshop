theory Secrecy
  imports Construction_A
begin

text \<open>
  Static secrecy of construction A as built in pqtr-sched.

  The set of opened atoms (corrupted members, and honest members whose seed for the tag is
  released) is fixed before the keys are generated and does not satisfy the formula. Corrupted
  members may register keys of their own choice (the set \<open>rogue\<close> below). Opening
  after the challenge ciphertext exists (late corruption) is out of scope: it is a
  selective-opening problem.

  This theory proves the bound for the scheme in which the gate coefficients, the
  encapsulation coins and the body key are fresh. Theory Secrecy_ROM connects it to the code,
  where they are derived from the message key by a hash modelled as a random oracle.
\<close>

section \<open>Reordering independent samplers\<close>

lemma telescope_abs:
  fixes f :: "nat \<Rightarrow> real"
  shows "\<bar>f 0 - f n\<bar> \<le> (\<Sum>i<n. \<bar>f i - f (Suc i)\<bar>)"
proof (induction n)
  case 0 show ?case by simp
next
  case (Suc n)
  have "\<bar>f 0 - f (Suc n)\<bar> \<le> \<bar>f 0 - f n\<bar> + \<bar>f n - f (Suc n)\<bar>" by linarith
  with Suc show ?case by simp
qed

lemma pull_2nd:
  assumes "lossless_spmf (f j)" "j \<in> set xs"
  shows "bind_spmf A (\<lambda>a. bind_spmf (sampf f xs) (\<lambda>b. F a b))
       = bind_spmf (f j) (\<lambda>y. bind_spmf A (\<lambda>a. bind_spmf (sampf f xs) (\<lambda>b. F a (b(j := y)))))"
proof -
  have "bind_spmf A (\<lambda>a. bind_spmf (sampf f xs) (\<lambda>b. F a b))
      = bind_spmf A (\<lambda>a. bind_spmf (f j) (\<lambda>y. bind_spmf (sampf f xs) (\<lambda>b. F a (b(j := y)))))"
    by (rule bind_spmf_cong[OF refl]) (rule sampf_update_bind[where f=f and j=j, OF assms])
  also have "\<dots> = bind_spmf (f j) (\<lambda>y. bind_spmf A (\<lambda>a. bind_spmf (sampf f xs) (\<lambda>b. F a (b(j := y)))))"
    by (rule bind_commute_spmf)
  finally show ?thesis .
qed

lemma pull_3rd:
  assumes "lossless_spmf (f j)" "j \<in> set xs"
  shows "bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf (sampf f xs) (\<lambda>c. F a b c)))
       = bind_spmf (f j) (\<lambda>z. bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf (sampf f xs) (\<lambda>c. F a b (c(j := z))))))"
proof -
  have "bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf (sampf f xs) (\<lambda>c. F a b c)))
      = bind_spmf A (\<lambda>a. bind_spmf (f j) (\<lambda>z. bind_spmf B (\<lambda>b. bind_spmf (sampf f xs) (\<lambda>c. F a b (c(j := z))))))"
    by (rule bind_spmf_cong[OF refl]) (rule pull_2nd[where f=f and j=j, OF assms])
  also have "\<dots> = bind_spmf (f j) (\<lambda>z. bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf (sampf f xs) (\<lambda>c. F a b (c(j := z))))))"
    by (rule bind_commute_spmf)
  finally show ?thesis .
qed

lemma pull_three:
  assumes 1: "lossless_spmf (f i)" "i \<in> set xs" and 2: "lossless_spmf (g j)" "j \<in> set ys"
    and 3: "lossless_spmf (e k)" "k \<in> set zs"
  shows "bind_spmf (sampf f xs) (\<lambda>a. bind_spmf (sampf g ys) (\<lambda>b. bind_spmf (sampf e zs) (\<lambda>c. F a b c)))
       = bind_spmf (f i) (\<lambda>x. bind_spmf (g j) (\<lambda>y. bind_spmf (e k) (\<lambda>z.
           bind_spmf (sampf f xs) (\<lambda>a. bind_spmf (sampf g ys) (\<lambda>b. bind_spmf (sampf e zs) (\<lambda>c.
             F (a(i := x)) (b(j := y)) (c(k := z))))))))"
proof -
  have "bind_spmf (sampf f xs) (\<lambda>a. bind_spmf (sampf g ys) (\<lambda>b. bind_spmf (sampf e zs) (\<lambda>c. F a b c)))
      = bind_spmf (f i) (\<lambda>x. bind_spmf (sampf f xs) (\<lambda>a. bind_spmf (sampf g ys) (\<lambda>b. bind_spmf (sampf e zs) (\<lambda>c. F (a(i := x)) b c))))"
    by (rule sampf_update_bind[where f=f and j=i, OF 1])
  also have "\<dots> = bind_spmf (f i) (\<lambda>x. bind_spmf (g j) (\<lambda>y. bind_spmf (sampf f xs) (\<lambda>a. bind_spmf (sampf g ys) (\<lambda>b.
        bind_spmf (sampf e zs) (\<lambda>c. F (a(i := x)) (b(j := y)) c)))))"
    by (rule bind_spmf_cong[OF refl]) (rule pull_2nd[where f=g and j=j, OF 2])
  also have "\<dots> = bind_spmf (f i) (\<lambda>x. bind_spmf (g j) (\<lambda>y. bind_spmf (e k) (\<lambda>z.
           bind_spmf (sampf f xs) (\<lambda>a. bind_spmf (sampf g ys) (\<lambda>b. bind_spmf (sampf e zs) (\<lambda>c.
             F (a(i := x)) (b(j := y)) (c(k := z))))))))"
    by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule pull_3rd[where f=e and j=k, OF 3])
  finally show ?thesis .
qed

lemma pull_4th:
  "bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf C (\<lambda>c. bind_spmf E (\<lambda>d. F a b c d))))
   = bind_spmf E (\<lambda>d. bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf C (\<lambda>c. F a b c d))))"
proof -
  have "bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf C (\<lambda>c. bind_spmf E (\<lambda>d. F a b c d))))
      = bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf E (\<lambda>d. bind_spmf C (\<lambda>c. F a b c d))))"
    by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule bind_commute_spmf)
  also have "\<dots> = bind_spmf A (\<lambda>a. bind_spmf E (\<lambda>d. bind_spmf B (\<lambda>b. bind_spmf C (\<lambda>c. F a b c d))))"
    by (rule bind_spmf_cong[OF refl], rule bind_commute_spmf)
  also have "\<dots> = bind_spmf E (\<lambda>d. bind_spmf A (\<lambda>a. bind_spmf B (\<lambda>b. bind_spmf C (\<lambda>c. F a b c d))))"
    by (rule bind_commute_spmf)
  finally show ?thesis .
qed

section \<open>The setting\<close>

locale secrecy =
  FS: formula_sharing pt N +
  K: kem seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
  +
  fixes formula :: "'a formula"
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
  assumes wf_formula: "FS.wf formula"
    and unauthorized: "\<not> sat opened formula"
    and atoms_cover: "l \<in> set (leaf_paths formula) \<Longrightarrow> atom_at formula l \<in> set atoms"
    and lossless_seed_gen: "lossless_spmf seed_gen"
    and lossless_coin_gen: "lossless_spmf coin_gen"
    and lossless_kem_key_gen: "lossless_spmf kem_key_gen"
    and rogue_opened: "rogue \<subseteq> opened"
begin

abbreviation ls :: "nat list list" where "ls \<equiv> leaf_paths formula"

text \<open>A leaf is honest if its atom is not opened.\<close>

definition hon :: "nat list \<Rightarrow> bool" where "hon l \<longleftrightarrow> atom_at formula l \<notin> opened"

definition pkf :: "('a \<Rightarrow> 'seed) \<Rightarrow> 'a \<Rightarrow> 'pk" where "pkf sd = (\<lambda>a. K.kem_pk (sd a))"

definition osd :: "('a \<Rightarrow> 'seed) \<Rightarrow> 'a \<Rightarrow> 'seed option" where
  "osd sd = (\<lambda>a. if a \<in> opened then Some (sd a) else None)"

text \<open>Rogue keys. The atoms in \<open>rogue\<close> belong to corrupted members who register encapsulation
  keys of their own choice: the adversary names them together with the sender context, after
  it has seen every honest key and every opened seed. \<open>ek P ctx\<close> is the key function the
  policy then holds: the adversary's key at a rogue atom, the honestly generated key elsewhere.
  Rogue atoms count as opened (\<open>rogue \<subseteq> opened\<close>), nothing else is assumed about their keys.\<close>

definition ek :: "('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> 'a \<Rightarrow> 'pk" where
  "ek P ctx = (\<lambda>a. if a \<in> rogue then rkeys ctx a else P a)"

lemma ek_honest: "a \<notin> rogue \<Longrightarrow> ek P ctx a = P a"
  by (simp add: ek_def)

text \<open>The encapsulation of leaf l and the key that masks its share: the encapsulated key, or
  (in a hybrid, where rk l holds) an independent random key.\<close>

definition mat :: "('a \<Rightarrow> 'pk) \<Rightarrow> (nat list \<Rightarrow> 'coin) \<Rightarrow> (nat list \<Rightarrow> 'k) \<Rightarrow> (nat list \<Rightarrow> bool)
    \<Rightarrow> nat list \<Rightarrow> 'kc \<times> 'k" where
  "mat P cn kr rk l = (case encaps_det (P (atom_at formula l)) (cn l) of (c, k) \<Rightarrow> (c, if rk l then kr l else k))"

text \<open>The wrap of leaf l: the share, or (in a hybrid, where jk l holds) zero, under the mask.\<close>

definition wrapf :: "'d \<Rightarrow> (nat list \<Rightarrow> 'kc \<times> 'k) \<Rightarrow> (nat list \<Rightarrow> bool) \<Rightarrow> (nat list \<Rightarrow> 'm \<Rightarrow> 'f)
    \<Rightarrow> nat list \<Rightarrow> 'kc \<times> 'w" where
  "wrapf h mt jk sh l = (fst (mt l), mask (snd (mt l)) h l (if jk l then 0 else sh l))"

text \<open>
  The adversary has two stages. Stage 1 sees every public key and the seeds of the opened
  atoms, and outputs a sender context, two messages and a state. Stage 2 sees the ciphertext
  (header, wraps in leaf order, body) and produces an output. A final test D of the message
  key, the digest and the output decides the experiment; for secrecy the output is the guess
  and D returns it.
\<close>

type_synonym ('a', 'pk', 'seed', 'ctx', 'msg', 'st') stage1 =
  "('a' \<Rightarrow> 'pk') \<Rightarrow> ('a' \<Rightarrow> 'seed' option) \<Rightarrow> ('ctx' \<times> 'msg' \<times> 'msg' \<times> 'st') spmf"

type_synonym ('ctx', 'msg', 'st', 'm', 'f') pre_state =
  "'ctx' \<times> 'msg' \<times> 'msg' \<times> 'st' \<times> ('m' \<Rightarrow> 'f') \<times> (nat list \<Rightarrow> ('m' \<Rightarrow> 'f') list)"

definition pre :: "('a, 'pk, 'seed, 'ctx, 'msg, 'st) stage1 \<Rightarrow> ('a \<Rightarrow> 'pk) \<Rightarrow> ('a \<Rightarrow> 'seed option)
    \<Rightarrow> ('ctx, 'msg, 'st, 'm, 'f) pre_state spmf" where
  "pre \<A>1 P os = bind_spmf (\<A>1 P os) (\<lambda>(ctx, m0, m1, st).
     bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf.
       return_spmf (ctx, m0, m1, st, K, cf))))"

definition hv :: "('a \<Rightarrow> 'pk) \<Rightarrow> ('ctx, 'msg, 'st, 'm, 'f) pre_state \<Rightarrow> 'd" where
  "hv P v = (case v of (ctx, m0, m1, st, K, cf) \<Rightarrow> digest (header (formula, ek P ctx) ctx))"

definition shv :: "('ctx, 'msg, 'st, 'm, 'f) pre_state \<Rightarrow> nat list \<Rightarrow> 'm \<Rightarrow> 'f" where
  "shv v = (case v of (ctx, m0, m1, st, K, cf) \<Rightarrow> FS.dist formula K cf)"

definition post :: "bool \<Rightarrow> ('st \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<times> 'body \<Rightarrow> 'o spmf) \<Rightarrow> (('m \<Rightarrow> 'f) \<Rightarrow> 'd \<Rightarrow> 'o \<Rightarrow> bool)
    \<Rightarrow> ('a \<Rightarrow> 'pk) \<Rightarrow> 'bk \<Rightarrow> ('ctx, 'msg, 'st, 'm, 'f) pre_state \<Rightarrow> (nat list \<Rightarrow> 'kc \<times> 'w) \<Rightarrow> bool spmf" where
  "post b \<A>2 D P bk v w = (case v of (ctx, m0, m1, st, K, cf) \<Rightarrow>
     if valid_msgs m0 m1 then
       \<A>2 st (header (formula, ek P ctx) ctx, map w ls, aead_enc bk (header (formula, ek P ctx) ctx, map w ls) (if b then m0 else m1))
         \<bind> (\<lambda>out. return_spmf (D K (digest (header (formula, ek P ctx) ctx)) out))
     else return_pmf None)"

text \<open>The experiment with fresh randomness. With \<open>rk = jk = (\<lambda>_. False)\<close> it is the scheme:
  fresh message key, coefficients, coins and body key.\<close>

definition hyb :: "(nat list \<Rightarrow> bool) \<Rightarrow> (nat list \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> ('a, 'pk, 'seed, 'ctx, 'msg, 'st) stage1
    \<Rightarrow> ('st \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<times> 'body \<Rightarrow> 'o spmf) \<Rightarrow> (('m \<Rightarrow> 'f) \<Rightarrow> 'd \<Rightarrow> 'o \<Rightarrow> bool) \<Rightarrow> bool spmf" where
  "hyb rk jk b \<A>1 \<A>2 D = do {
     sd \<leftarrow> sampf (\<lambda>_. seed_gen) atoms;
     cn \<leftarrow> sampf (\<lambda>_. coin_gen) ls;
     kr \<leftarrow> sampf (\<lambda>_. kem_key_gen) ls;
     bk \<leftarrow> bk_gen;
     v \<leftarrow> pre \<A>1 (pkf sd) (osd sd);
     post b \<A>2 D (pkf sd) bk v (wrapf (hv (pkf sd) v) (mat (ek (pkf sd) (fst v)) cn kr rk) jk (shv v)) }"

section \<open>The three assumptions as games, and the reductions\<close>

text \<open>One-time security of the wrap mask under a uniform KEM key: the adversary names a
  digest, a leaf and two shares, and sees one of them masked.\<close>

definition dem_game :: "bool \<Rightarrow> (('d \<times> nat list \<times> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f)) \<times> 's) spmf \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "dem_game b \<B>1 \<B>2 = do {
     k \<leftarrow> kem_key_gen;
     ((h, l, x0, x1), s) \<leftarrow> \<B>1;
     \<B>2 s (mask k h l (if b then x0 else x1)) }"

definition dem_adv :: "(('d \<times> nat list \<times> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f)) \<times> 's) spmf \<Rightarrow> ('s \<Rightarrow> 'w \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "dem_adv \<B>1 \<B>2 = \<bar>spmf (dem_game True \<B>1 \<B>2) True - spmf (dem_game False \<B>1 \<B>2) True\<bar>"

text \<open>One-time indistinguishability of the body under a fresh body key.\<close>

definition aead_game :: "bool \<Rightarrow> ((('hdr \<times> ('kc \<times> 'w) list) \<times> 'msg \<times> 'msg) \<times> 's) spmf \<Rightarrow> ('s \<Rightarrow> 'body \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "aead_game b \<B>1 \<B>2 = do {
     bk \<leftarrow> bk_gen;
     ((aad, m0, m1), s) \<leftarrow> \<B>1;
     if valid_msgs m0 m1 then \<B>2 s (aead_enc bk aad (if b then m0 else m1)) else return_pmf None }"

definition aead_adv :: "((('hdr \<times> ('kc \<times> 'w) list) \<times> 'msg \<times> 'msg) \<times> 's) spmf \<Rightarrow> ('s \<Rightarrow> 'body \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "aead_adv \<B>1 \<B>2 = \<bar>spmf (aead_game True \<B>1 \<B>2) True - spmf (aead_game False \<B>1 \<B>2) True\<bar>"

text \<open>IND-CPA reduction for leaf l: the challenge public key is the key of l's atom, the
  challenge encapsulation and key are used at leaf l.\<close>

definition cpa_red :: "(nat list \<Rightarrow> bool) \<Rightarrow> (nat list \<Rightarrow> bool) \<Rightarrow> nat list \<Rightarrow> bool \<Rightarrow> ('a, 'pk, 'seed, 'ctx, 'msg, 'st) stage1
    \<Rightarrow> ('st \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<times> 'body \<Rightarrow> 'o spmf) \<Rightarrow> (('m \<Rightarrow> 'f) \<Rightarrow> 'd \<Rightarrow> 'o \<Rightarrow> bool)
    \<Rightarrow> 'pk \<Rightarrow> 'kc \<Rightarrow> 'k \<Rightarrow> bool spmf" where
  "cpa_red rk jk l b \<A>1 \<A>2 D pk c k = do {
     sd \<leftarrow> sampf (\<lambda>_. seed_gen) atoms;
     cn \<leftarrow> sampf (\<lambda>_. coin_gen) ls;
     kr \<leftarrow> sampf (\<lambda>_. kem_key_gen) ls;
     bk \<leftarrow> bk_gen;
     v \<leftarrow> pre \<A>1 ((pkf sd)(atom_at formula l := pk)) (osd sd);
     post b \<A>2 D ((pkf sd)(atom_at formula l := pk)) bk v
       (wrapf (hv ((pkf sd)(atom_at formula l := pk)) v)
          ((mat (ek ((pkf sd)(atom_at formula l := pk)) (fst v)) cn kr rk)(l := (c, k))) jk (shv v)) }"

lemma cpa_hop:
  assumes l: "l \<in> set ls" "hon l" and rk: "\<not> rk l"
  shows "hyb rk jk b \<A>1 \<A>2 D = K.cpa_game True (cpa_red rk jk l b \<A>1 \<A>2 D)"
    and "hyb (rk(l := True)) jk b \<A>1 \<A>2 D = K.cpa_game False (cpa_red rk jk l b \<A>1 \<A>2 D)"
proof -
  let ?a = "atom_at formula l"
  have a: "?a \<in> set atoms" by (rule atoms_cover[OF l(1)])
  have pk: "pkf (sd(?a := \<sigma>)) = (pkf sd)(?a := K.kem_pk \<sigma>)" for sd \<sigma>
    by (auto simp add: pkf_def fun_eq_iff)
  have os: "osd (sd(?a := \<sigma>)) = osd sd" for sd \<sigma>
    using l(2) by (auto simp add: osd_def hon_def fun_eq_iff)
  have nr: "?a \<notin> rogue" using l(2) rogue_opened by (auto simp add: hon_def)
  have eka: "ek (P(?a := x)) c ?a = x" for P x c using nr by (simp add: ek_def)
  have mt0: "mat P (cn(l := \<rho>)) (kr(l := \<kappa>)) rk = (mat P cn kr rk)(l := encaps_det (P ?a) \<rho>)" for P cn kr \<rho> \<kappa>
    using rk by (auto simp add: mat_def fun_eq_iff split: prod.splits)
  have mt1: "mat P (cn(l := \<rho>)) (kr(l := \<kappa>)) (rk(l := True)) = (mat P cn kr rk)(l := (fst (encaps_det (P ?a) \<rho>), \<kappa>))" for P cn kr \<rho> \<kappa>
    by (auto simp add: mat_def fun_eq_iff split: prod.splits)
  note pull = pull_three[where f="\<lambda>_. seed_gen" and g="\<lambda>_. coin_gen" and e="\<lambda>_. kem_key_gen"
      and i="?a" and j=l and k=l and xs=atoms and ys=ls and zs=ls,
      OF lossless_seed_gen a lossless_coin_gen l(1) lossless_kem_key_gen l(1)]
  show "hyb rk jk b \<A>1 \<A>2 D = K.cpa_game True (cpa_red rk jk l b \<A>1 \<A>2 D)"
    unfolding hyb_def
    apply (rule trans[OF pull])
    apply (simp add: K.cpa_game_def cpa_red_def K.encaps_def bind_map_spmf o_def split_def pk os mt0 eka)
    done
  show "hyb (rk(l := True)) jk b \<A>1 \<A>2 D = K.cpa_game False (cpa_red rk jk l b \<A>1 \<A>2 D)"
    unfolding hyb_def
    apply (rule trans[OF pull])
    apply (simp add: K.cpa_game_def cpa_red_def K.encaps_def bind_map_spmf o_def split_def pk os mt1 eka)
    done
qed

text \<open>Mask reduction for leaf l, whose masking key is already random: stage 1 runs the
  experiment up to the shares and names leaf l's share and zero; stage 2 puts the masked value
  in leaf l's wrap and finishes.\<close>

definition dem_red1 :: "nat list \<Rightarrow> ('a, 'pk, 'seed, 'ctx, 'msg, 'st) stage1
    \<Rightarrow> (('d \<times> nat list \<times> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f))
        \<times> (('a \<Rightarrow> 'seed) \<times> (nat list \<Rightarrow> 'coin) \<times> (nat list \<Rightarrow> 'k) \<times> 'bk \<times> ('ctx, 'msg, 'st, 'm, 'f) pre_state)) spmf" where
  "dem_red1 l \<A>1 =
     bind_spmf (sampf (\<lambda>_. seed_gen) atoms) (\<lambda>sd.
     bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
     bind_spmf (sampf (\<lambda>_. kem_key_gen) ls) (\<lambda>kr.
     bind_spmf bk_gen (\<lambda>bk.
     bind_spmf (pre \<A>1 (pkf sd) (osd sd)) (\<lambda>v.
     return_spmf ((hv (pkf sd) v, l, shv v l, 0), (sd, cn, kr, bk, v)))))))"

definition dem_red2 :: "(nat list \<Rightarrow> bool) \<Rightarrow> (nat list \<Rightarrow> bool) \<Rightarrow> nat list \<Rightarrow> bool
    \<Rightarrow> ('st \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<times> 'body \<Rightarrow> 'o spmf) \<Rightarrow> (('m \<Rightarrow> 'f) \<Rightarrow> 'd \<Rightarrow> 'o \<Rightarrow> bool)
    \<Rightarrow> (('a \<Rightarrow> 'seed) \<times> (nat list \<Rightarrow> 'coin) \<times> (nat list \<Rightarrow> 'k) \<times> 'bk \<times> ('ctx, 'msg, 'st, 'm, 'f) pre_state)
    \<Rightarrow> 'w \<Rightarrow> bool spmf" where
  "dem_red2 rk jk l b \<A>2 D s y = (case s of (sd, cn, kr, bk, v) \<Rightarrow>
     post b \<A>2 D (pkf sd) bk v
       ((wrapf (hv (pkf sd) v) (mat (ek (pkf sd) (fst v)) cn kr rk) jk (shv v))(l := (fst (mat (ek (pkf sd) (fst v)) cn kr rk l), y))))"

lemma dem_hop:
  assumes l: "l \<in> set ls" and rk: "rk l" and jk: "\<not> jk l"
  shows "hyb rk jk b \<A>1 \<A>2 D = dem_game True (dem_red1 l \<A>1) (dem_red2 rk jk l b \<A>2 D)"
    and "hyb rk (jk(l := True)) b \<A>1 \<A>2 D = dem_game False (dem_red1 l \<A>1) (dem_red2 rk jk l b \<A>2 D)"
proof -
  have w0: "wrapf h (mat P cn (kr(l := \<kappa>)) rk) jk sh
      = (wrapf h (mat P cn kr rk) jk sh)(l := (fst (mat P cn kr rk l), mask \<kappa> h l (sh l)))" for h P cn kr \<kappa> sh
    using rk jk by (auto simp add: wrapf_def mat_def fun_eq_iff split: prod.splits)
  have w1: "wrapf h (mat P cn (kr(l := \<kappa>)) rk) (jk(l := True)) sh
      = (wrapf h (mat P cn kr rk) jk sh)(l := (fst (mat P cn kr rk l), mask \<kappa> h l 0))" for h P cn kr \<kappa> sh
    using rk jk by (auto simp add: wrapf_def mat_def fun_eq_iff split: prod.splits)
  note pull = pull_3rd[where f="\<lambda>_. kem_key_gen" and j=l and xs=ls, OF lossless_kem_key_gen l]
  show "hyb rk jk b \<A>1 \<A>2 D = dem_game True (dem_red1 l \<A>1) (dem_red2 rk jk l b \<A>2 D)"
    unfolding hyb_def
    apply (rule trans[OF pull])
    apply (simp add: dem_game_def dem_red1_def dem_red2_def bind_spmf_assoc w0)
    done
  show "hyb rk (jk(l := True)) b \<A>1 \<A>2 D = dem_game False (dem_red1 l \<A>1) (dem_red2 rk jk l b \<A>2 D)"
    unfolding hyb_def
    apply (rule trans[OF pull])
    apply (simp add: dem_game_def dem_red1_def dem_red2_def bind_spmf_assoc w1)
    done
qed

text \<open>Body reduction: stage 1 runs the experiment up to the wraps and names the two messages;
  stage 2 hands the ciphertext with the challenge body to the adversary.\<close>

definition aead_red1 :: "(nat list \<Rightarrow> bool) \<Rightarrow> (nat list \<Rightarrow> bool) \<Rightarrow> ('a, 'pk, 'seed, 'ctx, 'msg, 'st) stage1
    \<Rightarrow> ((('hdr \<times> ('kc \<times> 'w) list) \<times> 'msg \<times> 'msg) \<times> ('hdr \<times> ('kc \<times> 'w) list) \<times> ('ctx, 'msg, 'st, 'm, 'f) pre_state) spmf" where
  "aead_red1 rk jk \<A>1 =
     bind_spmf (sampf (\<lambda>_. seed_gen) atoms) (\<lambda>sd.
     bind_spmf (sampf (\<lambda>_. coin_gen) ls) (\<lambda>cn.
     bind_spmf (sampf (\<lambda>_. kem_key_gen) ls) (\<lambda>kr.
     bind_spmf (pre \<A>1 (pkf sd) (osd sd)) (\<lambda>v.
     return_spmf (case v of (ctx, m0, m1, st, K, cf) \<Rightarrow>
       let aad = (header (formula, ek (pkf sd) ctx) ctx, map (wrapf (hv (pkf sd) v) (mat (ek (pkf sd) ctx) cn kr rk) jk (shv v)) ls)
       in ((aad, m0, m1), aad, v))))))"

definition aead_red2 :: "('st \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<times> 'body \<Rightarrow> 'o spmf) \<Rightarrow> (('m \<Rightarrow> 'f) \<Rightarrow> 'd \<Rightarrow> 'o \<Rightarrow> bool)
    \<Rightarrow> ('hdr \<times> ('kc \<times> 'w) list) \<times> ('ctx, 'msg, 'st, 'm, 'f) pre_state \<Rightarrow> 'body \<Rightarrow> bool spmf" where
  "aead_red2 \<A>2 D s body = (case s of ((hdr, ws), (ctx, m0, m1, st, K, cf)) \<Rightarrow>
     \<A>2 st (hdr, ws, body) \<bind> (\<lambda>out. return_spmf (D K (digest hdr) out)))"

lemma aead_hop: "hyb rk jk b \<A>1 \<A>2 D = aead_game b (aead_red1 rk jk \<A>1) (aead_red2 \<A>2 D)"
  unfolding hyb_def
  apply (rule trans[OF pull_4th])
  apply (simp add: aead_game_def aead_red1_def aead_red2_def post_def bind_spmf_assoc split_def Let_def cong: if_cong)
  done

section \<open>The hybrid over leaves\<close>

text \<open>Hybrid i: the first i leaves, where honest, carry a zero share under a random key.\<close>

definition Hp :: "nat \<Rightarrow> nat list \<Rightarrow> bool" where "Hp i l \<longleftrightarrow> l \<in> set (take i ls) \<and> hon l"

definition step_adv :: "nat \<Rightarrow> bool \<Rightarrow> ('a, 'pk, 'seed, 'ctx, 'msg, 'st) stage1
    \<Rightarrow> ('st \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<times> 'body \<Rightarrow> 'o spmf) \<Rightarrow> (('m \<Rightarrow> 'f) \<Rightarrow> 'd \<Rightarrow> 'o \<Rightarrow> bool) \<Rightarrow> real" where
  "step_adv i b \<A>1 \<A>2 D = (if hon (ls ! i) then
     K.cpa_adv (cpa_red (Hp i) (Hp i) (ls ! i) b \<A>1 \<A>2 D)
     + dem_adv (dem_red1 (ls ! i) \<A>1) (dem_red2 ((Hp i)(ls ! i := True)) (Hp i) (ls ! i) b \<A>2 D) else 0)"

text \<open>Only honest leaves cost anything: at an opened leaf (released seed, or rogue key) the
  step is free. No assumption is made about the KEM under a rogue key.\<close>

lemma step_adv_opened: "\<not> hon (ls ! i) \<Longrightarrow> step_adv i b \<A>1 \<A>2 D = 0"
  by (simp add: step_adv_def)

lemma step_adv_nonneg: "0 \<le> step_adv i b \<A>1 \<A>2 D"
  by (simp add: step_adv_def K.cpa_adv_def dem_adv_def)

lemma hyb_step:
  assumes i: "i < length ls"
  shows "\<bar>spmf (hyb (Hp i) (Hp i) b \<A>1 \<A>2 D) True - spmf (hyb (Hp (Suc i)) (Hp (Suc i)) b \<A>1 \<A>2 D) True\<bar>
       \<le> step_adv i b \<A>1 \<A>2 D"
proof (cases "hon (ls ! i) \<and> ls ! i \<notin> set (take i ls)")
  case True
  let ?l = "ls ! i"
  have l: "?l \<in> set ls" using i by simp
  have nH: "\<not> Hp i ?l" using True by (simp add: Hp_def)
  have suc: "Hp (Suc i) = (Hp i)(?l := True)"
    using True i by (auto simp add: Hp_def fun_eq_iff take_Suc_conv_app_nth)
  note c = cpa_hop[of ?l "Hp i" "Hp i" b \<A>1 \<A>2 D, OF l conjunct1[OF True] nH]
  have rk: "((Hp i)(?l := True)) ?l" by simp
  note d = dem_hop[of ?l "(Hp i)(?l := True)" "Hp i" b \<A>1 \<A>2 D, OF l rk nH]
  have s: "step_adv i b \<A>1 \<A>2 D = K.cpa_adv (cpa_red (Hp i) (Hp i) ?l b \<A>1 \<A>2 D)
      + dem_adv (dem_red1 ?l \<A>1) (dem_red2 ((Hp i)(?l := True)) (Hp i) ?l b \<A>2 D)"
    using True by (simp add: step_adv_def)
  show ?thesis
    unfolding s K.cpa_adv_def dem_adv_def suc c(1) c(2)[symmetric] d(1)[symmetric] d(2)[symmetric]
    by linarith
next
  case False
  have "Hp (Suc i) = Hp i"
    using False i by (auto simp add: Hp_def fun_eq_iff take_Suc_conv_app_nth)
  then show ?thesis using step_adv_nonneg[of i b \<A>1 \<A>2 D] by simp
qed

theorem hybrid_over_leaves:
  "\<bar>spmf (hyb (\<lambda>_. False) (\<lambda>_. False) b \<A>1 \<A>2 D) True - spmf (hyb (Hp (length ls)) (Hp (length ls)) b \<A>1 \<A>2 D) True\<bar>
     \<le> (\<Sum>i<length ls. step_adv i b \<A>1 \<A>2 D)"
proof -
  have 0: "Hp 0 = (\<lambda>_. False)" by (simp add: Hp_def fun_eq_iff)
  have "\<bar>spmf (hyb (Hp 0) (Hp 0) b \<A>1 \<A>2 D) True - spmf (hyb (Hp (length ls)) (Hp (length ls)) b \<A>1 \<A>2 D) True\<bar>
      \<le> (\<Sum>i<length ls. \<bar>spmf (hyb (Hp i) (Hp i) b \<A>1 \<A>2 D) True - spmf (hyb (Hp (Suc i)) (Hp (Suc i)) b \<A>1 \<A>2 D) True\<bar>)"
    by (rule telescope_abs)
  also have "\<dots> \<le> (\<Sum>i<length ls. step_adv i b \<A>1 \<A>2 D)"
    by (rule sum_mono) (simp add: hyb_step)
  finally show ?thesis by (simp add: 0)
qed

section \<open>The last hybrid\<close>

text \<open>In the last hybrid the shares at honest leaves are gone. What is left of the sharing is
  the view of the opened atoms, which does not depend on the message key because the opened
  atoms do not satisfy the formula. So any test that a uniform key passes with probability at
  most \<open>\<epsilon>\<close>, whatever the adversary's output, succeeds with probability at most \<open>\<epsilon>\<close>.\<close>

lemma last_hybrid_key_free:
  assumes guess: "\<And>h out. spmf (map_spmf (\<lambda>K. D K h out) (spmf_of_set UNIV)) True \<le> \<epsilon>"
  shows "spmf (hyb (Hp (length ls)) (Hp (length ls)) b \<A>1 \<A>2 D) True \<le> \<epsilon>"
proof -
  let ?jk = "Hp (length ls)"
  have "0 \<le> spmf (map_spmf (\<lambda>K. D K undefined undefined) (spmf_of_set UNIV)) True" by simp
  then have \<epsilon>0: "0 \<le> \<epsilon>" using guess[of undefined undefined] by linarith
  have jk: "?jk l = hon l" if "l \<in> set ls" for l using that by (simp add: Hp_def)
  have wv: "map (wrapf h mt ?jk sh) ls = map (wrapf h mt ?jk (view opened formula sh)) ls" for h mt and sh :: "nat list \<Rightarrow> 'm \<Rightarrow> 'f"
    by (rule map_cong[OF refl]) (auto simp add: wrapf_def view_def jk hon_def)
  have inner: "spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf.
        post b \<A>2 D P bk (ctx, m0, m1, st, K, cf) (wrapf (hv P (ctx, m0, m1, st, K, cf)) mt ?jk (shv (ctx, m0, m1, st, K, cf)))))) True \<le> \<epsilon>"
    for P bk ctx m0 m1 st mt
  proof (cases "valid_msgs m0 m1")
    case False
    then show ?thesis using \<epsilon>0 by (simp add: post_def)
  next
    case True
    let ?hdr = "header (formula, ek P ctx) ctx"
    let ?h = "digest ?hdr"
    define G where "G = (\<lambda>(V :: nat list \<Rightarrow> 'm \<Rightarrow> 'f) (K :: 'm \<Rightarrow> 'f).
      \<A>2 st (?hdr, map (wrapf ?h mt ?jk V) ls, aead_enc bk (?hdr, map (wrapf ?h mt ?jk V) ls) (if b then m0 else m1))
        \<bind> (\<lambda>out. return_spmf (D K ?h out)))"
    define VV where "VV = map_spmf (\<lambda>cf. view opened formula (FS.dist formula (0 :: 'm \<Rightarrow> 'f) cf)) (rcoef formula)"
    have priv: "map_spmf (\<lambda>cf. view opened formula (FS.dist formula K cf)) (rcoef formula) = VV" for K :: "'m \<Rightarrow> 'f"
      unfolding VV_def by (rule FS.share_private[OF wf_formula unauthorized])
    have "bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf.
        post b \<A>2 D P bk (ctx, m0, m1, st, K, cf) (wrapf (hv P (ctx, m0, m1, st, K, cf)) mt ?jk (shv (ctx, m0, m1, st, K, cf)))))
      = bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (rcoef formula) (\<lambda>cf. G (view opened formula (FS.dist formula K cf)) K))"
      using True by (simp add: post_def hv_def shv_def G_def wv[symmetric])
    also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf (map_spmf (\<lambda>cf. view opened formula (FS.dist formula K cf)) (rcoef formula)) (\<lambda>V. G V K))"
      by (simp add: bind_map_spmf o_def)
    also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>K. bind_spmf VV (\<lambda>V. G V K))"
      by (simp only: priv)
    also have "\<dots> = bind_spmf VV (\<lambda>V. bind_spmf (spmf_of_set UNIV) (\<lambda>K. G V K))"
      by (rule bind_commute_spmf)
    also have "\<dots> = bind_spmf VV (\<lambda>V. bind_spmf
          (\<A>2 st (?hdr, map (wrapf ?h mt ?jk V) ls, aead_enc bk (?hdr, map (wrapf ?h mt ?jk V) ls) (if b then m0 else m1)))
          (\<lambda>out. map_spmf (\<lambda>K. D K ?h out) (spmf_of_set UNIV)))"
      unfolding G_def
      by (rule bind_spmf_cong[OF refl]) (subst bind_commute_spmf, simp add: map_spmf_conv_bind_spmf)
    finally show ?thesis
      by (simp only:) (intro spmf_bind_le_const guess \<epsilon>0)
  qed
  show ?thesis
    unfolding hyb_def pre_def
    by (simp add: bind_spmf_assoc split_def)
       (intro spmf_bind_le_const \<epsilon>0 inner[unfolded split_def, simplified])
qed

section \<open>Static secrecy with fresh randomness\<close>

text \<open>The secrecy experiment: the adversary's output is its guess.\<close>

definition fresh_game :: "bool \<Rightarrow> ('a, 'pk, 'seed, 'ctx, 'msg, 'st) stage1
    \<Rightarrow> ('st \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<times> 'body \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "fresh_game b \<A>1 \<A>2 = hyb (\<lambda>_. False) (\<lambda>_. False) b \<A>1 \<A>2 (\<lambda>K h out. out)"

definition fresh_adv :: "('a, 'pk, 'seed, 'ctx, 'msg, 'st) stage1
    \<Rightarrow> ('st \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<times> 'body \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "fresh_adv \<A>1 \<A>2 = \<bar>spmf (fresh_game True \<A>1 \<A>2) True - spmf (fresh_game False \<A>1 \<A>2) True\<bar>"

theorem fresh_secrecy_general:
  "\<bar>spmf (hyb (\<lambda>_. False) (\<lambda>_. False) True \<A>1 \<A>2 D) True - spmf (hyb (\<lambda>_. False) (\<lambda>_. False) False \<A>1 \<A>2 D) True\<bar>
     \<le> (\<Sum>i<length ls. step_adv i True \<A>1 \<A>2 D) + (\<Sum>i<length ls. step_adv i False \<A>1 \<A>2 D)
       + aead_adv (aead_red1 (Hp (length ls)) (Hp (length ls)) \<A>1) (aead_red2 \<A>2 D)"
proof -
  let ?n = "length ls"
  note hT = hybrid_over_leaves[of True \<A>1 \<A>2 D]
  note hF = hybrid_over_leaves[of False \<A>1 \<A>2 D]
  have "\<bar>spmf (hyb (Hp ?n) (Hp ?n) True \<A>1 \<A>2 D) True - spmf (hyb (Hp ?n) (Hp ?n) False \<A>1 \<A>2 D) True\<bar>
      = aead_adv (aead_red1 (Hp ?n) (Hp ?n) \<A>1) (aead_red2 \<A>2 D)"
    by (simp add: aead_adv_def aead_hop[symmetric])
  with hT hF show ?thesis by linarith
qed

text \<open>Static secrecy, fresh randomness: for every opened set that does not satisfy the formula,
  the advantage is at most, for each leaf and each challenge bit, one IND-CPA advantage and one
  one-time mask advantage, plus one one-time body advantage. (At opened leaves the two games of
  a step coincide, so those terms are advantages of reductions whose two worlds are equal.)\<close>

theorem fresh_secrecy:
  "fresh_adv \<A>1 \<A>2
     \<le> (\<Sum>i<length ls. step_adv i True \<A>1 \<A>2 (\<lambda>K h out. out)) + (\<Sum>i<length ls. step_adv i False \<A>1 \<A>2 (\<lambda>K h out. out))
       + aead_adv (aead_red1 (Hp (length ls)) (Hp (length ls)) \<A>1) (aead_red2 \<A>2 (\<lambda>K h out. out))"
  unfolding fresh_adv_def fresh_game_def by (rule fresh_secrecy_general)

text \<open>The message key stays unpredictable: a test that a uniform key passes with probability at
  most \<open>\<epsilon>\<close> for every output is passed in the experiment with probability at most \<open>\<epsilon>\<close> plus the
  hybrid terms. This is where privacy of the sharing is used.\<close>

theorem fresh_key_hidden:
  assumes "\<And>h out. spmf (map_spmf (\<lambda>K. D K h out) (spmf_of_set UNIV)) True \<le> \<epsilon>"
  shows "spmf (hyb (\<lambda>_. False) (\<lambda>_. False) b \<A>1 \<A>2 D) True \<le> (\<Sum>i<length ls. step_adv i b \<A>1 \<A>2 D) + \<epsilon>"
  using hybrid_over_leaves[of b \<A>1 \<A>2 D] last_hybrid_key_free[where D=D and \<epsilon>=\<epsilon> and b=b, OF assms, of \<A>1 \<A>2]
  by linarith

end

end
