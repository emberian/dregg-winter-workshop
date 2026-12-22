theory Route_M_Tags
  imports Route_M_CCA
begin

text \<open>
  Several aggregate tags. One roster releases sums for T tags, one after another, each tag with
  its own keys (fresh seeds here; theory Route_M_Code has one tag with the keys from the
  members' trees). The adversary sees every key of every tag at the start. For tag 0, then tag
  1, and so on, it chooses that tag's honest orders (two vector families), sees them sealed,
  chooses that tag's batch and sees every honest member's sum, and it carries its state from
  tag to tag: what it learned from one tag's sums shapes the next tag's orders and batch. One
  hidden bit selects the vector family in every tag. As in \<open>rm_game\<close> the game outputs False
  when the two families of a tag do not have equal sums over the honest orders in that tag's
  batch.

  \<open>route_m_tags\<close>: the advantage is at most the sum over the tags of the single-tag advantage
  of an explicit reduction, hence (\<open>route_m_tags_ind_cca\<close>) T times the terms of
  \<open>route_m_ind_cca\<close>. The reduction for tag k draws the keys of the other tags itself, plays the
  tags before k with the first family and the tags after k with the second.

  Limits. The tags are played in order; an adversary that interleaves two tags (sees the
  orders of one before it fixes the batch of another) is not covered. The roster, the
  threshold, the corrupted set and the number of honest orders are the same for every tag.
\<close>

context route_m
begin

lemma w_coin: "weight_spmf (sampf (\<lambda>_. coin_gen) xs) = 1"
  by (rule lossless_weight_spmfD, rule lossless_sampf) (simp add: ll_coin)

lemma w_ord: "weight_spmf (iid k (order_rand d :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) spmf)) = 1"
  by (rule lossless_weight_spmfD) (auto intro!: lossless_iid simp add: order_rand_def pair_spmf_alt_def)

text \<open>One tag from the point where its honest seeds exist, with any result type: \<open>d\<close> is the
  result when the adversary's vectors fail the condition.\<close>

definition gbody where
  "gbody b \<sigma> P1 A2 A3 d = do {
     (ch, s1) \<leftarrow> (P1 :: _ spmf);
     cH \<leftarrow> sampf (\<lambda>_. coin_gen) hp;
     cC \<leftarrow> sampf (\<lambda>_. coin_gen) cp;
     \<omega>s \<leftarrow> iid N (order_rand (t - 1));
     let os = map (\<lambda>i. B.seal_order (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (encf ch \<sigma> cH cC i) (share (\<omega>s ! i))) [0..<N];
     (bt, s2) \<leftarrow> (A2 s1 os :: _ spmf);
     if valid ch os bt
     then A3 s2 (if B.accepts bt then Some (map (\<lambda>j. B.member_sum (decaps (K.kem_sk (\<sigma> j))) j bt) hm) else None)
     else return_spmf d
   }"

lemma rm_game_gbody:
  "rm_game b A1 A2 A3 = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. gbody b \<sigma> (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) A2 A3 False)"
  by (simp add: rm_game_def gbody_def fin_def Let_def split_def)

lemma gb_bind: "gbody b \<sigma> (bind_spmf p f) A2 A3 d = bind_spmf p (\<lambda>x. gbody b \<sigma> (f x) A2 A3 d)"
  by (simp add: gbody_def bind_spmf_assoc)

lemma gb_case:
  "gbody b \<sigma> (case r of None \<Rightarrow> p | Some s \<Rightarrow> q s) A2 A3 d
   = (case r of None \<Rightarrow> gbody b \<sigma> p A2 A3 d | Some s \<Rightarrow> gbody b \<sigma> (q s) A2 A3 d)"
  by (cases r) simp_all

end

locale route_m_tags =
  route_m pt n t seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen digest G C N
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and n t :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and digest :: "('h \<times> ('m::finite \<Rightarrow> 'f)) \<times> 'kc list \<Rightarrow> 'd"
    and G :: "'k \<Rightarrow> 'd \<times> nat \<Rightarrow> 'm \<Rightarrow> 'f"
    and C :: "nat set"
    and N :: nat
  +
  fixes T :: nat
    and A0 :: "(nat \<Rightarrow> nat \<Rightarrow> 'pk) \<Rightarrow> 's spmf"
    and A1 :: "nat \<Rightarrow> 's \<Rightarrow> (((nat \<Rightarrow> 'h) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'pk)) \<times> 's1) spmf"
    and A2 :: "nat \<Rightarrow> 's1 \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list
      \<Rightarrow> (('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<times> 's2) spmf"
    and A3 :: "nat \<Rightarrow> 's2 \<Rightarrow> ('m \<Rightarrow> 'f) list option \<Rightarrow> 's spmf"
    and Afin :: "'s \<Rightarrow> bool spmf"
begin

text \<open>Tag \<open>\<tau>\<close> played from state s with the vector family \<open>\<beta> \<tau>\<close> and the seeds \<open>\<sigma>s \<tau>\<close>: the next
  state, or None when the condition on the vectors fails. Then the tags of a list in order.\<close>

definition step :: "(nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'seed) \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 's option spmf" where
  "step \<beta> \<sigma>s \<tau> s = gbody (\<beta> \<tau>) (\<sigma>s \<tau>) (A1 \<tau> s) (A2 \<tau>) (\<lambda>s2 r. map_spmf Some (A3 \<tau> s2 r)) None"

primrec run :: "(nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'seed) \<Rightarrow> nat list \<Rightarrow> 's \<Rightarrow> 's option spmf" where
  "run \<beta> \<sigma>s [] s = return_spmf (Some s)"
| "run \<beta> \<sigma>s (\<tau> # \<tau>s) s = bind_spmf (step \<beta> \<sigma>s \<tau> s) (case_option (return_spmf None) (run \<beta> \<sigma>s \<tau>s))"

definition fino :: "'s option \<Rightarrow> bool spmf" where
  "fino r = (case r of None \<Rightarrow> return_spmf False | Some s \<Rightarrow> Afin s)"

definition mt_game :: "(nat \<Rightarrow> bool) \<Rightarrow> bool spmf" where
  "mt_game \<beta> = bind_spmf (sampf (\<lambda>_. sampf (\<lambda>_. seed_gen) hm) [0..<T]) (\<lambda>\<sigma>s.
     bind_spmf (A0 (\<lambda>\<tau> j. K.kem_pk (\<sigma>s \<tau> j))) (\<lambda>s0. bind_spmf (run \<beta> \<sigma>s [0..<T] s0) fino))"

definition mt_adv :: real where
  "mt_adv = \<bar>spmf (mt_game (\<lambda>_. True)) True - spmf (mt_game (\<lambda>_. False)) True\<bar>"

lemma run_append:
  "run \<beta> \<sigma>s (xs @ ys) s = bind_spmf (run \<beta> \<sigma>s xs s) (case_option (return_spmf None) (run \<beta> \<sigma>s ys))"
proof (induction xs arbitrary: s)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have e: "(\<lambda>r. bind_spmf (case r of None \<Rightarrow> return_spmf None | Some s' \<Rightarrow> run \<beta> \<sigma>s xs s') (case_option (return_spmf None) (run \<beta> \<sigma>s ys)))
      = case_option (return_spmf None) (run \<beta> \<sigma>s (xs @ ys))"
    by (rule ext) (simp add: Cons.IH split: option.split)
  show ?case by (simp only: append_Cons run.simps bind_spmf_assoc e)
qed

lemma run_cong:
  assumes "\<And>\<tau>. \<tau> \<in> set xs \<Longrightarrow> \<beta> \<tau> = \<beta>' \<tau> \<and> \<sigma>s \<tau> = \<sigma>s' \<tau>"
  shows "run \<beta> \<sigma>s xs = run \<beta>' \<sigma>s' xs"
  using assms
proof (induction xs)
  case Nil
  show ?case by (rule ext) simp
next
  case (Cons x xs)
  have a: "step \<beta> \<sigma>s x = step \<beta>' \<sigma>s' x" using Cons.prems[of x] by (intro ext) (simp add: step_def)
  have b: "run \<beta> \<sigma>s xs = run \<beta>' \<sigma>s' xs" by (rule Cons.IH) (simp add: Cons.prems)
  show ?case by (rule ext) (simp add: a b)
qed

lemma mt_game_cong:
  assumes "\<And>\<tau>. \<tau> < T \<Longrightarrow> \<beta> \<tau> = \<beta>' \<tau>"
  shows "mt_game \<beta> = mt_game \<beta>'"
proof -
  have "run \<beta> \<sigma>s [0..<T] = run \<beta>' \<sigma>s [0..<T]" for \<sigma>s by (rule run_cong) (simp add: assms)
  then show ?thesis by (simp add: mt_game_def)
qed

text \<open>The last tag of a prefix, finished with a continuation, is one \<open>gbody\<close>.\<close>

lemma step_fin:
  "bind_spmf (step \<beta> \<sigma>s k s) (case_option (return_spmf False) F)
   = gbody (\<beta> k) (\<sigma>s k) (A1 k s) (A2 k) (\<lambda>s2 rel. bind_spmf (A3 k s2 rel) F) False"
  unfolding step_def gbody_def
  by (auto simp add: bind_spmf_assoc split_def Let_def bind_map_spmf o_def intro!: bind_spmf_cong[OF refl])

section \<open>The reduction for tag k\<close>

definition tab :: "nat \<Rightarrow> (nat \<Rightarrow> 'pk) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'seed) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'pk" where
  "tab k pks \<sigma>s = (\<lambda>\<tau> j. if \<tau> = k then pks j else K.kem_pk (\<sigma>s \<tau> j))"

definition R1 where
  "R1 k \<beta> = (\<lambda>pks. bind_spmf (sampf (\<lambda>_. sampf (\<lambda>_. seed_gen) hm) [0..<T]) (\<lambda>\<sigma>s.
     bind_spmf (A0 (tab k pks \<sigma>s)) (\<lambda>s0. bind_spmf (run \<beta> \<sigma>s [0..<k] s0)
       (\<lambda>r. case r of None \<Rightarrow> return_spmf (undefined, (None, \<sigma>s))
          | Some s \<Rightarrow> bind_spmf (A1 k s) (\<lambda>x. return_spmf (fst x, (Some (snd x), \<sigma>s)))))))"

definition R2 where
  "R2 k = (\<lambda>st os. case fst st of None \<Rightarrow> return_spmf ([], (None, snd st))
     | Some s1 \<Rightarrow> bind_spmf (A2 k s1 os) (\<lambda>x. return_spmf (fst x, (Some (snd x), snd st))))"

definition R3 where
  "R3 k \<beta> = (\<lambda>st rel. case fst st of None \<Rightarrow> return_spmf False
     | Some s2 \<Rightarrow> bind_spmf (A3 k s2 rel) (\<lambda>s'. bind_spmf (run \<beta> (snd st) [Suc k..<T] s') fino))"

lemma gb_none: "gbody b \<sigma> (return_spmf (c, (None, y))) (R2 k) (R3 k \<beta>) False = return_spmf False"
  unfolding gbody_def R2_def R3_def
  by (simp add: Let_def bind_spmf_const w_coin w_ord cong: if_cong)

lemma gb_some:
  "bind_spmf (A1 k s) (\<lambda>x. gbody b \<sigma> (return_spmf (fst x, (Some (snd x), y))) (R2 k) (R3 k \<beta>) False)
   = gbody b \<sigma> (A1 k s) (A2 k) (\<lambda>s2 rel. bind_spmf (A3 k s2 rel) (\<lambda>s'. bind_spmf (run \<beta> y [Suc k..<T] s') fino)) False"
  unfolding gbody_def R2_def R3_def
  by (simp add: bind_spmf_assoc split_def Let_def cong: if_cong)

lemma mt_red:
  assumes k: "k < T"
  shows "mt_game (\<beta>(k := c)) = rm_game c (R1 k \<beta>) (R2 k) (R3 k \<beta>)"
proof -
  let ?F = "\<lambda>_ :: nat. sampf (\<lambda>_. seed_gen) hm"
  let ?mid = "\<lambda>\<sigma> \<sigma>s' r. case r of None \<Rightarrow> return_spmf False
     | Some s \<Rightarrow> gbody c \<sigma> (A1 k s) (A2 k) (\<lambda>s2 rel. bind_spmf (A3 k s2 rel) (\<lambda>s'. bind_spmf (run \<beta> \<sigma>s' [Suc k..<T] s') fino)) False"
  let ?R = "bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf ?F [0..<T]) (\<lambda>\<sigma>s'.
      bind_spmf (A0 (tab k (\<lambda>j. K.kem_pk (\<sigma> j)) \<sigma>s')) (\<lambda>s0. bind_spmf (run \<beta> \<sigma>s' [0..<k] s0) (?mid \<sigma> \<sigma>s'))))"
  have llF: "lossless_spmf (sampf (\<lambda>_. seed_gen) hm)" by (rule lossless_sampf) (simp add: ll_seed)
  have kin: "k \<in> set [0..<T]" using k by simp
  have upd: "sampf ?F [0..<T] = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. map_spmf (\<lambda>g. g(k := \<sigma>)) (sampf ?F [0..<T]))"
    using sampf_update[where f = ?F and j = k and xs = "[0..<T]"] llF kin by simp
  have split: "[0..<T] = [0..<k] @ k # [Suc k..<T]"
    using id_take_nth_drop[of k "[0..<T]"] k by simp
  have tabe: "(\<lambda>\<tau> j. K.kem_pk ((\<sigma>s'(k := \<sigma>)) \<tau> j)) = tab k (\<lambda>j. K.kem_pk (\<sigma> j)) \<sigma>s'" for \<sigma> \<sigma>s'
    by (intro ext) (simp add: tab_def)
  have inner: "bind_spmf (run (\<beta>(k := c)) (\<sigma>s'(k := \<sigma>)) [0..<T] s0) fino
      = bind_spmf (run \<beta> \<sigma>s' [0..<k] s0) (?mid \<sigma> \<sigma>s')" for \<sigma> \<sigma>s' s0
  proof -
    have p: "run (\<beta>(k := c)) (\<sigma>s'(k := \<sigma>)) [0..<k] = run \<beta> \<sigma>s' [0..<k]" by (rule run_cong) simp
    have q: "run (\<beta>(k := c)) (\<sigma>s'(k := \<sigma>)) [Suc k..<T] = run \<beta> \<sigma>s' [Suc k..<T]" by (rule run_cong) simp
    have st: "bind_spmf (step (\<beta>(k := c)) (\<sigma>s'(k := \<sigma>)) k s) (case_option (return_spmf False) F)
        = gbody c \<sigma> (A1 k s) (A2 k) (\<lambda>s2 rel. bind_spmf (A3 k s2 rel) F) False" for s F
      using step_fin[of "\<beta>(k := c)" "\<sigma>s'(k := \<sigma>)" k s F] by simp
    have co: "(\<lambda>r'. bind_spmf (case r' of None \<Rightarrow> return_spmf None | Some s' \<Rightarrow> run \<beta> \<sigma>s' [Suc k..<T] s') fino)
        = case_option (return_spmf False) (\<lambda>s'. bind_spmf (run \<beta> \<sigma>s' [Suc k..<T] s') fino)"
      by (rule ext) (simp add: fino_def split: option.split)
    have "bind_spmf (run (\<beta>(k := c)) (\<sigma>s'(k := \<sigma>)) [0..<T] s0) fino
        = bind_spmf (run \<beta> \<sigma>s' [0..<k] s0) (\<lambda>r. bind_spmf (case r of None \<Rightarrow> return_spmf None
            | Some s \<Rightarrow> bind_spmf (step (\<beta>(k := c)) (\<sigma>s'(k := \<sigma>)) k s) (case_option (return_spmf None) (run \<beta> \<sigma>s' [Suc k..<T]))) fino)"
      by (subst split) (simp only: run_append run.simps p q bind_spmf_assoc cong: option.case_cong)
    also have "\<dots> = bind_spmf (run \<beta> \<sigma>s' [0..<k] s0) (?mid \<sigma> \<sigma>s')"
    proof (rule bind_spmf_cong[OF refl])
      fix r
      show "bind_spmf (case r of None \<Rightarrow> return_spmf None
            | Some s \<Rightarrow> bind_spmf (step (\<beta>(k := c)) (\<sigma>s'(k := \<sigma>)) k s) (case_option (return_spmf None) (run \<beta> \<sigma>s' [Suc k..<T]))) fino
          = ?mid \<sigma> \<sigma>s' r"
      proof (cases r)
        case None
        then show ?thesis by (simp add: fino_def)
      next
        case (Some s)
        have "bind_spmf (bind_spmf (step (\<beta>(k := c)) (\<sigma>s'(k := \<sigma>)) k s) (case_option (return_spmf None) (run \<beta> \<sigma>s' [Suc k..<T]))) fino
            = bind_spmf (step (\<beta>(k := c)) (\<sigma>s'(k := \<sigma>)) k s)
                (case_option (return_spmf False) (\<lambda>s'. bind_spmf (run \<beta> \<sigma>s' [Suc k..<T] s') fino))"
          unfolding bind_spmf_assoc using co by simp
        then show ?thesis using Some by (simp add: st)
      qed
    qed
    finally show ?thesis .
  qed
  have "mt_game (\<beta>(k := c)) = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf ?F [0..<T]) (\<lambda>\<sigma>s'.
      bind_spmf (A0 (\<lambda>\<tau> j. K.kem_pk ((\<sigma>s'(k := \<sigma>)) \<tau> j)))
        (\<lambda>s0. bind_spmf (run (\<beta>(k := c)) (\<sigma>s'(k := \<sigma>)) [0..<T] s0) fino)))"
    unfolding mt_game_def by (subst upd) (simp add: bind_spmf_assoc bind_map_spmf o_def)
  then have L: "mt_game (\<beta>(k := c)) = ?R" by (simp only: tabe inner)
  have "rm_game c (R1 k \<beta>) (R2 k) (R3 k \<beta>)
      = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. gbody c \<sigma> (R1 k \<beta> (\<lambda>j. K.kem_pk (\<sigma> j))) (R2 k) (R3 k \<beta>) False)"
    by (rule rm_game_gbody)
  also have "\<dots> = ?R"
    by (simp only: R1_def gb_bind gb_case gb_none gb_some)
  finally show ?thesis using L by simp
qed

section \<open>The hybrid over the tags\<close>

definition bk :: "nat \<Rightarrow> nat \<Rightarrow> bool" where "bk k = (\<lambda>\<tau>. \<tau> < k)"

lemma bk_Suc: "bk (Suc k) = (bk k)(k := True)" by (auto simp add: bk_def fun_eq_iff)
lemma bk_self: "bk k = (bk k)(k := False)" by (auto simp add: bk_def fun_eq_iff)

lemma mt_chain:
  "m \<le> T \<Longrightarrow> \<bar>spmf (mt_game (bk m)) True - spmf (mt_game (bk 0)) True\<bar>
     \<le> (\<Sum>k<m. rm_adv (R1 k (bk k)) (R2 k) (R3 k (bk k)))"
proof (induction m)
  case 0
  show ?case by simp
next
  case (Suc m)
  then have m: "m < T" by simp
  have t: "mt_game (bk (Suc m)) = rm_game True (R1 m (bk m)) (R2 m) (R3 m (bk m))"
    using mt_red[OF m, of "bk m" True] by (simp only: bk_Suc[symmetric])
  have "mt_game ((bk m)(m := False)) = rm_game False (R1 m (bk m)) (R2 m) (R3 m (bk m))"
    by (rule mt_red[OF m])
  moreover have "mt_game ((bk m)(m := False)) = mt_game (bk m)"
    by (rule arg_cong[where f = mt_game]) (rule bk_self[symmetric])
  ultimately have f: "mt_game (bk m) = rm_game False (R1 m (bk m)) (R2 m) (R3 m (bk m))" by simp
  have IH: "\<bar>spmf (mt_game (bk m)) True - spmf (mt_game (bk 0)) True\<bar>
      \<le> (\<Sum>k<m. rm_adv (R1 k (bk k)) (R2 k) (R3 k (bk k)))"
    using Suc.IH m by simp
  have s: "\<bar>spmf (mt_game (bk (Suc m))) True - spmf (mt_game (bk m)) True\<bar>
      = rm_adv (R1 m (bk m)) (R2 m) (R3 m (bk m))"
    by (simp only: rm_adv_def t f)
  show ?case unfolding sum.lessThan_Suc using IH s by linarith
qed

text \<open>Sum-only secrecy over T tags from the single-tag statement, and from single-key IND-CCA.\<close>

theorem route_m_tags: "mt_adv \<le> (\<Sum>k<T. rm_adv (R1 k (bk k)) (R2 k) (R3 k (bk k)))"
proof -
  have a: "mt_game (\<lambda>_. True) = mt_game (bk T)" by (rule mt_game_cong) (simp add: bk_def)
  have b: "mt_game (\<lambda>_. False) = mt_game (bk 0)" by (rule mt_game_cong) (simp add: bk_def)
  show ?thesis unfolding mt_adv_def a b using mt_chain[of T] by simp
qed

theorem route_m_tags_ind_cca:
  "mt_adv \<le> (\<Sum>k<T. 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + (\<Sum>h<length hp. K.pcca_adv (E1 h (R1 k (bk k))) (E2 h (rB2 True (R2 k))) (E3 h (rB3 (R3 k (bk k)))))
     + (\<Sum>h<length hp. K.pcca_adv (E1 h (R1 k (bk k))) (E2 h (rB2 False (R2 k))) (E3 h (rB3 (R3 k (bk k)))))
     + prf_adv (rD1 True (R1 k (bk k))) (rD2 True (R2 k)) (rD3 (R3 k (bk k)))
     + prf_adv (rD1 False (R1 k (bk k))) (rD2 False (R2 k)) (rD3 (R3 k (bk k)))
     + cr_adv digest (rR3 True (R1 k (bk k)) (R2 k)) + cr_adv digest (rR3 False (R1 k (bk k)) (R2 k)))"
  by (rule order_trans[OF route_m_tags sum_mono]) (rule route_m_ind_cca)

end

end
