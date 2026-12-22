theory Mixer_CCA
  imports Recipient_CCA
begin

text \<open>
  One mixer of a cascade (pqtr-sched, src/mint.rs, \<open>Mixer::peel\<close>, \<open>Cascade::hide\<close>). An item is a
  KEM ciphertext c to the mixer's key and a body under the key derived from the shared secret
  and c, with fixed associated data: the recipient construction with x = c. The mixer opens
  every item of one batch with its key, drops repeats, sorts, and erases the key. The batch is
  whatever the previous party hands it.

  The game: two honest items hold two payloads, in one order or the other. The adversary sees
  both items, chooses the batch, and gets the set of opened results of the whole batch (the
  sorted list without repeats that the code outputs is a function of that set; the set here
  also holds the failures, which the code drops). A batch with exactly one of the two honest
  items ends the game: a mixer cannot hide whose item it is given alone, and the module text
  says so (buyers whose keys are missing discard the list).

  Theorem \<open>mixer_unlinkable\<close>: the adversary's advantage in telling the order is at most two
  advantages in the recipient game of theory Recipient_CCA plus four times the probability of
  a decapsulation failure. The adversaries constructed ask all decryptions in one round after
  the challenge, as the one batch does.

  Not in the model: the buyer's coins for the layers are fresh here, where \<open>Cascade::hide\<close>
  expands them from 32 bytes with SHAKE256.
\<close>

section \<open>A list of queries\<close>

primrec qall :: "'q list \<Rightarrow> ('r list, 'q, 'r) gpv" where
  "qall [] = Done []"
| "qall (q # qs) = Pause q (\<lambda>r. bind_gpv (qall qs) (\<lambda>rs. Done (r # rs)))"

lemma exec_qall: "exec_gpv (detO f) (qall qs) s = return_spmf (map f qs, s)"
  by (induction qs) (simp_all add: detO_def exec_gpv_bind)

lemma answers_the:
  "\<forall>q\<in>set qs. q \<noteq> ch \<Longrightarrow> map the (map (\<lambda>q. if q = ch then None else Some (f q)) qs) = map f qs"
  by (induction qs) auto

lemma or_bound:
  "spmf (bind_spmf p (\<lambda>x. bind_spmf q (\<lambda>y. return_spmf (P x \<or> Q y)))) True
     \<le> spmf (bind_spmf p (\<lambda>x. return_spmf (P x))) True + spmf (bind_spmf q (\<lambda>y. return_spmf (Q y))) True"
proof -
  have A: "spmf (bind_spmf p (\<lambda>x. bind_spmf q (\<lambda>y. return_spmf (P x \<or> Q y)))) True
      \<le> spmf (bind_spmf p (\<lambda>x. return_spmf (P x))) True + spmf (bind_spmf p (\<lambda>x. bind_spmf q (\<lambda>y. return_spmf (Q y)))) True"
  proof (rule spmf_bind_le_add)
    fix x
    show "spmf (bind_spmf q (\<lambda>y. return_spmf (P x \<or> Q y))) True
        \<le> spmf (return_spmf (P x)) True + spmf (bind_spmf q (\<lambda>y. return_spmf (Q y))) True"
    proof (cases "P x")
      case True
      have a: "spmf (bind_spmf q (\<lambda>y. return_spmf (P x \<or> Q y))) True \<le> 1" by (rule pmf_le_1)
      have b: "0 \<le> spmf (bind_spmf q (\<lambda>y. return_spmf (Q y))) True" by simp
      have c: "spmf (return_spmf (P x)) True = 1" using True by simp
      show ?thesis unfolding c using a b by linarith
    next
      case False
      then show ?thesis by simp
    qed
  qed
  have B: "spmf (bind_spmf p (\<lambda>x. bind_spmf q (\<lambda>y. return_spmf (Q y)))) True \<le> spmf (bind_spmf q (\<lambda>y. return_spmf (Q y))) True"
    by (rule spmf_bind_le_const) simp_all
  from A B show ?thesis by linarith
qed

lemma swap_if:
  "bind_spmf p (\<lambda>a. if v then bind_spmf q (\<lambda>b. F a b) else return_pmf None)
   = bind_spmf q (\<lambda>b. if v then bind_spmf p (\<lambda>a. F a b) else return_pmf None)"
proof (cases v)
  case True
  then show ?thesis by simp (rule bind_commute_spmf)
next
  case False
  then show ?thesis by simp
qed

lemma push_if:
  "bind_spmf q (\<lambda>b. if v then F b else return_pmf None) = (if v then bind_spmf q F else return_pmf None)"
  by simp

section \<open>The mixer\<close>

locale mixer =
  recipient_cca seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen combine aead_enc bk_gen valid_msgs aead_dec
  for seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and combine :: "'x::finite \<Rightarrow> 'k \<Rightarrow> 'bk::finite"
    and aead_enc :: "'bk \<Rightarrow> 'aad \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and aead_dec :: "'bk \<Rightarrow> 'aad \<Rightarrow> 'body \<Rightarrow> 'res"
  +
  fixes xc :: "'kc \<Rightarrow> 'x"
    and la :: "'aad"
    and some :: "'msg \<Rightarrow> 'res"
  assumes dec_enc: "aead_dec bk a (aead_enc bk a m) = some m"
begin

definition item :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'msg \<Rightarrow> 'kc \<times> 'body" where
  "item pk r m = (fst (encaps_det pk r), aead_enc (combine (xc (fst (encaps_det pk r))) (snd (encaps_det pk r))) la m)"

text \<open>The recipient query that opening an item is.\<close>

definition toq :: "'kc \<times> 'body \<Rightarrow> 'x \<times> 'aad \<times> 'kc \<times> 'body" where
  "toq it = (xc (fst it), la, fst it, snd it)"

lemma toq_inj: "toq a = toq b \<longleftrightarrow> a = b"
  by (cases a, cases b) (auto simp add: toq_def)

text \<open>What the mixer puts out for the batch B. With \<open>hw\<close> the results of the two honest items
  are written in as the two payloads; that is a game of the proof.\<close>

definition outs :: "bool \<Rightarrow> 'sk \<Rightarrow> 'msg \<Rightarrow> 'msg \<Rightarrow> 'kc \<times> 'body \<Rightarrow> 'kc \<times> 'body \<Rightarrow> ('kc \<times> 'body) list \<Rightarrow> 'res set" where
  "outs hw sk m0 m1 h0 h1 B = (if hw
     then (if h0 \<in> set B then {some m0, some m1} else {}) \<union> (\<lambda>it. dec sk (toq it)) ` (set B - {h0, h1})
     else (\<lambda>it. dec sk (toq it)) ` set B)"

definition mtail where
  "mtail hw \<A>2 \<A>3 sk m0 m1 st h0 h1 = bind_spmf (\<A>2 st h0 h1) (\<lambda>z.
     if (h0 \<in> set (fst z)) = (h1 \<in> set (fst z)) then \<A>3 (snd z) (outs hw sk m0 m1 h0 h1 (fst z)) else return_pmf None)"

text \<open>Item 0 holds the first payload iff i, item 1 holds the second iff j.\<close>

definition mg where
  "mg hw i j \<A>1 \<A>2 \<A>3 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y. bind_spmf coin_gen (\<lambda>r0.
     if valid_msgs (fst (fst y)) (snd (fst y)) then
       bind_spmf coin_gen (\<lambda>r1.
         mtail hw \<A>2 \<A>3 (K.kem_sk \<sigma>) (fst (fst y)) (snd (fst y)) (snd y)
           (item (K.kem_pk \<sigma>) r0 (if i then fst (fst y) else snd (fst y)))
           (item (K.kem_pk \<sigma>) r1 (if j then snd (fst y) else fst (fst y))))
     else return_pmf None)))"

text \<open>The game: the mixer's key from a fresh seed; stage 1 names two payloads; two items with
  fresh coins hold them in the order given by b; stage 2 chooses the batch; stage 3 sees what
  the mixer puts out.\<close>

definition mix_game where "mix_game b \<A>1 \<A>2 \<A>3 = mg False b b \<A>1 \<A>2 \<A>3"

definition mix_adv where
  "mix_adv \<A>1 \<A>2 \<A>3 = \<bar>spmf (mix_game True \<A>1 \<A>2 \<A>3) True - spmf (mix_game False \<A>1 \<A>2 \<A>3) True\<bar>"

subsection \<open>The honest items open to their payloads\<close>

lemma dec_item: "\<not> K.fails \<sigma> r \<Longrightarrow> dec (K.kem_sk \<sigma>) (toq (item (K.kem_pk \<sigma>) r m)) = some m"
  by (simp add: dec_def toq_def item_def K.fails_def split_def dec_enc)

lemma outs_hw:
  assumes f: "\<not> K.fails \<sigma> r0" "\<not> K.fails \<sigma> r1"
    and g: "(item (K.kem_pk \<sigma>) r0 (if b then m0 else m1) \<in> set B) = (item (K.kem_pk \<sigma>) r1 (if b then m1 else m0) \<in> set B)"
  shows "outs False (K.kem_sk \<sigma>) m0 m1 (item (K.kem_pk \<sigma>) r0 (if b then m0 else m1)) (item (K.kem_pk \<sigma>) r1 (if b then m1 else m0)) B
       = outs True (K.kem_sk \<sigma>) m0 m1 (item (K.kem_pk \<sigma>) r0 (if b then m0 else m1)) (item (K.kem_pk \<sigma>) r1 (if b then m1 else m0)) B"
proof -
  let ?h0 = "item (K.kem_pk \<sigma>) r0 (if b then m0 else m1)" and ?h1 = "item (K.kem_pk \<sigma>) r1 (if b then m1 else m0)"
  let ?D = "\<lambda>it. dec (K.kem_sk \<sigma>) (toq it)"
  have d0: "?D ?h0 = some (if b then m0 else m1)" by (rule dec_item[OF f(1)])
  have d1: "?D ?h1 = some (if b then m1 else m0)" by (rule dec_item[OF f(2)])
  have s: "{?D ?h0, ?D ?h1} = {some m0, some m1}" unfolding d0 d1 by auto
  have "?D ` set B = (if ?h0 \<in> set B then {?D ?h0, ?D ?h1} else {}) \<union> ?D ` (set B - {?h0, ?h1})"
    using g by auto
  then show ?thesis unfolding outs_def s by simp
qed

lemma hw_hop:
  "\<bar>spmf (mg False b b \<A>1 \<A>2 \<A>3) True - spmf (mg True b b \<A>1 \<A>2 \<A>3) True\<bar> \<le> 2 * K.fail_prob"
proof -
  have one: "\<bar>spmf X True - spmf Y True\<bar> \<le> 1" for X Y :: "bool spmf"
    using pmf_le_1[of X "Some True"] pmf_le_1[of Y "Some True"] pmf_nonneg[of X "Some True"] pmf_nonneg[of Y "Some True"]
    by linarith
  have "\<bar>spmf (mg False b b \<A>1 \<A>2 \<A>3) True - spmf (mg True b b \<A>1 \<A>2 \<A>3) True\<bar>
      \<le> spmf (bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y. bind_spmf coin_gen (\<lambda>r0.
           bind_spmf coin_gen (\<lambda>r1. return_spmf (K.fails \<sigma> r0 \<or> K.fails \<sigma> r1)))))) True"
    unfolding mg_def
  proof (rule abs_bind_le, rule abs_bind_le, rule abs_bind_le)
    fix \<sigma> y r0
    show "\<bar>spmf (if valid_msgs (fst (fst y)) (snd (fst y)) then
             bind_spmf coin_gen (\<lambda>r1. mtail False \<A>2 \<A>3 (K.kem_sk \<sigma>) (fst (fst y)) (snd (fst y)) (snd y)
               (item (K.kem_pk \<sigma>) r0 (if b then fst (fst y) else snd (fst y)))
               (item (K.kem_pk \<sigma>) r1 (if b then snd (fst y) else fst (fst y))))
           else return_pmf None) True
        - spmf (if valid_msgs (fst (fst y)) (snd (fst y)) then
             bind_spmf coin_gen (\<lambda>r1. mtail True \<A>2 \<A>3 (K.kem_sk \<sigma>) (fst (fst y)) (snd (fst y)) (snd y)
               (item (K.kem_pk \<sigma>) r0 (if b then fst (fst y) else snd (fst y)))
               (item (K.kem_pk \<sigma>) r1 (if b then snd (fst y) else fst (fst y))))
           else return_pmf None) True\<bar>
        \<le> spmf (bind_spmf coin_gen (\<lambda>r1. return_spmf (K.fails \<sigma> r0 \<or> K.fails \<sigma> r1))) True"
    proof (cases "valid_msgs (fst (fst y)) (snd (fst y))")
      case False
      then show ?thesis by simp
    next
      case True
      have "\<bar>spmf (bind_spmf coin_gen (\<lambda>r1. mtail False \<A>2 \<A>3 (K.kem_sk \<sigma>) (fst (fst y)) (snd (fst y)) (snd y)
               (item (K.kem_pk \<sigma>) r0 (if b then fst (fst y) else snd (fst y)))
               (item (K.kem_pk \<sigma>) r1 (if b then snd (fst y) else fst (fst y))))) True
        - spmf (bind_spmf coin_gen (\<lambda>r1. mtail True \<A>2 \<A>3 (K.kem_sk \<sigma>) (fst (fst y)) (snd (fst y)) (snd y)
               (item (K.kem_pk \<sigma>) r0 (if b then fst (fst y) else snd (fst y)))
               (item (K.kem_pk \<sigma>) r1 (if b then snd (fst y) else fst (fst y))))) True\<bar>
        \<le> spmf (bind_spmf coin_gen (\<lambda>r1. return_spmf (K.fails \<sigma> r0 \<or> K.fails \<sigma> r1))) True"
      proof (rule abs_bind_le)
        fix r1
        show "\<bar>spmf (mtail False \<A>2 \<A>3 (K.kem_sk \<sigma>) (fst (fst y)) (snd (fst y)) (snd y)
               (item (K.kem_pk \<sigma>) r0 (if b then fst (fst y) else snd (fst y)))
               (item (K.kem_pk \<sigma>) r1 (if b then snd (fst y) else fst (fst y)))) True
          - spmf (mtail True \<A>2 \<A>3 (K.kem_sk \<sigma>) (fst (fst y)) (snd (fst y)) (snd y)
               (item (K.kem_pk \<sigma>) r0 (if b then fst (fst y) else snd (fst y)))
               (item (K.kem_pk \<sigma>) r1 (if b then snd (fst y) else fst (fst y)))) True\<bar>
          \<le> spmf (return_spmf (K.fails \<sigma> r0 \<or> K.fails \<sigma> r1)) True"
        proof (cases "K.fails \<sigma> r0 \<or> K.fails \<sigma> r1")
          case True
          then show ?thesis using one by simp
        next
          case False
          then have f: "\<not> K.fails \<sigma> r0" "\<not> K.fails \<sigma> r1" by simp_all
          have "mtail False \<A>2 \<A>3 (K.kem_sk \<sigma>) (fst (fst y)) (snd (fst y)) (snd y)
               (item (K.kem_pk \<sigma>) r0 (if b then fst (fst y) else snd (fst y)))
               (item (K.kem_pk \<sigma>) r1 (if b then snd (fst y) else fst (fst y)))
             = mtail True \<A>2 \<A>3 (K.kem_sk \<sigma>) (fst (fst y)) (snd (fst y)) (snd y)
               (item (K.kem_pk \<sigma>) r0 (if b then fst (fst y) else snd (fst y)))
               (item (K.kem_pk \<sigma>) r1 (if b then snd (fst y) else fst (fst y)))"
            unfolding mtail_def
            by (rule bind_spmf_cong[OF refl]) (simp add: outs_hw[OF f])
          then show ?thesis using False by simp
        qed
      qed
      then show ?thesis using True by simp
    qed
  qed
  also have "\<dots> \<le> 2 * K.fail_prob"
  proof -
    have "spmf (bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y. bind_spmf coin_gen (\<lambda>r0.
           bind_spmf coin_gen (\<lambda>r1. return_spmf (K.fails \<sigma> r0 \<or> K.fails \<sigma> r1)))))) True
        \<le> spmf (bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf coin_gen (\<lambda>r. return_spmf (K.fails \<sigma> r)))) True
          + spmf (bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf coin_gen (\<lambda>r. return_spmf (K.fails \<sigma> r)))) True"
    proof (rule spmf_bind_le_add)
      fix \<sigma>
      have "spmf (bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y. bind_spmf coin_gen (\<lambda>r0.
           bind_spmf coin_gen (\<lambda>r1. return_spmf (K.fails \<sigma> r0 \<or> K.fails \<sigma> r1))))) True
          \<le> spmf (bind_spmf coin_gen (\<lambda>r0. bind_spmf coin_gen (\<lambda>r1. return_spmf (K.fails \<sigma> r0 \<or> K.fails \<sigma> r1)))) True"
        by (rule spmf_bind_le_const) simp_all
      also have "\<dots> \<le> spmf (bind_spmf coin_gen (\<lambda>r. return_spmf (K.fails \<sigma> r))) True
          + spmf (bind_spmf coin_gen (\<lambda>r. return_spmf (K.fails \<sigma> r))) True"
        by (rule or_bound)
      finally show "spmf (bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y. bind_spmf coin_gen (\<lambda>r0.
           bind_spmf coin_gen (\<lambda>r1. return_spmf (K.fails \<sigma> r0 \<or> K.fails \<sigma> r1))))) True
          \<le> spmf (bind_spmf coin_gen (\<lambda>r. return_spmf (K.fails \<sigma> r))) True
          + spmf (bind_spmf coin_gen (\<lambda>r. return_spmf (K.fails \<sigma> r))) True" .
    qed
    then show ?thesis by (simp add: K.fail_prob_def)
  qed
  finally show ?thesis .
qed

subsection \<open>The reductions to the recipient game\<close>

text \<open>The challenge is one honest item; the reduction makes the other, which holds the second
  payload in both steps, and asks the oracle for every item of the batch that is neither.\<close>

definition mA1 where "mA1 \<A>1 pk = lift_spmf (map_spmf (Pair pk) (\<A>1 pk))"

definition mA2 where
  "mA2 s c = return_spmf ((xc c, la, fst (fst (snd s)), snd (fst (snd s))), (c, s))"

definition mA3 where
  "mA3 first \<A>2 \<A>3 s body = bind_gpv (lift_spmf coin_gen) (\<lambda>r.
     bind_gpv (lift_spmf (\<A>2 (snd (snd (snd s)))
         (if first then (fst s, body) else item (fst (snd s)) r (snd (fst (snd (snd s)))))
         (if first then item (fst (snd s)) r (snd (fst (snd (snd s)))) else (fst s, body)))) (\<lambda>z.
       if ((if first then (fst s, body) else item (fst (snd s)) r (snd (fst (snd (snd s))))) \<in> set (fst z))
          = ((if first then item (fst (snd s)) r (snd (fst (snd (snd s)))) else (fst s, body)) \<in> set (fst z)) then
         bind_gpv (qall (map toq (filter (\<lambda>it. it \<noteq> (if first then (fst s, body) else item (fst (snd s)) r (snd (fst (snd (snd s)))))
              \<and> it \<noteq> (if first then item (fst (snd s)) r (snd (fst (snd (snd s)))) else (fst s, body))) (fst z)))) (\<lambda>rs.
           lift_spmf (\<A>3 (snd z)
             ((if (if first then (fst s, body) else item (fst (snd s)) r (snd (fst (snd (snd s))))) \<in> set (fst z)
               then {some (fst (fst (snd (snd s)))), some (snd (fst (snd (snd s))))} else {})
              \<union> set (map the rs))))
       else Fail))"

lemma ch_toq: "(xc c, la, c, body) = toq (c, body)"
  by (simp add: toq_def)

lemma if_neg: "(if \<not> b then x else y) = (if b then y else x)"
  by simp

lemma run_branch:
  "map_spmf fst (exec_gpv (detO f) (if cnd then bind_gpv (qall qs) (\<lambda>rs. lift_spmf (g rs)) else Fail) u)
   = (if cnd then g (map f qs) else return_pmf None)"
  by (simp add: exec_gpv_bind exec_qall map_spmf_conv_bind_spmf bind_spmf_assoc)

lemma ansT:
  "set (map the (map (\<lambda>q. if q = toq ch then None else Some (dec sk q)) (map toq (filter (\<lambda>it. it \<noteq> ch \<and> it \<noteq> ho) B))))
   = (\<lambda>it. dec sk (toq it)) ` (set B - {ch, ho})"
proof -
  have m: "map the (map (\<lambda>q. if q = toq ch then None else Some (dec sk q)) (map toq (filter (\<lambda>it. it \<noteq> ch \<and> it \<noteq> ho) B)))
      = map (dec sk) (map toq (filter (\<lambda>it. it \<noteq> ch \<and> it \<noteq> ho) B))"
    by (rule answers_the) (auto simp add: toq_inj)
  show ?thesis unfolding m by auto
qed

lemma ansF:
  "set (map the (map (\<lambda>q. if q = toq ch then None else Some (dec sk q)) (map toq (filter (\<lambda>it. it \<noteq> ho \<and> it \<noteq> ch) B))))
   = (\<lambda>it. dec sk (toq it)) ` (set B - {ho, ch})"
proof -
  have m: "map the (map (\<lambda>q. if q = toq ch then None else Some (dec sk q)) (map toq (filter (\<lambda>it. it \<noteq> ho \<and> it \<noteq> ch) B)))
      = map (dec sk) (map toq (filter (\<lambda>it. it \<noteq> ho \<and> it \<noteq> ch) B))"
    by (rule answers_the) (auto simp add: toq_inj)
  show ?thesis unfolding m by auto
qed

lemma exec_mA3:
  "map_spmf fst (exec_gpv (detO (\<lambda>q. if q = toq (c, body) then None else Some (dec sk q)))
       (mA3 first \<A>2 \<A>3 (c, pk, y) body) ())
   = bind_spmf coin_gen (\<lambda>r. mtail True \<A>2 \<A>3 sk (fst (fst y)) (snd (fst y)) (snd y)
       (if first then (c, body) else item pk r (snd (fst y))) (if first then item pk r (snd (fst y)) else (c, body)))"
proof (cases first)
  case True
  show ?thesis
    unfolding mA3_def mtail_def outs_def exec_gpv_bind_lift_spmf map_bind_spmf o_def
    apply (simp only: True if_True fst_conv snd_conv)
    apply (intro bind_spmf_cong refl)
    apply (simp only: run_branch ansT)
    done
next
  case False
  show ?thesis
    unfolding mA3_def mtail_def outs_def exec_gpv_bind_lift_spmf map_bind_spmf o_def
    apply (simp only: False if_False if_True fst_conv snd_conv)
    apply (intro bind_spmf_cong refl)
    apply (simp only: run_branch ansF)
    done
qed

lemma red_first: "rcca_game i (mA1 \<A>1) mA2 (mA3 True \<A>2 \<A>3) = mg True i True \<A>1 \<A>2 \<A>3"
  unfolding rcca_game_def pre_def fin0_def mA1_def mA2_def mg_def
  by (simp add: bind_map_spmf map_spmf_conv_bind_spmf[symmetric] spmf.map_comp o_def bind_spmf_assoc split_def
      ch_toq exec_mA3 item_def cong: if_cong)

lemma red_second: "rcca_game (\<not> j) (mA1 \<A>1) mA2 (mA3 False \<A>2 \<A>3) = mg True False j \<A>1 \<A>2 \<A>3"
proof -
  have "rcca_game (\<not> j) (mA1 \<A>1) mA2 (mA3 False \<A>2 \<A>3)
      = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<A>1 (K.kem_pk \<sigma>)) (\<lambda>y. bind_spmf coin_gen (\<lambda>r1.
          if valid_msgs (fst (fst y)) (snd (fst y)) then
            bind_spmf coin_gen (\<lambda>r0.
              mtail True \<A>2 \<A>3 (K.kem_sk \<sigma>) (fst (fst y)) (snd (fst y)) (snd y)
                (item (K.kem_pk \<sigma>) r0 (snd (fst y)))
                (item (K.kem_pk \<sigma>) r1 (if j then snd (fst y) else fst (fst y))))
          else return_pmf None)))"
    unfolding rcca_game_def pre_def fin0_def mA1_def mA2_def
    by (simp add: bind_map_spmf map_spmf_conv_bind_spmf[symmetric] spmf.map_comp o_def bind_spmf_assoc split_def
        ch_toq exec_mA3 item_def if_neg cong: if_cong)
  also have "\<dots> = mg True False j \<A>1 \<A>2 \<A>3"
    unfolding mg_def if_False
    by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule swap_if)
  finally show ?thesis .
qed

subsection \<open>The theorem\<close>

theorem mixer_unlinkable:
  "mix_adv \<A>1 \<A>2 \<A>3 \<le> 4 * K.fail_prob
     + rcca_adv (mA1 \<A>1) mA2 (mA3 True \<A>2 \<A>3) + rcca_adv (mA1 \<A>1) mA2 (mA3 False \<A>2 \<A>3)"
proof -
  note hT = hw_hop[of True \<A>1 \<A>2 \<A>3] and hF = hw_hop[of False \<A>1 \<A>2 \<A>3]
  have s1: "rcca_adv (mA1 \<A>1) mA2 (mA3 True \<A>2 \<A>3)
      = \<bar>spmf (mg True True True \<A>1 \<A>2 \<A>3) True - spmf (mg True False True \<A>1 \<A>2 \<A>3) True\<bar>"
    by (simp add: rcca_adv_def red_first)
  have s2: "rcca_adv (mA1 \<A>1) mA2 (mA3 False \<A>2 \<A>3)
      = \<bar>spmf (mg True False False \<A>1 \<A>2 \<A>3) True - spmf (mg True False True \<A>1 \<A>2 \<A>3) True\<bar>"
    using red_second[of False \<A>1 \<A>2 \<A>3] red_second[of True \<A>1 \<A>2 \<A>3] by (simp add: rcca_adv_def)
  show ?thesis unfolding mix_adv_def mix_game_def s1 s2 using hT hF by linarith
qed

text \<open>With theorem \<open>recipient_cca_secrecy\<close>: unlinkability of one honest mixer from IND-CCA of the
  KEM, the key derivation as a pseudorandom function and one-time IND-CCA of the body.\<close>

corollary mixer_unlinkable_cca:
  "mix_adv \<A>1 \<A>2 \<A>3 \<le> 8 * K.fail_prob
     + K.cca_adv (kB1 (mA1 \<A>1)) (kB2 True mA2 (mA3 True \<A>2 \<A>3)) + K.cca_adv (kB1 (mA1 \<A>1)) (kB2 False mA2 (mA3 True \<A>2 \<A>3))
     + prf_adv (pD True (mA1 \<A>1) mA2 (mA3 True \<A>2 \<A>3)) + prf_adv (pD False (mA1 \<A>1) mA2 (mA3 True \<A>2 \<A>3))
     + dem_adv (dE1 (mA1 \<A>1) mA2) (dE2 (mA3 True \<A>2 \<A>3))
     + K.cca_adv (kB1 (mA1 \<A>1)) (kB2 True mA2 (mA3 False \<A>2 \<A>3)) + K.cca_adv (kB1 (mA1 \<A>1)) (kB2 False mA2 (mA3 False \<A>2 \<A>3))
     + prf_adv (pD True (mA1 \<A>1) mA2 (mA3 False \<A>2 \<A>3)) + prf_adv (pD False (mA1 \<A>1) mA2 (mA3 False \<A>2 \<A>3))
     + dem_adv (dE1 (mA1 \<A>1) mA2) (dE2 (mA3 False \<A>2 \<A>3))"
  using mixer_unlinkable[of \<A>1 \<A>2 \<A>3]
    recipient_cca_secrecy[of "mA1 \<A>1" mA2 "mA3 True \<A>2 \<A>3"]
    recipient_cca_secrecy[of "mA1 \<A>1" mA2 "mA3 False \<A>2 \<A>3"]
  by linarith

end

end
