theory Route_M_Interleave
  imports Route_M_Tags "CryptHOL.GPV_Bisim"
begin

text \<open>
  Several aggregate tags whose events interleave. In theory Route_M_Tags the tags are played in
  order: a tag's orders, batch and sums come before the next tag's orders are chosen. Here the
  adversary is one program that asks two kinds of query in any order it likes, each for a tag of
  its choice: ``seal these honest orders for tag \<tau>'' (it names the header parts, the two vector
  families and the corrupted members' keys, and gets the sealed orders), and ``this is the batch
  of tag \<tau>'' (it gets every honest member's sum, or nothing if the batch rule refuses the
  batch). So it may see the sealed orders of every tag before it fixes any batch, or fix a
  batch of one tag after it has seen the sums of another. One hidden bit selects the vector
  family in every tag. Every tag has its own keys, all given to the adversary at the start.

  A tag is sealed once and its batch is fixed once, after the sealing; in the code a lane has
  one founding and one batch (\<open>Resolver::found_aggregate\<close>, \<open>Resolver::submit_batch\<close>). A query
  outside this order is answered with nothing and the adversary's guess no longer counts; so
  does a batch for which the two vector families do not have equal sums over the honest orders
  in it, as in \<open>rm_game\<close>.

  \<open>route_m_interleaved\<close>: the advantage is at most the sum over the tags of the single-tag
  advantage \<open>rm_adv\<close> of an explicit adversary, hence (\<open>route_m_interleaved_ind_cca\<close>) T times the
  terms of \<open>route_m_ind_cca\<close>. The adversary for tag k draws the keys of the other tags, answers
  their queries itself (the first family for the tags before k, the second for those after k),
  and passes tag k's two queries to its own game; between them it is the suspended program.

  Limits. The keys of different tags are fresh and independent, where the code takes them from
  one tree per member. The corrupted set is fixed before the keys and is the same for every
  tag.
\<close>

section \<open>Generic steps\<close>

text \<open>An oracle whose state is the image of another oracle's state.\<close>

lemma exec_gpv_map_state:
  assumes o: "\<And>s q. ob (f s) q = map_spmf (apsnd f) (oa s q)"
  shows "exec_gpv ob A (f s) = map_spmf (apsnd f) (exec_gpv oa A s)"
proof -
  have "rel_spmf (\<lambda>x y. apsnd f x = y) (exec_gpv oa A s) (exec_gpv ob A (f s))"
  proof (rule exec_gpv_oracle_bisim[where X = "\<lambda>s1 s2. s2 = f s1"])
    show "f s = f s" by (rule refl)
    show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s2' = f s1') (oa s1 x) (ob s2 x)" if "s2 = f s1" for s1 s2 x
      unfolding that o by (auto simp add: spmf_rel_map intro!: rel_spmf_reflI)
    show "apsnd f (x, s1') = (x, s2')" if "s2' = f s1'" for x s1' s2' using that by simp
  qed
  then have "rel_spmf (=) (map_spmf (apsnd f) (exec_gpv oa A s)) (exec_gpv ob A (f s))"
    by (simp add: spmf_rel_map)
  then show ?thesis by (simp add: spmf_rel_eq)
qed

lemma spmf_True_cong:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) True = spmf (g x) True"
  shows "spmf (bind_spmf p f) True = spmf (bind_spmf p g) True"
  unfolding spmf_bind by (rule Bochner_Integration.integral_cong_AE) (simp_all add: AE_measure_spmf_iff assms)

definition bkl :: "nat \<Rightarrow> nat \<Rightarrow> bool" where "bkl k = (\<lambda>\<tau>. \<tau> < k)"

lemma bkl_Suc: "bkl (Suc k) = (bkl k)(k := True)" by (auto simp add: bkl_def fun_eq_iff)
lemma bkl_self: "bkl k = (bkl k)(k := False)" by (auto simp add: bkl_def fun_eq_iff)

text \<open>A tag's two queries, the answers, and the state of a tag.\<close>

datatype ('c, 'o) tagq = Seal1 'c | Batch1 'o
datatype ('o, 'r) tagr = RSeal 'o | RBatch 'r | RNone
datatype ('c, 'o) tagph = Fresh | Sealed 'c 'o | Closed

section \<open>The game\<close>

context route_m
begin

text \<open>One tag as an oracle. The state is the tag's phase and a flag that stays False once the
  tag has seen a query out of order or a batch that fails the condition on the vectors. Sealing
  and the sums are those of \<open>rm_game\<close>.\<close>

fun o1 where
  "o1 b \<sigma> (Fresh, ok) (Seal1 ch) = do {
     cH \<leftarrow> sampf (\<lambda>_. coin_gen) hp;
     cC \<leftarrow> sampf (\<lambda>_. coin_gen) cp;
     \<omega>s \<leftarrow> iid N (order_rand (t - 1));
     let os = map (\<lambda>i. B.seal_order (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (encf ch \<sigma> cH cC i) (share (\<omega>s ! i))) [0..<N];
     return_spmf (RSeal os, (Sealed ch os, ok)) }"
| "o1 b \<sigma> (Sealed ch os, ok) (Batch1 bt) = (if valid ch os bt
     then return_spmf (RBatch (if B.accepts bt then Some (map (\<lambda>j. B.member_sum (decaps (K.kem_sk (\<sigma> j))) j bt) hm) else None), (Closed, ok))
     else return_spmf (RNone, (Closed, False)))"
| "o1 b \<sigma> (p, ok) q = return_spmf (RNone, (p, False))"

text \<open>T tags. A query is a tag and one of its two queries; tag \<tau> has the vector family \<open>\<beta> \<tau>\<close> and
  the seeds \<open>\<sigma>s \<tau>\<close>.\<close>

definition orcM where
  "orcM T \<beta> \<sigma>s st q = (if fst q < T
     then map_spmf (\<lambda>(r, s'). (r, st(fst q := s'))) (o1 (\<beta> (fst q)) (\<sigma>s (fst q)) (st (fst q)) (snd q))
     else return_spmf (RNone, st))"

definition il_game where
  "il_game T \<beta> A = bind_spmf (sampf (\<lambda>_. sampf (\<lambda>_. seed_gen) hm) [0..<T]) (\<lambda>\<sigma>s.
     map_spmf (\<lambda>(g, st). g \<and> (\<forall>\<tau><T. snd (st \<tau>)))
       (exec_gpv (orcM T \<beta> \<sigma>s) (A (\<lambda>\<tau> j. K.kem_pk (\<sigma>s \<tau> j))) (\<lambda>_. (Fresh, True))))"

definition il_adv where
  "il_adv T A = \<bar>spmf (il_game T (\<lambda>_. True) A) True - spmf (il_game T (\<lambda>_. False) A) True\<bar>"

lemma il_game_cong:
  assumes "\<And>\<tau>. \<tau> < T \<Longrightarrow> \<beta> \<tau> = \<beta>' \<tau>"
  shows "il_game T \<beta> A = il_game T \<beta>' A"
proof -
  have "orcM T \<beta> \<sigma>s = orcM T \<beta>' \<sigma>s" for \<sigma>s by (auto simp add: orcM_def fun_eq_iff assms)
  then show ?thesis by (simp add: il_game_def)
qed

section \<open>The adversary for tag k\<close>

text \<open>It answers the queries of the other tags with the oracle above and passes tag k's on.\<close>

definition cvk where
  "cvk T k \<beta> \<sigma>s stO q = (if fst q = k then Pause (snd q) (\<lambda>r. Done (r, stO)) else lift_spmf (orcM T \<beta> \<sigma>s stO q))"

text \<open>The guess counts if the other tags' flags are up.\<close>

definition fo where
  "fo T k x \<longleftrightarrow> fst x \<and> (\<forall>\<tau><T. \<tau> \<noteq> k \<longrightarrow> snd (snd x \<tau>))"

definition dch :: "(nat \<Rightarrow> 'h) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'm \<Rightarrow> 'f) \<times> (nat \<Rightarrow> 'pk)" where
  "dch = ((\<lambda>_. undefined), (\<lambda>_ _. 0), (\<lambda>_ _. 0), (\<lambda>_. undefined))"

text \<open>Stage 1 runs the program to its first query for tag k. A sealing query is the stage's
  output and the suspended program is the state. If the program ends, or asks for a batch
  first, the result is kept and the remaining stages do nothing.\<close>

definition P1 where
  "P1 T k A' = bind_spmf (the_gpv A') (\<lambda>gen. case gen of
       Pure x \<Rightarrow> return_spmf (dch, Inl (fo T k x))
     | IO q c \<Rightarrow> (case q of Seal1 ch \<Rightarrow> return_spmf (ch, Inr c) | Batch1 bt \<Rightarrow> return_spmf (dch, Inl False)))"

definition I1 where
  "I1 T k \<beta> A = (\<lambda>pks. bind_spmf (sampf (\<lambda>_. sampf (\<lambda>_. seed_gen) hm) [0..<T]) (\<lambda>\<sigma>s.
     P1 T k (inline (cvk T k \<beta> \<sigma>s) (A (\<lambda>\<tau> j. if \<tau> = k then pks j else K.kem_pk (\<sigma>s \<tau> j))) (\<lambda>_. (Fresh, True)))))"

definition I2 where
  "I2 T k = (\<lambda>st os. case st of Inl r \<Rightarrow> return_spmf ([], Inl r)
     | Inr c \<Rightarrow> bind_spmf (the_gpv (c (RSeal os))) (\<lambda>gen. case gen of
         Pure x \<Rightarrow> return_spmf ([], Inl (fo T k x))
       | IO q c2 \<Rightarrow> (case q of Batch1 bt \<Rightarrow> return_spmf (bt, Inr c2) | Seal1 ch \<Rightarrow> return_spmf ([], Inl False))))"

text \<open>After its batch, tag k answers nothing and any further query for it lowers the flag.\<close>

definition oD where "oD ok q = return_spmf (RNone, False)"

definition I3 where
  "I3 T k = (\<lambda>st rel. case st of Inl r \<Rightarrow> return_spmf r
     | Inr c2 \<Rightarrow> map_spmf (\<lambda>(x, ok). fo T k x \<and> ok) (exec_gpv oD (c2 (RBatch rel)) True))"

lemma valid_nil: "valid ch os [] = True"
  by (simp add: valid_def Hset_def)

lemma gb_inl: "gbody b \<sigma> (return_spmf (c, Inl r)) (I2 T k) (I3 T k) False = return_spmf r"
  unfolding gbody_def I2_def I3_def
  by (simp add: Let_def bind_spmf_const w_coin w_ord valid_nil cong: if_cong)

section \<open>Tag k's oracle against the three stages\<close>

lemma o1_false:
  assumes "\<not> snd s"
  shows "spmf (map_spmf (\<lambda>(x, s1). P x \<and> snd s1) (exec_gpv (o1 b \<sigma>) A' s)) True = 0"
proof -
  interpret I: callee_invariant_on "o1 b \<sigma>" "\<lambda>s. \<not> snd s" \<I>_full
  proof unfold_locales
    fix s x y s' assume "(y, s') \<in> set_spmf (o1 b \<sigma> s x)" "\<not> snd s"
    then show "\<not> snd s'" by (cases "(b, \<sigma>, s, x)" rule: o1.cases) (auto simp add: Let_def split: if_split_asm)
  qed simp
  have inv: "\<not> snd s1" if "(x, s1) \<in> set_spmf (exec_gpv (o1 b \<sigma>) A' s)" for x s1
    using I.exec_gpv_invariant[OF that assms] by simp
  show ?thesis by (auto simp add: spmf_eq_0_set_spmf dest: inv)
qed

lemma o1_closed:
  "map_spmf (\<lambda>(x, s1). P x \<and> snd s1) (exec_gpv (o1 b \<sigma>) A' (Closed, ok))
   = map_spmf (\<lambda>(x, ok'). P x \<and> ok') (exec_gpv oD A' ok)"
proof -
  have "exec_gpv (o1 b \<sigma>) A' (Pair Closed ok) = map_spmf (apsnd (Pair Closed)) (exec_gpv oD A' ok)"
    by (rule exec_gpv_map_state) (simp add: oD_def)
  then show ?thesis by (simp add: spmf.map_comp o_def split_def)
qed

lemma o1_sealed:
  "spmf (map_spmf (\<lambda>(x, s1). fo T k x \<and> snd s1) (exec_gpv (o1 b \<sigma>) (c (RSeal os)) (Sealed ch os, True))) True
   = spmf (bind_spmf (I2 T k (Inr c) os) (\<lambda>z. if valid ch os (fst z)
        then I3 T k (snd z) (if B.accepts (fst z) then Some (map (\<lambda>j. B.member_sum (decaps (K.kem_sk (\<sigma> j))) j (fst z)) hm) else None)
        else return_spmf False)) True"
proof -
  let ?F = "\<lambda>(x, s1). fo T k x \<and> snd s1"
  let ?K = "\<lambda>z. if valid ch os (fst z)
        then I3 T k (snd z) (if B.accepts (fst z) then Some (map (\<lambda>j. B.member_sum (decaps (K.kem_sk (\<sigma> j))) j (fst z)) hm) else None)
        else return_spmf False"
  let ?X = "\<lambda>gen. map_spmf ?F (case gen of Pure x \<Rightarrow> return_spmf (x, (Sealed ch os, True))
      | IO out c' \<Rightarrow> bind_spmf (o1 b \<sigma> (Sealed ch os, True) out) (\<lambda>z. exec_gpv (o1 b \<sigma>) (c' (fst z)) (snd z)))"
  let ?Y = "\<lambda>gen. bind_spmf (case gen of Pure x \<Rightarrow> return_spmf ([], Inl (fo T k x))
      | IO q c2 \<Rightarrow> (case q of Batch1 bt \<Rightarrow> return_spmf (bt, Inr c2) | Seal1 ch \<Rightarrow> return_spmf ([], Inl False))) ?K"
  have L: "map_spmf ?F (exec_gpv (o1 b \<sigma>) (c (RSeal os)) (Sealed ch os, True)) = bind_spmf (the_gpv (c (RSeal os))) ?X"
    by (subst exec_gpv_simps) (simp add: map_spmf_bind_spmf o_def split_def cong: generat.case_cong)
  have R: "bind_spmf (I2 T k (Inr c) os) ?K = bind_spmf (the_gpv (c (RSeal os))) ?Y"
    by (simp add: I2_def bind_spmf_assoc)
  show ?thesis unfolding L R
  proof (rule spmf_True_cong)
    fix gen
    show "spmf (?X gen) True = spmf (?Y gen) True"
    proof (cases gen)
      case (Pure x)
      then show ?thesis by (simp add: valid_nil I3_def)
    next
      case (IO q c2)
      show ?thesis
      proof (cases q)
        case (Seal1 ch')
        show ?thesis unfolding IO Seal1
          using o1_false[of "(Sealed ch os, False)" "fo T k" b \<sigma> "c2 RNone"]
          by (simp add: valid_nil I3_def)
      next
        case (Batch1 bt)
        show ?thesis
        proof (cases "valid ch os bt")
          case True
          show ?thesis unfolding IO Batch1 using True by (simp add: o1_closed I3_def)
        next
          case False
          show ?thesis unfolding IO Batch1
            using False o1_false[of "(Closed, False)" "fo T k" b \<sigma> "c2 RNone"] by simp
        qed
      qed
    qed
  qed
qed

lemma o1_fresh:
  "spmf (map_spmf (\<lambda>(x, s1). fo T k x \<and> snd s1) (exec_gpv (o1 b \<sigma>) A' (Fresh, True))) True
   = spmf (gbody b \<sigma> (P1 T k A') (I2 T k) (I3 T k) False) True"
proof -
  let ?F = "\<lambda>(x, s1). fo T k x \<and> snd s1"
  let ?X = "\<lambda>gen. map_spmf ?F (case gen of Pure x \<Rightarrow> return_spmf (x, (Fresh, True))
      | IO out c' \<Rightarrow> bind_spmf (o1 b \<sigma> (Fresh, True) out) (\<lambda>z. exec_gpv (o1 b \<sigma>) (c' (fst z)) (snd z)))"
  let ?Y = "\<lambda>gen. gbody b \<sigma> (case gen of Pure x \<Rightarrow> return_spmf (dch, Inl (fo T k x))
      | IO q c \<Rightarrow> (case q of Seal1 ch \<Rightarrow> return_spmf (ch, Inr c) | Batch1 bt \<Rightarrow> return_spmf (dch, Inl False))) (I2 T k) (I3 T k) False"
  have L: "map_spmf ?F (exec_gpv (o1 b \<sigma>) A' (Fresh, True)) = bind_spmf (the_gpv A') ?X"
    by (subst exec_gpv_simps) (simp add: map_spmf_bind_spmf o_def split_def cong: generat.case_cong)
  have R: "gbody b \<sigma> (P1 T k A') (I2 T k) (I3 T k) False = bind_spmf (the_gpv A') ?Y"
    by (simp add: P1_def gb_bind)
  show ?thesis unfolding L R
  proof (rule spmf_True_cong)
    fix gen
    show "spmf (?X gen) True = spmf (?Y gen) True"
    proof (cases gen)
      case (Pure x)
      then show ?thesis by (simp add: gb_inl)
    next
      case (IO q c)
      show ?thesis
      proof (cases q)
        case (Batch1 bt)
        show ?thesis unfolding IO Batch1
          using o1_false[of "(Fresh, False)" "fo T k" b \<sigma> "c RNone"] by (simp add: gb_inl)
      next
        case (Seal1 ch)
        let ?os = "\<lambda>cH cC \<omega>s. map (\<lambda>i. B.seal_order (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (encf ch \<sigma> cH cC i) (share (\<omega>s ! i))) [0..<N]"
        let ?R = "iid N (order_rand (t - 1)) :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list spmf"
        have l: "?X gen = bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf ?R
            (\<lambda>\<omega>s. map_spmf ?F (exec_gpv (o1 b \<sigma>) (c (RSeal (?os cH cC \<omega>s))) (Sealed ch (?os cH cC \<omega>s), True)))))"
          unfolding IO Seal1 by (simp add: map_spmf_bind_spmf o_def Let_def bind_spmf_assoc)
        have r: "?Y gen = bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf ?R
            (\<lambda>\<omega>s. bind_spmf (I2 T k (Inr c) (?os cH cC \<omega>s)) (\<lambda>z. if valid ch (?os cH cC \<omega>s) (fst z)
              then I3 T k (snd z) (if B.accepts (fst z) then Some (map (\<lambda>j. B.member_sum (decaps (K.kem_sk (\<sigma> j))) j (fst z)) hm) else None)
              else return_spmf False))))"
          unfolding IO Seal1 by (simp add: gbody_def Let_def split_def)
        show ?thesis unfolding l r by (intro spmf_True_cong) (rule o1_sealed)
      qed
    qed
  qed
qed

section \<open>The game with tag k apart\<close>

lemma comp_orc:
  assumes k: "k < T"
  shows "orcM T (\<beta>(k := b)) (\<sigma>s(k := \<sigma>)) (stO(k := s1)) q
       = map_spmf (apsnd (\<lambda>z. (fst z)(k := snd z)))
           (map_spmf (\<lambda>z. (fst (fst z), snd (fst z), snd z)) (exec_gpv (o1 b \<sigma>) (cvk T k \<beta> \<sigma>s stO q) s1))"
proof (cases "fst q = k")
  case True
  then show ?thesis using k
    by (simp add: orcM_def cvk_def map_spmf_conv_bind_spmf split_def bind_spmf_assoc)
next
  case False
  have tw: "(stO(k := s1))(fst q := s') = (stO(fst q := s'))(k := s1)" for s'
    using False by (auto simp add: fun_eq_iff)
  show ?thesis using False
    by (simp add: orcM_def cvk_def map_spmf_conv_bind_spmf split_def bind_spmf_assoc tw)
qed

lemma il_red:
  assumes k: "k < T"
  shows "spmf (il_game T (\<beta>(k := b)) A) True = spmf (rm_game b (I1 T k \<beta> A) (I2 T k) (I3 T k)) True"
proof -
  let ?S = "sampf (\<lambda>_. sampf (\<lambda>_. seed_gen) hm) [0..<T]"
  let ?st0 = "\<lambda>_ :: nat. (Fresh, True)"
  let ?pk = "\<lambda>\<sigma> \<sigma>s. (\<lambda>\<tau> j. if \<tau> = k then K.kem_pk (\<sigma> j) else K.kem_pk (\<sigma>s \<tau> j))"
  let ?A' = "\<lambda>\<sigma> \<sigma>s. inline (cvk T k \<beta> \<sigma>s) (A (?pk \<sigma> \<sigma>s)) ?st0"
  let ?F = "\<lambda>(x, s1). fo T k x \<and> snd s1"
  have upd: "bind_spmf ?S G = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf ?S (\<lambda>\<sigma>s. G (\<sigma>s(k := \<sigma>))))" for G
    by (rule sampf_update_bind) (auto intro!: lossless_sampf simp add: k ll_seed)
  have pk: "(\<lambda>\<tau> j. K.kem_pk ((\<sigma>s(k := \<sigma>)) \<tau> j)) = ?pk \<sigma> \<sigma>s" for \<sigma> \<sigma>s by (auto simp add: fun_eq_iff)
  have st0: "?st0(k := (Fresh, True)) = ?st0" by (auto simp add: fun_eq_iff)
  have inner: "map_spmf (\<lambda>(g, st). g \<and> (\<forall>\<tau><T. snd (st \<tau>))) (exec_gpv (orcM T (\<beta>(k := b)) (\<sigma>s(k := \<sigma>))) (A (?pk \<sigma> \<sigma>s)) ?st0)
      = map_spmf ?F (exec_gpv (o1 b \<sigma>) (?A' \<sigma> \<sigma>s) (Fresh, True))" for \<sigma> \<sigma>s
  proof -
    let ?comp = "\<lambda>s y. map_spmf (\<lambda>z. (fst (fst z), snd (fst z), snd z)) (exec_gpv (o1 b \<sigma>) (cvk T k \<beta> \<sigma>s (fst s) y) (snd s))"
    have a0: "exec_gpv (orcM T (\<beta>(k := b)) (\<sigma>s(k := \<sigma>))) (A (?pk \<sigma> \<sigma>s)) ((\<lambda>z. (fst z)(k := snd z)) (?st0, (Fresh, True)))
        = map_spmf (apsnd (\<lambda>z. (fst z)(k := snd z))) (exec_gpv ?comp (A (?pk \<sigma> \<sigma>s)) (?st0, (Fresh, True)))"
      by (rule exec_gpv_map_state[where f = "\<lambda>z. (fst z)(k := snd z)" and oa = ?comp]) (rule comp_orc[OF k])
    have a: "exec_gpv (orcM T (\<beta>(k := b)) (\<sigma>s(k := \<sigma>))) (A (?pk \<sigma> \<sigma>s)) ?st0
        = map_spmf (apsnd (\<lambda>z. (fst z)(k := snd z))) (exec_gpv ?comp (A (?pk \<sigma> \<sigma>s)) (?st0, (Fresh, True)))"
      using a0 by (simp only: fst_conv snd_conv st0)
    have b: "exec_gpv (o1 b \<sigma>) (?A' \<sigma> \<sigma>s) (Fresh, True)
        = map_spmf (\<lambda>z. ((fst z, fst (snd z)), snd (snd z))) (exec_gpv ?comp (A (?pk \<sigma> \<sigma>s)) (?st0, (Fresh, True)))"
      by (simp add: exec_gpv_inline split_def)
    show ?thesis unfolding a b
      by (simp add: spmf.map_comp o_def split_def, rule map_spmf_cong[OF refl]) (use k in \<open>auto simp add: fo_def\<close>)
  qed
  have "spmf (il_game T (\<beta>(k := b)) A) True
      = spmf (bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf ?S (\<lambda>\<sigma>s. map_spmf ?F (exec_gpv (o1 b \<sigma>) (?A' \<sigma> \<sigma>s) (Fresh, True))))) True"
    unfolding il_game_def by (subst upd) (simp only: pk inner)
  also have "\<dots> = spmf (bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf ?S (\<lambda>\<sigma>s. gbody b \<sigma> (P1 T k (?A' \<sigma> \<sigma>s)) (I2 T k) (I3 T k) False))) True"
    by (intro spmf_True_cong) (rule o1_fresh)
  also have "\<dots> = spmf (rm_game b (I1 T k \<beta> A) (I2 T k) (I3 T k)) True"
    by (simp add: rm_game_gbody I1_def gb_bind)
  finally show ?thesis .
qed

section \<open>The hybrid over the tags\<close>

lemma il_chain:
  "m \<le> T \<Longrightarrow> \<bar>spmf (il_game T (bkl m) A) True - spmf (il_game T (bkl 0) A) True\<bar>
     \<le> (\<Sum>k<m. rm_adv (I1 T k (bkl k) A) (I2 T k) (I3 T k))"
proof (induction m)
  case 0
  show ?case by simp
next
  case (Suc m)
  then have m: "m < T" by simp
  have t: "spmf (il_game T (bkl (Suc m)) A) True = spmf (rm_game True (I1 T m (bkl m) A) (I2 T m) (I3 T m)) True"
    using il_red[OF m, of "bkl m" True A] by (simp only: bkl_Suc[symmetric])
  have f: "spmf (il_game T (bkl m) A) True = spmf (rm_game False (I1 T m (bkl m) A) (I2 T m) (I3 T m)) True"
    using il_red[OF m, of "bkl m" False A] by (simp only: bkl_self[symmetric])
  have IH: "\<bar>spmf (il_game T (bkl m) A) True - spmf (il_game T (bkl 0) A) True\<bar>
      \<le> (\<Sum>k<m. rm_adv (I1 T k (bkl k) A) (I2 T k) (I3 T k))"
    using Suc.IH m by simp
  have s: "\<bar>spmf (il_game T (bkl (Suc m)) A) True - spmf (il_game T (bkl m) A) True\<bar>
      = rm_adv (I1 T m (bkl m) A) (I2 T m) (I3 T m)"
    by (simp only: rm_adv_def t f)
  show ?case unfolding sum.lessThan_Suc using IH s by linarith
qed

text \<open>Summed release over T tags whose events interleave, from the single-tag statement, and
  from single-key IND-CCA.\<close>

theorem route_m_interleaved:
  "il_adv T A \<le> (\<Sum>k<T. rm_adv (I1 T k (bkl k) A) (I2 T k) (I3 T k))"
proof -
  have a: "il_game T (\<lambda>_. True) A = il_game T (bkl T) A" by (rule il_game_cong) (simp add: bkl_def)
  have b: "il_game T (\<lambda>_. False) A = il_game T (bkl 0) A" by (rule il_game_cong) (simp add: bkl_def)
  show ?thesis unfolding il_adv_def a b using il_chain[of T T A] by simp
qed

theorem route_m_interleaved_ind_cca:
  "il_adv T A \<le> (\<Sum>k<T. 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + (\<Sum>h<length hp. K.pcca_adv (E1 h (I1 T k (bkl k) A)) (E2 h (rB2 True (I2 T k))) (E3 h (rB3 (I3 T k))))
     + (\<Sum>h<length hp. K.pcca_adv (E1 h (I1 T k (bkl k) A)) (E2 h (rB2 False (I2 T k))) (E3 h (rB3 (I3 T k))))
     + prf_adv (rD1 True (I1 T k (bkl k) A)) (rD2 True (I2 T k)) (rD3 (I3 T k))
     + prf_adv (rD1 False (I1 T k (bkl k) A)) (rD2 False (I2 T k)) (rD3 (I3 T k))
     + cr_adv digest (rR3 True (I1 T k (bkl k) A) (I2 T k)) + cr_adv digest (rR3 False (I1 T k (bkl k) A) (I2 T k)))"
  by (rule order_trans[OF route_m_interleaved sum_mono]) (rule route_m_ind_cca)

end

end
