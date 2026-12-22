theory Route_M_Code
  imports Route_M_CCA GGM
begin

text \<open>
  Route M with the keys and the releases of the code (pqtr-sched, src/linear.rs, src/lanes.rs,
  src/master.rs), and the three places where the game of theory Route_M and the code have to
  agree.

  One batch. In \<open>rm_game\<close> every honest member sums the same batch \<open>bt\<close>. The code enforces
  this: \<open>Master::release_sum\<close> takes the \<open>Decision\<close> of the tag's aggregate lane and refuses
  every batch whose digest is not the one the decision carries; \<open>Resolver::submit_batch\<close>
  fixes at most one batch per lane, and a decision exists only after the local commit of the
  block that fixed it. Agreement of the home chain then gives all honest members one batch.
  Lemma \<open>two_batches_open_one_mask\<close> says why this is needed and not a convenience: sums over
  a batch from one threshold of members and over the batch without one order from another
  threshold give that order's mask. Puncturing does not prevent it; it is per member.

  Keys. In \<open>rm_game\<close> an honest member's public key is \<open>kem_pk\<close> of a fresh seed. In the code
  the seed is X(``pqtr/v2/seed'' || node || ...) for the node at the tag's path in the member's
  GGM tree, the leaf commits the encapsulation key and the holder of a one-time signing key
  from X(``pqtr/v2/sum-key'' || node || ...), and no hash of the seed is published (an
  aggregate seed is never released). The member's other tags hang off the same tree, and what
  the member publishes for them, or keeps after puncturing, is a function of the nodes beside
  the path. \<open>code_game\<close> has all of that: one master per honest member, the nodes beside the
  path handed to stage 1, the two seeds expanded from the node on the path by \<open>E\<close>.

  Releases. A release in the code is the sum with a signature of the one-time key over the
  batch and the sum. \<open>code_game\<close> hands stage 3 exactly that, for every honest member.

  \<open>route_m_code_ind_cca\<close> bounds the advantage in \<open>code_game\<close> by the bound of
  \<open>route_m_ind_cca\<close> for an adversary that draws the side nodes and the signing seeds itself,
  plus the bound of the forest (theory GGM): one advantage against the tree generator per bit
  of each honest member's path and one against the expansion \<open>E\<close> per honest member.

  Corruption after the release. The nodes beside the path are what \<open>Master::puncture\<close> leaves
  of a member's master once it has released its sum (\<open>side_nodes_are_the_punctured_state\<close>).
  Stage 1 holds them for every honest member from the start, so the theorem covers an adversary
  that corrupts every member after the release, and one that knows every secret of every other
  tag of every member. It does not cover a member corrupted between the keys and its release:
  C is fixed before the keys exist.

  The dealer. \<open>rm_game\<close> draws an order's mask and coefficients uniformly. The code expands
  one 32-byte seed per order (\<open>LinearPolicy::seal\<close>: SHAKE256 with rejection). \<open>seeded_game\<close>
  does the same with an expansion \<open>dexp\<close>, and \<open>route_m_seeded_ind_cca\<close> adds, per challenge bit,
  one advantage against \<open>dexp\<close> as a generator, in the form with N independent seeds.

  A builder that changes padded shares. The padded shares are outside the order digest. A
  batch in which member j's padded share of one order is replaced is accepted exactly when the
  original is, contains the same honest orders in the sense of \<open>Hset\<close>, and moves member j's
  sum by the difference of the two padded shares, which the builder knows
  (\<open>altered_share_is_a_known_shift\<close>). Such a batch is one of the batches stage 2 may output,
  so the theorem covers it: the release then is a signed sum that is wrong by a public amount,
  and the decoder of the code drops it.
\<close>

section \<open>Sampling a function of pairs\<close>

lemma sampa_pair:
  "bind_spmf (sampa (\<lambda>_. pair_spmf p q) xs g) (\<lambda>h. F (fst \<circ> h) (snd \<circ> h))
   = bind_spmf (sampa (\<lambda>_. p) xs (fst \<circ> g)) (\<lambda>f. bind_spmf (sampa (\<lambda>_. q) xs (snd \<circ> g)) (\<lambda>g'. F f g'))"
proof (induction xs arbitrary: F)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have "bind_spmf (sampa (\<lambda>_. pair_spmf p q) (x # xs) g) (\<lambda>h. F (fst \<circ> h) (snd \<circ> h))
      = bind_spmf p (\<lambda>a. bind_spmf q (\<lambda>b. bind_spmf (sampa (\<lambda>_. pair_spmf p q) xs g)
          (\<lambda>h. F ((fst \<circ> h)(x := a)) ((snd \<circ> h)(x := b)))))"
    by (simp add: pair_spmf_alt_def bind_spmf_assoc fun_upd_comp)
  also have "\<dots> = bind_spmf p (\<lambda>a. bind_spmf q (\<lambda>b. bind_spmf (sampa (\<lambda>_. p) xs (fst \<circ> g))
          (\<lambda>f. bind_spmf (sampa (\<lambda>_. q) xs (snd \<circ> g)) (\<lambda>g'. F (f(x := a)) (g'(x := b))))))"
  proof (intro bind_spmf_cong[OF refl])
    fix a b
    show "bind_spmf (sampa (\<lambda>_. pair_spmf p q) xs g) (\<lambda>h. F ((fst \<circ> h)(x := a)) ((snd \<circ> h)(x := b)))
        = bind_spmf (sampa (\<lambda>_. p) xs (fst \<circ> g))
            (\<lambda>f. bind_spmf (sampa (\<lambda>_. q) xs (snd \<circ> g)) (\<lambda>g'. F (f(x := a)) (g'(x := b))))"
      by (rule Cons.IH[of "\<lambda>f g'. F (f(x := a)) (g'(x := b))"])
  qed
  also have "\<dots> = bind_spmf p (\<lambda>a. bind_spmf (sampa (\<lambda>_. p) xs (fst \<circ> g))
          (\<lambda>f. bind_spmf q (\<lambda>b. bind_spmf (sampa (\<lambda>_. q) xs (snd \<circ> g)) (\<lambda>g'. F (f(x := a)) (g'(x := b))))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (sampa (\<lambda>_. p) (x # xs) (fst \<circ> g))
          (\<lambda>f. bind_spmf (sampa (\<lambda>_. q) (x # xs) (snd \<circ> g)) (\<lambda>g'. F f g'))"
    by (simp add: bind_spmf_assoc)
  finally show ?case .
qed

lemma tipsF_spines: "tipsF (map (\<lambda>j. spine (p j) (Tip j)) xs) = xs"
  by (induction xs) simp_all

lemma map_zip_self: "map (\<lambda>(j, x). f j x) (zip xs (map S xs)) = map (\<lambda>j. f j (S j)) xs"
  by (induction xs) simp_all

section \<open>Why one batch\<close>

context linear_release
begin

text \<open>Two thresholds of members sum two batches of one tag that differ in one order. Both sums
  of masks interpolate, and their difference is the mask of that order: with the published
  masked vector, the order itself.\<close>

theorem two_batches_open_one_mask:
  assumes js: "distinct js" "inj_on pt (set js)" "length js = t"
    and js': "distinct js'" "inj_on pt (set js')" "length js' = t"
    and t: "1 \<le> t"
    and len: "\<And>\<omega>'. \<omega>' \<in> set (\<omega> # \<omega>s) \<Longrightarrow> length (snd \<omega>') = t - 1"
  shows "interp (map (\<lambda>j. (pt j, msum (\<omega> # \<omega>s) j)) js) m - interp (map (\<lambda>j. (pt j, msum \<omega>s j)) js') m = fst \<omega> m"
proof -
  have a: "interp (map (\<lambda>j. (pt j, msum (\<omega> # \<omega>s) j)) js) = (\<lambda>m. \<Sum>i<length (\<omega> # \<omega>s). fst ((\<omega> # \<omega>s) ! i) m)"
    by (rule masks_recovered[OF js t len])
  have b: "interp (map (\<lambda>j. (pt j, msum \<omega>s j)) js') = (\<lambda>m. \<Sum>i<length \<omega>s. fst (\<omega>s ! i) m)"
    by (rule masks_recovered[OF js' t]) (simp add: len)
  have "(\<Sum>i<length (\<omega> # \<omega>s). fst ((\<omega> # \<omega>s) ! i) m) = fst \<omega> m + (\<Sum>i<length \<omega>s. fst (\<omega>s ! i) m)"
    using sum.lessThan_Suc_shift[of "\<lambda>i. fst ((\<omega> # \<omega>s) ! i) m" "length \<omega>s"]
    by (simp add: comp_def del: sum.lessThan_Suc)
  then show ?thesis unfolding a b by simp
qed

end

section \<open>A changed padded share\<close>

context route_m
begin

lemma contrib_shift:
  assumes "fst ord' = fst ord" "fst (snd ord') = fst (snd ord)"
  shows "B.contrib dec j ord' = B.contrib dec j ord + (snd (snd ord') ! j - snd (snd ord) ! j)"
  using assms by (simp add: B.contrib_def B.ct_def B.odig_def algebra_simps)

lemma member_sum_shift:
  assumes i: "i < length bt" and h: "fst ord' = fst (bt ! i)" "fst (snd ord') = fst (snd (bt ! i))"
  shows "B.member_sum dec j (bt[i := ord'])
       = B.member_sum dec j bt + (snd (snd ord') ! j - snd (snd (bt ! i)) ! j)"
proof -
  let ?d = "snd (snd ord') ! j - snd (snd (bt ! i)) ! j"
  have c: "B.contrib dec j ((bt[i := ord']) ! k) = B.contrib dec j (bt ! k) + (if k = i then ?d else 0)"
    if "k < length bt" for k
    using that i contrib_shift[OF h, where dec = dec and j = j] by (simp add: nth_list_update)
  have "B.member_sum dec j (bt[i := ord']) = (\<Sum>k<length bt. B.contrib dec j (bt ! k) + (if k = i then ?d else 0))"
    unfolding B.member_sum_def by (auto intro!: sum.cong simp add: c)
  also have "\<dots> = B.member_sum dec j bt + ?d"
    unfolding B.member_sum_def using i by (simp add: sum.distrib)
  finally show ?thesis .
qed

lemma accepts_shift:
  assumes "i < length bt" "fst (snd ord') = fst (snd (bt ! i))"
  shows "B.accepts (bt[i := ord']) = B.accepts bt"
proof -
  have "map (\<lambda>ord. B.ct ord j) (bt[i := ord']) = map (\<lambda>ord. B.ct ord j) bt" for j
    using assms by (simp add: map_update B.ct_def list_update_same_conv)
  then show ?thesis by (simp add: B.accepts_def)
qed

lemma Hset_shift:
  assumes i: "i < length bt" and h: "fst ord' = fst (bt ! i)" "fst (snd ord') = fst (snd (bt ! i))"
  shows "Hset os (bt[i := ord']) = Hset os bt"
proof -
  have ex: "(\<exists>od\<in>set xs. Q od) = (\<exists>k<length xs. Q (xs ! k))" for xs :: "'z list" and Q
    by (metis in_set_conv_nth)
  have "(\<exists>od\<in>set (bt[i := ord']). Q od) = (\<exists>od\<in>set bt. Q od)" if Q: "Q ord' = Q (bt ! i)" for Q
    unfolding ex using i by (auto simp add: nth_list_update Q)
  then show ?thesis unfolding Hset_def using h by simp
qed

text \<open>The builder's altered copy of an order, in place of the order: same verdict of the batch
  rule, same honest orders counted, same condition on the adversary's vectors, and the one
  member's sum moved by the difference of the padded shares.\<close>

theorem altered_share_is_a_known_shift:
  assumes "i < length bt" "fst ord' = fst (bt ! i)" "fst (snd ord') = fst (snd (bt ! i))"
  shows "B.accepts (bt[i := ord']) = B.accepts bt"
    and "Hset os (bt[i := ord']) = Hset os bt"
    and "valid ch os (bt[i := ord']) = valid ch os bt"
    and "B.member_sum dec j (bt[i := ord'])
       = B.member_sum dec j bt + (snd (snd ord') ! j - snd (snd (bt ! i)) ! j)"
  using assms accepts_shift[of i bt ord'] Hset_shift[of i bt ord' os] member_sum_shift[of i bt ord' dec j]
  by (simp_all add: valid_def)

end

section \<open>The game with the code's keys and releases\<close>

locale route_m_code =
  route_m pt n t kseed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen digest Gp C N +
  T: ggm node_gen Gt "pair_spmf kseed_gen sseed_gen" E
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and n t :: nat
    and kseed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and digest :: "('h \<times> ('m::finite \<Rightarrow> 'f)) \<times> 'kc list \<Rightarrow> 'd"
    and Gp :: "'k \<Rightarrow> 'd \<times> nat \<Rightarrow> 'm \<Rightarrow> 'f"
    and C :: "nat set"
    and N :: nat
    and node_gen :: "'s spmf"
    and Gt :: "'s \<Rightarrow> 's \<times> 's"
    and sseed_gen :: "'ss spmf"
    and E :: "nat \<Rightarrow> 's \<Rightarrow> 'seed \<times> 'ss"
  +
  fixes vkey :: "'ss \<Rightarrow> 'vk"
    and sig_of :: "'ss \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<times> ('m \<Rightarrow> 'f) \<Rightarrow> 'sg"
    and path :: "nat \<Rightarrow> bool list"
    and dseed_gen :: "'ds spmf"
    and dexp :: "'ds \<Rightarrow> ('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list"
begin

text \<open>One tree per honest member, cut along the path of its aggregate tag; the atom at the tip
  is the member.\<close>

definition forest :: "nat shape list" where
  "forest = map (\<lambda>j. spine (path j) (Tip j)) hm"

lemma tipsF_forest: "tipsF forest = hm"
  unfolding forest_def by (rule tipsF_spines)

text \<open>What the game hands out of member j's tree is, as a multiset, the state that
  \<open>Master::puncture\<close> leaves of the master s for the tag's path.\<close>

lemma side_nodes_are_the_punctured_state:
  "mset (lefts (T.ev (spine (path j) (Tip j)) s)) = mset (T.punct s (path j))"
  using T.spine_lefts[where t = "Tip j" and p = "path j" and s = s] by simp

text \<open>A release: the sum and the one-time signature over the batch and the sum
  (\<open>SumRelease\<close>).\<close>

definition signed :: "(nat \<Rightarrow> 'ss) \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) \<times> 'sg" where
  "signed \<tau> bt j s = (s, sig_of (\<tau> j) (bt, s))"

text \<open>The game from the point where the honest members' KEM seeds \<open>\<sigma>\<close> and signing seeds \<open>\<tau>\<close>
  exist. Stage 1 sees the nodes beside the paths, the encapsulation keys and the verification
  keys.\<close>

definition code_body where
  "code_body b R A1 A2 A3 aux \<sigma> \<tau> = do {
     (ch, s1) \<leftarrow> (A1 aux (\<lambda>j. K.kem_pk (\<sigma> j)) (\<lambda>j. vkey (\<tau> j)) :: _ spmf);
     cH \<leftarrow> sampf (\<lambda>_. coin_gen) hp;
     cC \<leftarrow> sampf (\<lambda>_. coin_gen) cp;
     \<omega>s \<leftarrow> (R :: (('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list spmf);
     let os = map (\<lambda>i. B.seal_order (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (encf ch \<sigma> cH cC i) (share (\<omega>s ! i))) [0..<N];
     (bt, s2) \<leftarrow> (A2 s1 os :: _ spmf);
     fin A3 ch os bt s2 (\<lambda>j. signed \<tau> bt j (B.member_sum (decaps (K.kem_sk (\<sigma> j))) j bt))
   }"

definition g0 :: "nat \<Rightarrow> 'seed \<times> 'ss" where "g0 = (\<lambda>_. (undefined, undefined))"

definition code_distR where
  "code_distR b R A1 A2 A3 = (\<lambda>zs. code_body b R A1 A2 A3 (lefts zs) (fst \<circ> sdu zs g0) (snd \<circ> sdu zs g0))"

definition code_gameR where
  "code_gameR b R A1 A2 A3 = bind_spmf (T.evF forest) (code_distR b R A1 A2 A3)"

text \<open>With the mask and coefficients of every order uniform, as in \<open>rm_game\<close>.\<close>

abbreviation code_dist where
  "code_dist b A1 A2 A3 \<equiv> code_distR b (iid N (order_rand (t - 1))) A1 A2 A3"

abbreviation code_game where
  "code_game b A1 A2 A3 \<equiv> code_gameR b (iid N (order_rand (t - 1))) A1 A2 A3"

definition code_adv where
  "code_adv A1 A2 A3 = \<bar>spmf (code_game True A1 A2 A3) True - spmf (code_game False A1 A2 A3) True\<bar>"

text \<open>The adversary for \<open>rm_game\<close>: it draws independent side nodes and signing seeds, and signs
  the releases itself.\<close>

definition W1 where
  "W1 A1 = (\<lambda>pks. bind_spmf (T.auxIF forest) (\<lambda>aux. bind_spmf (sampf (\<lambda>_. sseed_gen) hm)
     (\<lambda>\<tau>. bind_spmf (A1 aux pks (\<lambda>j. vkey (\<tau> j))) (\<lambda>(ch, s1). return_spmf (ch, (s1, \<tau>))))))"

definition W2 where
  "W2 A2 = (\<lambda>s os. bind_spmf (A2 (fst s) os) (\<lambda>(bt, s2). return_spmf (bt, (s2, snd s, bt))))"

definition W3 where
  "W3 A3 = (\<lambda>s r. A3 (fst s) (map_option (\<lambda>zs. map (\<lambda>(j, x). signed (fst (snd s)) (snd (snd s)) j x) (zip hm zs)) r))"

lemma fin_W3: "fin (W3 A3) ch os bt (s2, \<tau>, bt) S = fin A3 ch os bt s2 (\<lambda>j. signed \<tau> bt j (S j))"
  by (simp add: fin_def W3_def map_zip_self)

lemma ideal_code: "bind_spmf (T.idlF forest) (code_dist b A1 A2 A3) = rm_game b (W1 A1) (W2 A2) (W3 A3)"
proof -
  let ?R = "iid N (order_rand (t - 1))"
  have "bind_spmf (T.idlF forest) (code_dist b A1 A2 A3)
      = bind_spmf (T.auxIF forest) (\<lambda>aux. bind_spmf (sampa (\<lambda>_. pair_spmf kseed_gen sseed_gen) (tipsF forest) g0)
          (\<lambda>h. code_body b ?R A1 A2 A3 aux (fst \<circ> h) (snd \<circ> h)))"
    unfolding code_distR_def
    by (rule T.idlF_split[where C = "\<lambda>aux h. code_body b ?R A1 A2 A3 aux (fst \<circ> h) (snd \<circ> h)"])
  also have "\<dots> = bind_spmf (T.auxIF forest) (\<lambda>aux. bind_spmf (sampf (\<lambda>_. kseed_gen) hm)
          (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. sseed_gen) hm) (\<lambda>\<tau>. code_body b ?R A1 A2 A3 aux \<sigma> \<tau>)))"
  proof (rule bind_spmf_cong[OF refl])
    fix aux
    have k: "sampa (\<lambda>_. kseed_gen) hm (fst \<circ> g0) = sampf (\<lambda>_. kseed_gen) hm"
      by (simp add: g0_def comp_def sampf_sampa)
    have s: "sampa (\<lambda>_. sseed_gen) hm (snd \<circ> g0) = sampf (\<lambda>_. sseed_gen) hm"
      by (simp add: g0_def comp_def sampf_sampa)
    show "bind_spmf (sampa (\<lambda>_. pair_spmf kseed_gen sseed_gen) (tipsF forest) g0)
          (\<lambda>h. code_body b ?R A1 A2 A3 aux (fst \<circ> h) (snd \<circ> h))
        = bind_spmf (sampf (\<lambda>_. kseed_gen) hm)
          (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. sseed_gen) hm) (\<lambda>\<tau>. code_body b ?R A1 A2 A3 aux \<sigma> \<tau>))"
      unfolding tipsF_forest sampa_pair[of kseed_gen sseed_gen hm g0 "code_body b ?R A1 A2 A3 aux"] k s ..
  qed
  also have "\<dots> = rm_game b (W1 A1) (W2 A2) (W3 A3)"
  proof -
    have "rm_game b (W1 A1) (W2 A2) (W3 A3)
        = bind_spmf (sampf (\<lambda>_. kseed_gen) hm) (\<lambda>\<sigma>. bind_spmf (T.auxIF forest)
            (\<lambda>aux. bind_spmf (sampf (\<lambda>_. sseed_gen) hm) (\<lambda>\<tau>. code_body b ?R A1 A2 A3 aux \<sigma> \<tau>)))"
      unfolding rm_game_def code_body_def W1_def W2_def
      by (simp add: bind_spmf_assoc split_def Let_def fin_W3)
    also have "\<dots> = bind_spmf (T.auxIF forest) (\<lambda>aux. bind_spmf (sampf (\<lambda>_. kseed_gen) hm)
            (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. sseed_gen) hm) (\<lambda>\<tau>. code_body b ?R A1 A2 A3 aux \<sigma> \<tau>)))"
      by (rule bind_commute_spmf)
    finally show ?thesis by simp
  qed
  finally show ?thesis .
qed

text \<open>
  Summed release with the code's keys and releases reduces to the game with fresh keys. The
  loss is the forest bound for each challenge bit: one advantage against the tree generator
  per bit of every honest member's path, one against the expansion of the node into the KEM
  seed and the signing seed per honest member. Nothing is assumed about the signature scheme:
  secrecy does not rest on it.
\<close>

theorem route_m_code_secure:
  "code_adv A1 A2 A3 \<le> rm_adv (W1 A1) (W2 A2) (W3 A3)
     + T.gbF forest (code_dist True A1 A2 A3) + T.gbF forest (code_dist False A1 A2 A3)"
proof -
  have fT: "\<bar>spmf (code_game True A1 A2 A3) True - spmf (rm_game True (W1 A1) (W2 A2) (W3 A3)) True\<bar>
      \<le> T.gbF forest (code_dist True A1 A2 A3)"
    unfolding code_gameR_def ideal_code[symmetric] by (rule T.forest)
  have fF: "\<bar>spmf (code_game False A1 A2 A3) True - spmf (rm_game False (W1 A1) (W2 A2) (W3 A3)) True\<bar>
      \<le> T.gbF forest (code_dist False A1 A2 A3)"
    unfolding code_gameR_def ideal_code[symmetric] by (rule T.forest)
  show ?thesis unfolding code_adv_def rm_adv_def using fT fF by linarith
qed

theorem route_m_code_ind_cca:
  "code_adv A1 A2 A3 \<le> 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + (\<Sum>h<length hp. K.pcca_adv (E1 h (W1 A1)) (E2 h (rB2 True (W2 A2))) (E3 h (rB3 (W3 A3))))
     + (\<Sum>h<length hp. K.pcca_adv (E1 h (W1 A1)) (E2 h (rB2 False (W2 A2))) (E3 h (rB3 (W3 A3))))
     + prf_adv (rD1 True (W1 A1)) (rD2 True (W2 A2)) (rD3 (W3 A3))
     + prf_adv (rD1 False (W1 A1)) (rD2 False (W2 A2)) (rD3 (W3 A3))
     + cr_adv digest (rR3 True (W1 A1) (W2 A2)) + cr_adv digest (rR3 False (W1 A1) (W2 A2))
     + T.gbF forest (code_dist True A1 A2 A3) + T.gbF forest (code_dist False A1 A2 A3)"
  using route_m_code_secure[of A1 A2 A3] route_m_ind_cca[of "W1 A1" "W2 A2" "W3 A3"] by linarith

section \<open>The dealer's seed\<close>

text \<open>The order randomness can be drawn first: nothing before it depends on it.\<close>

lemma code_gameR_front:
  "code_gameR b R A1 A2 A3 = bind_spmf R (\<lambda>\<omega>s. code_gameR b (return_spmf \<omega>s) A1 A2 A3)"
  unfolding code_gameR_def code_distR_def code_body_def
  by (simp add: split_def Let_def bind_commute_spmf[where q = R])

text \<open>The game as the code runs it: each order's mask and coefficients are the expansion of one
  fresh seed. And the generator game for \<open>dexp\<close>: N expansions of independent seeds against N
  independent uniform masks and coefficient lists.\<close>

definition seeded_game where
  "seeded_game b A1 A2 A3 = code_gameR b (iid N (map_spmf dexp dseed_gen)) A1 A2 A3"

definition seeded_adv where
  "seeded_adv A1 A2 A3 = \<bar>spmf (seeded_game True A1 A2 A3) True - spmf (seeded_game False A1 A2 A3) True\<bar>"

definition dprg_adv :: "((('m \<Rightarrow> 'f) \<times> ('m \<Rightarrow> 'f) list) list \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "dprg_adv \<D> = \<bar>spmf (bind_spmf (iid N (map_spmf dexp dseed_gen)) \<D>) True
     - spmf (bind_spmf (iid N (order_rand (t - 1))) \<D>) True\<bar>"

definition dD where
  "dD b A1 A2 A3 = (\<lambda>\<omega>s. code_gameR b (return_spmf \<omega>s) A1 A2 A3)"

lemma seeded_step:
  "\<bar>spmf (seeded_game b A1 A2 A3) True - spmf (code_game b A1 A2 A3) True\<bar> = dprg_adv (dD b A1 A2 A3)"
  unfolding seeded_game_def dprg_adv_def dD_def
  by (simp only: code_gameR_front[of b "iid N (map_spmf dexp dseed_gen)", symmetric]
      code_gameR_front[of b "iid N (order_rand (t - 1))", symmetric])

theorem route_m_seeded_secure:
  "seeded_adv A1 A2 A3 \<le> code_adv A1 A2 A3 + dprg_adv (dD True A1 A2 A3) + dprg_adv (dD False A1 A2 A3)"
  using seeded_step[of True A1 A2 A3] seeded_step[of False A1 A2 A3]
  unfolding seeded_adv_def code_adv_def by linarith

text \<open>
  Summed release as the code runs it, from single-key IND-CCA. Keys from each member's tree,
  no hash of a seed published, the dealer's randomness from a seed, one batch for all honest
  members, signed sums released, every honest member's punctured state known to the adversary.
\<close>

theorem route_m_seeded_ind_cca:
  "seeded_adv A1 A2 A3 \<le> 2 * (real (length hp) * fail_delta) + 2 * (real (length tl3) * coll_delta)
     + (\<Sum>h<length hp. K.pcca_adv (E1 h (W1 A1)) (E2 h (rB2 True (W2 A2))) (E3 h (rB3 (W3 A3))))
     + (\<Sum>h<length hp. K.pcca_adv (E1 h (W1 A1)) (E2 h (rB2 False (W2 A2))) (E3 h (rB3 (W3 A3))))
     + prf_adv (rD1 True (W1 A1)) (rD2 True (W2 A2)) (rD3 (W3 A3))
     + prf_adv (rD1 False (W1 A1)) (rD2 False (W2 A2)) (rD3 (W3 A3))
     + cr_adv digest (rR3 True (W1 A1) (W2 A2)) + cr_adv digest (rR3 False (W1 A1) (W2 A2))
     + T.gbF forest (code_dist True A1 A2 A3) + T.gbF forest (code_dist False A1 A2 A3)
     + dprg_adv (dD True A1 A2 A3) + dprg_adv (dD False A1 A2 A3)"
  using route_m_seeded_secure[of A1 A2 A3] route_m_code_ind_cca[of A1 A2 A3] by linarith

end

end
