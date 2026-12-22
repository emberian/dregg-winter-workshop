theory MLKEM_Keygen
  imports GF3329
begin

text \<open>
  This theory connects the square-root bits of \<open>Sqrt_Bits\<close> to the key generation of the release
  game. The MPC samples nonzero field elements, opens their squares, and builds each key from
  the resulting bits. Here the key generation of the release game is defined as that function of
  fair bits, and the release theorem is restated for an adversary that is also given every
  opened square of every slot.
\<close>

section \<open>Independent repetition: three general facts\<close>

lemma iid_map: "map_spmf (map f) (iid k q) = iid k (map_spmf f q)"
proof (induction k)
  case 0 show ?case by simp
next
  case (Suc k)
  have "map_spmf (map f) (iid (Suc k) q)
      = q \<bind> (\<lambda>x. map_spmf (map f) (iid k q) \<bind> (\<lambda>ys. return_spmf (f x # ys)))"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = iid (Suc k) (map_spmf f q)"
    unfolding Suc.IH by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  finally show ?case .
qed

lemma iid_pair:
  "map_spmf (\<lambda>zs. (map fst zs, map snd zs)) (iid k (pair_spmf A B)) = pair_spmf (iid k A) (iid k B)"
proof (induction k)
  case 0 show ?case by simp
next
  case (Suc k)
  have "map_spmf (\<lambda>zs. (map fst zs, map snd zs)) (iid (Suc k) (pair_spmf A B))
      = do { z \<leftarrow> pair_spmf A B; w \<leftarrow> map_spmf (\<lambda>zs. (map fst zs, map snd zs)) (iid k (pair_spmf A B));
             return_spmf (fst z # fst w, snd z # snd w) }"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = do { z \<leftarrow> pair_spmf A B; w \<leftarrow> pair_spmf (iid k A) (iid k B);
             return_spmf (fst z # fst w, snd z # snd w) }"
    by (simp only: Suc.IH)
  also have "\<dots> = do { a \<leftarrow> A; as \<leftarrow> iid k A; b \<leftarrow> B; bs \<leftarrow> iid k B; return_spmf (a # as, b # bs) }"
    unfolding pair_spmf_alt_def
    by (simp add: bind_spmf_assoc) (rule bind_spmf_cong[OF refl], rule bind_commute_spmf)
  also have "\<dots> = pair_spmf (iid (Suc k) A) (iid (Suc k) B)"
    unfolding pair_spmf_alt_def by (simp add: bind_spmf_assoc)
  finally show ?case .
qed

section \<open>Square-root bits over the type gf3329\<close>

text \<open>\<open>Sqrt_Bits\<close> works on residues in {0..<p}. These definitions and lemmas carry its results to
  the field type that the shares live in.\<close>

definition gf_res :: "gf3329 \<Rightarrow> nat" where "gf_res x = nat (rep_gf x)"
definition gf_of :: "nat \<Rightarrow> gf3329" where "gf_of r = abs_gf (int r)"

definition gf_units :: "gf3329 set" where "gf_units = UNIV - {0}"
definition gf_squares :: "gf3329 set" where "gf_squares = (\<lambda>x. x * x) ` gf_units"

text \<open>The bit of a nonzero x: 1 if its residue is at most (p - 1) / 2 = 1664, i.e. if x is the
  canonical square root of x * x (lemma \<open>gf_bit_iff_canonical_root\<close>).\<close>

definition gf_bit :: "gf3329 \<Rightarrow> bool" where "gf_bit x \<longleftrightarrow> gf_res x \<le> 1664"

lemma rep_gf_range: "0 \<le> rep_gf x" "rep_gf x < 3329"
  using rep_gf[of x] by auto

lemma gf_res_lt: "gf_res x < 3329"
  using rep_gf_range[of x] by (simp add: gf_res_def nat_less_iff)

lemma gf_of_res [simp]: "gf_of (gf_res x) = x"
  by (simp add: gf_of_def gf_res_def rep_gf_range rep_gf_inverse)

lemma gf_res_of: "r < 3329 \<Longrightarrow> gf_res (gf_of r) = r"
  by (simp add: gf_of_def gf_res_def abs_gf_inverse)

lemma gf_res_zero: "gf_res x = 0 \<longleftrightarrow> x = 0"
proof -
  have "gf_res x = 0 \<longleftrightarrow> rep_gf x = 0" using rep_gf_range(1)[of x] by (simp add: gf_res_def)
  also have "\<dots> \<longleftrightarrow> rep_gf x = rep_gf 0" by (simp add: zero_gf3329.rep_eq)
  also have "\<dots> \<longleftrightarrow> x = 0" by (simp add: rep_gf_inject)
  finally show ?thesis .
qed

lemma gf_res_sq: "gf_res (x * x) = mlkem_field.sq (gf_res x)"
  unfolding gf_res_def mlkem_field.sq_def times_gf3329.rep_eq
  using rep_gf_range[of x] by (simp add: nat_mod_distrib nat_mult_distrib)

lemma gf_bit_res: "gf_bit x \<longleftrightarrow> mlkem_field.bit (gf_res x)"
  by (simp add: gf_bit_def mlkem_field.bit_def mlkem_half)

lemma gf_res_units: "gf_res ` gf_units = {1..<3329}"
proof -
  have a: "r \<in> {1..<3329}" if h: "r \<in> gf_res ` gf_units" for r
  proof -
    obtain x where x: "x \<noteq> 0" "r = gf_res x" using h by (auto simp add: gf_units_def)
    then have "r \<noteq> 0" by (simp add: gf_res_zero)
    then show ?thesis using gf_res_lt[of x] x(2) by simp
  qed
  have b: "r \<in> gf_res ` gf_units" if r: "r \<in> {1..<3329}" for r :: nat
  proof -
    have res: "gf_res (gf_of r) = r" using r by (simp add: gf_res_of)
    then have "gf_of r \<noteq> 0" using r gf_res_zero[of "gf_of r"] by auto
    then have "gf_of r \<in> gf_units" by (simp add: gf_units_def)
    then show ?thesis using res by (metis imageI)
  qed
  show ?thesis using a b by blast
qed

lemma inj_gf_res: "inj gf_res"
  by (rule inj_on_inverseI[where g=gf_of]) simp

lemma uniform_gf_units: "map_spmf gf_res (spmf_of_set gf_units) = spmf_of_set {1..<3329}"
proof -
  have "inj_on gf_res gf_units" using inj_gf_res by (rule inj_on_subset) simp
  then show ?thesis by (simp add: gf_res_units)
qed

lemma gf_squares_eq: "gf_squares = gf_of ` mlkem_field.squares"
proof -
  have "gf_of ` mlkem_field.squares = (\<lambda>x. gf_of (mlkem_field.sq (gf_res x))) ` gf_units"
    unfolding mlkem_field.squares_def mlkem_field.units_def gf_res_units[symmetric] by (simp add: image_image)
  also have "\<dots> = gf_squares" by (simp add: gf_squares_def gf_res_sq[symmetric])
  finally show ?thesis by simp
qed

lemma inj_on_gf_of_squares: "inj_on gf_of mlkem_field.squares"
  by (rule inj_on_inverseI[where g=gf_res])
     (auto simp add: mlkem_field.squares_def mlkem_field.sq_def gf_res_of)

lemma uniform_gf_squares: "map_spmf gf_of (spmf_of_set mlkem_field.squares) = spmf_of_set gf_squares"
  by (simp add: inj_on_gf_of_squares gf_squares_eq)

lemma gf_bit_iff_canonical_root:
  assumes "x \<noteq> 0"
  shows "gf_bit x \<longleftrightarrow> gf_res x = mlkem_field.croot (gf_res (x * x))"
proof -
  have "gf_res x \<noteq> 0" using assms by (simp add: gf_res_zero)
  then have "gf_res x \<in> mlkem_field.units" using gf_res_lt[of x] by (simp add: mlkem_field.units_def)
  then show ?thesis using mlkem_field.bit_iff_croot[of "gf_res x"] by (simp add: gf_bit_res gf_res_sq)
qed

text \<open>
  @{thm [source] odd_prime.mpc_keygen_exact} over the field type. The MPC draws k nonzero field
  elements, opens the k squares, and applies any function \<open>kf\<close> to the k bits. The pair (opened
  squares, \<open>kf\<close> of the bits) is distributed as (k independent uniform nonzero squares, \<open>kf\<close> of k
  fair coins), the two components being independent.
\<close>

theorem gf_mpc_keygen_exact:
  "map_spmf (\<lambda>xs. (map (\<lambda>x. x * x) xs, kf (map gf_bit xs))) (iid k (spmf_of_set gf_units))
   = pair_spmf (iid k (spmf_of_set gf_squares)) (map_spmf kf (iid k coin_spmf))"
proof -
  have units: "iid k (spmf_of_set {1..<3329}) = map_spmf (map gf_res) (iid k (spmf_of_set gf_units))"
    by (simp only: iid_map uniform_gf_units)
  have "map_spmf (\<lambda>xs. (map (\<lambda>x. x * x) xs, kf (map gf_bit xs))) (iid k (spmf_of_set gf_units))
      = map_spmf (apfst (map gf_of))
          (map_spmf (\<lambda>rs. (map mlkem_field.sq rs, kf (map mlkem_field.bit rs))) (iid k (spmf_of_set {1..<3329})))"
    unfolding units spmf.map_comp
    by (rule map_spmf_cong[OF refl]) (simp add: o_def gf_res_sq[symmetric] gf_bit_res[symmetric])
  also have "\<dots> = map_spmf (apfst (map gf_of))
          (pair_spmf (iid k (spmf_of_set mlkem_field.squares)) (map_spmf kf (iid k coin_spmf)))"
    using mlkem_field.mpc_keygen_exact[of kf k] by (simp only: mlkem_field.units_def)
  also have "\<dots> = pair_spmf (iid k (spmf_of_set gf_squares)) (map_spmf kf (iid k coin_spmf))"
    by (simp only: pair_map_spmf1[symmetric] iid_map uniform_gf_squares)
  finally show ?thesis .
qed

text \<open>@{thm [source] mlkem768_secret_and_error_exact} over the field type: the 1536 coefficients of
  s and e of ML-KEM-768 are i.i.d. CBD_2 and independent of the 6144 opened squares.\<close>

theorem gf_mlkem768_secret_and_error_exact:
  "map_spmf (\<lambda>xs. (map (\<lambda>x. x * x) xs, cbd_coeffs (map gf_bit xs))) (iid (4 * 1536) (spmf_of_set gf_units))
   = pair_spmf (iid (4 * 1536) (spmf_of_set gf_squares)) (iid 1536 cbd2)"
  using gf_mpc_keygen_exact[of cbd_coeffs "4 * 1536"] by (simp only: iid_cbd)

section \<open>The release game with keys generated from the MPC's bits\<close>

text \<open>
  \<open>rho_gen\<close> is the distribution of the public seed \<open>\<rho>\<close> of one slot (in the deployed system it
  is derived from a beacon and is public; here the seeds of different slots are independent
  draws). \<open>key_of \<rho> bits\<close> is the deterministic map from the seed and \<open>nbits\<close> bits to the key
  pair (ek, secret vector). For ML-KEM-768 it is instantiated below with nbits = 6144 and
  \<open>key_of \<rho> bits = mk \<rho> (cbd_coeffs bits)\<close>. The key generation of the release game is
  \<open>bits_keygen\<close>: \<open>key_of\<close> applied to a seed and fair coins.
\<close>

locale mpc_release =
  fixes rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list"
  assumes mpc_distinct_slots: "distinct slot_list"
    and mpc_slots_nonempty: "slot_list \<noteq> []"
    and mpc_d_less_n: "d < n"
    and mpc_n_le: "n \<le> 3328"
    and mpc_lossless_rho: "lossless_spmf rho_gen"
begin

definition bits_keygen :: "('ek \<times> ('m \<Rightarrow> gf3329)) spmf" where
  "bits_keygen = do { \<rho> \<leftarrow> rho_gen; bs \<leftarrow> iid nbits coin_spmf; return_spmf (key_of \<rho> bs) }"

end

sublocale mpc_release \<subseteq> gf3329_release bits_keygen encaps decaps kem_key_gen n d slot_list
  by unfold_locales
     (simp_all add: mpc_distinct_slots mpc_slots_nonempty mpc_d_less_n mpc_n_le bits_keygen_def
        mpc_lossless_rho lossless_iid)

context mpc_release
begin

text \<open>What the MPC produces for one slot: the opened squares, and the key built from the bits.\<close>

definition sq_gen :: "gf3329 list spmf" where
  "sq_gen = iid nbits (spmf_of_set gf_squares)"

definition mpc_key :: "(gf3329 list \<times> 'ek \<times> ('m \<Rightarrow> gf3329)) spmf" where
  "mpc_key = do {
     \<rho> \<leftarrow> rho_gen;
     xs \<leftarrow> iid nbits (spmf_of_set gf_units);
     return_spmf (map (\<lambda>x. x * x) xs, key_of \<rho> (map gf_bit xs)) }"

text \<open>The key the MPC produces has exactly the distribution \<open>bits_keygen\<close>, and it is independent
  of the opened squares, which are uniform nonzero squares.\<close>

theorem mpc_key_exact: "mpc_key = pair_spmf sq_gen bits_keygen"
proof -
  have "mpc_key = rho_gen \<bind> (\<lambda>\<rho>. map_spmf (\<lambda>xs. (map (\<lambda>x. x * x) xs, key_of \<rho> (map gf_bit xs)))
      (iid nbits (spmf_of_set gf_units)))"
    by (simp add: mpc_key_def map_spmf_conv_bind_spmf)
  also have "\<dots> = rho_gen \<bind> (\<lambda>\<rho>. pair_spmf sq_gen (map_spmf (key_of \<rho>) (iid nbits coin_spmf)))"
    by (simp only: gf_mpc_keygen_exact sq_gen_def)
  also have "\<dots> = rho_gen \<bind> (\<lambda>\<rho>. sq_gen \<bind> (\<lambda>s. iid nbits coin_spmf \<bind> (\<lambda>bs. return_spmf (s, key_of \<rho> bs))))"
    unfolding pair_spmf_alt_def by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = sq_gen \<bind> (\<lambda>s. rho_gen \<bind> (\<lambda>\<rho>. iid nbits coin_spmf \<bind> (\<lambda>bs. return_spmf (s, key_of \<rho> bs))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = pair_spmf sq_gen bits_keygen"
    unfolding pair_spmf_alt_def bits_keygen_def by (simp add: bind_spmf_assoc)
  finally show ?thesis .
qed

text \<open>One slot with its Shamir sharing, and the whole pool: the list of opened squares per
  slot (in the order of \<open>slot_list\<close>) and the key table.\<close>

definition mpc_slot :: "(gf3329 list \<times> 'ek \<times> ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329) list) spmf" where
  "mpc_slot = do {
     (sqs, ek, dk) \<leftarrow> mpc_key;
     sh \<leftarrow> shamir_share (gf_points n) d dk;
     return_spmf (sqs, ek, dk, sh) }"

definition mpc_pool :: "(gf3329 list list \<times> ('slot \<rightharpoonup> ('ek \<times> ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329) list))) spmf" where
  "mpc_pool = map_spmf (\<lambda>zs. (map fst zs, map_of (zip slot_list (map snd zs)))) (iid (length slot_list) mpc_slot)"

lemma mpc_slot_exact: "mpc_slot = pair_spmf sq_gen key_and_shares"
  unfolding mpc_slot_def mpc_key_exact key_and_shares_def pair_spmf_alt_def
  by (simp add: bind_spmf_assoc split_def)

text \<open>The pool the MPC produces is the ideal key-generation functionality of the release game,
  together with independent uniform squares.\<close>

theorem mpc_pool_exact: "mpc_pool = pair_spmf (iid (length slot_list) sq_gen) f_keygen"
proof -
  have "mpc_pool = map_spmf (apsnd (\<lambda>ks. map_of (zip slot_list ks)))
      (map_spmf (\<lambda>zs. (map fst zs, map snd zs)) (iid (length slot_list) (pair_spmf sq_gen key_and_shares)))"
    by (simp add: mpc_pool_def mpc_slot_exact spmf.map_comp o_def)
  also have "\<dots> = pair_spmf (iid (length slot_list) sq_gen) f_keygen"
    by (simp only: iid_pair f_keygen_def pair_map_spmf2)
  finally show ?thesis .
qed

text \<open>
  The release game in which the keys of all slots come out of the MPC's bit generation and the
  adversary is given, before its first query, the opened squares of every slot. The oracle is
  the one of @{const release_game}.
\<close>

definition leak_game :: "bool \<Rightarrow>
    (gf3329 list list \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'm \<Rightarrow> gf3329, 'm \<Rightarrow> gf3329, 'c, 'k) ranswer) gpv) \<Rightarrow> bool spmf" where
  "leak_game b \<A> = do {
     (sqs, K) \<leftarrow> mpc_pool;
     (b', _) \<leftarrow> exec_gpv (game_oracle b None False K) (\<A> sqs) (rinit, Map.empty);
     return_spmf b' }"

definition leak_adv ::
    "(gf3329 list list \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'm \<Rightarrow> gf3329, 'm \<Rightarrow> gf3329, 'c, 'k) ranswer) gpv) \<Rightarrow> real" where
  "leak_adv \<A> = \<bar>spmf (leak_game True \<A>) True - spmf (leak_game False \<A>) True\<bar>"

text \<open>The IND-CCA adversary: sample squares for every slot, then run the release reduction.\<close>

definition leak_reduction ::
    "(gf3329 list list \<Rightarrow> (bool, ('slot, 'c) rquery, ('ek, 'm \<Rightarrow> gf3329, 'm \<Rightarrow> gf3329, 'c, 'k) ranswer) gpv)
     \<Rightarrow> 'ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv" where
  "leak_reduction \<A> ek = do {
     sqs \<leftarrow> lift_spmf (iid (length slot_list) sq_gen);
     release_reduction (\<A> sqs) ek }"

lemma leak_game_release:
  "leak_game b \<A> = iid (length slot_list) sq_gen \<bind> (\<lambda>sqs. release_game b (\<A> sqs))"
  unfolding leak_game_def mpc_pool_exact pair_spmf_alt_def release_game_def guessed_game_def
  by (simp add: bind_spmf_assoc)

lemma cca_game_leak_reduction:
  "cca_game b (leak_reduction \<A>)
   = iid (length slot_list) sq_gen \<bind> (\<lambda>sqs. cca_game b (release_reduction (\<A> sqs)))"
proof -
  define F where "F kp sqs = exec_gpv (cca_oracle b (fst kp) (snd kp)) (release_reduction (\<A> sqs) (fst kp)) None
      \<bind> (\<lambda>x. return_spmf (fst x))" for kp sqs
  have "cca_game b (leak_reduction \<A>) = bits_keygen \<bind> (\<lambda>kp. iid (length slot_list) sq_gen \<bind> (\<lambda>sqs. F kp sqs))"
    by (simp add: cca_game_def leak_reduction_def F_def exec_gpv_bind split_def bind_spmf_assoc map_spmf_conv_bind_spmf)
  also have "\<dots> = iid (length slot_list) sq_gen \<bind> (\<lambda>sqs. bits_keygen \<bind> (\<lambda>kp. F kp sqs))"
    by (rule bind_commute_spmf)
  also have "\<dots> = iid (length slot_list) sq_gen \<bind> (\<lambda>sqs. cca_game b (release_reduction (\<A> sqs)))"
    by (simp add: cca_game_def F_def split_def)
  finally show ?thesis .
qed

text \<open>
  The release theorem with the MPC's key generation: against keys built from square-root bits,
  with every opened square given to the adversary, the release advantage is at most the number
  of slots times the IND-CCA advantage of the KEM whose keys are \<open>key_of\<close> of a seed and fair
  coins.
\<close>

theorem mpc_release_exact:
  "spmf (leak_game True \<A>) True - spmf (leak_game False \<A>) True
   = length slot_list * (spmf (cca_game True (leak_reduction \<A>)) True - spmf (cca_game False (leak_reduction \<A>)) True)"
proof -
  define S where "S = iid (length slot_list) sq_gen"
  define r where "r b sqs = spmf (release_game b (\<A> sqs)) True" for b sqs
  define c where "c b sqs = spmf (cca_game b (release_reduction (\<A> sqs))) True" for b sqs
  have ir: "integrable (measure_spmf S) (r b)" for b
    by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp add: r_def pmf_le_1)
  have ic: "integrable (measure_spmf S) (c b)" for b
    by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp add: c_def pmf_le_1)
  have lr: "spmf (leak_game b \<A>) True = (\<integral>sqs. r b sqs \<partial>measure_spmf S)" for b
    by (simp add: leak_game_release spmf_bind r_def S_def)
  have lc: "spmf (cca_game b (leak_reduction \<A>)) True = (\<integral>sqs. c b sqs \<partial>measure_spmf S)" for b
    by (simp add: cca_game_leak_reduction spmf_bind c_def S_def)
  have pt: "r True sqs - r False sqs = length slot_list * (c True sqs - c False sqs)" for sqs
    unfolding r_def c_def by (rule release_exact)
  have "spmf (leak_game True \<A>) True - spmf (leak_game False \<A>) True
      = (\<integral>sqs. r True sqs - r False sqs \<partial>measure_spmf S)"
    unfolding lr by (simp add: integral_diff ir)
  also have "\<dots> = (\<integral>sqs. length slot_list * (c True sqs - c False sqs) \<partial>measure_spmf S)"
    by (simp only: pt)
  also have "\<dots> = length slot_list * (spmf (cca_game True (leak_reduction \<A>)) True
      - spmf (cca_game False (leak_reduction \<A>)) True)"
    unfolding lc by (simp add: integral_diff ic)
  finally show ?thesis .
qed

theorem mpc_release_secure:
  "leak_adv \<A> \<le> length slot_list * cca_adv (leak_reduction \<A>)"
  unfolding leak_adv_def cca_adv_def mpc_release_exact by (simp add: abs_mult)

end

section \<open>ML-KEM-768\<close>

text \<open>
  For ML-KEM-768 the MPC generates 6144 bits per key, four per CBD_2 coefficient of s and e
  (1536 coefficients). \<open>mk \<rho> se\<close> stands for the rest of K-PKE key generation: expand the matrix
  from \<open>\<rho>\<close>, transform s and e, compute t, output ek = (t, \<open>\<rho>\<close>) and the secret vector
  \<open>\<hat>s\<close> (768 coefficients, so 'm has 768 elements in the intended instance).
\<close>

locale mlkem768_mpc_release =
  mpc_release rho_gen "\<lambda>\<rho> bs. mk \<rho> (cbd_coeffs bs)" "4 * 1536" encaps decaps kem_key_gen n d slot_list
  for rho_gen :: "'rho spmf"
    and mk :: "'rho \<Rightarrow> int list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list"
begin

text \<open>The key generation of the release game is K-PKE key generation with ideal randomness:
  a seed, and 1536 independent CBD_2 coefficients for s and e.\<close>

lemma bits_keygen_cbd:
  "bits_keygen = do { \<rho> \<leftarrow> rho_gen; se \<leftarrow> iid 1536 cbd2; return_spmf (mk \<rho> se) }"
  unfolding bits_keygen_def iid_cbd[symmetric]
  by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)

theorem mlkem768_mpc_release_secure:
  "leak_adv \<A> \<le> length slot_list * cca_adv (leak_reduction \<A>)"
  by (rule mpc_release_secure)

end

text \<open>Both locales have instances (a toy key map, four parties, degree 2, three slots).\<close>

global_interpretation toy_mpc: mpc_release "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps toy_decaps "spmf_of_set UNIV" 4 2 "[0, 1, 2 :: nat]"
  by unfold_locales simp_all

global_interpretation toy768: mlkem768_mpc_release "return_spmf ()"
  "\<lambda>_ se. (of_int (hd se) + 1, \<lambda>_ :: unit. of_int (hd se))"
  toy_encaps toy_decaps "spmf_of_set UNIV" 4 2 "[0, 1, 2 :: nat]"
  by unfold_locales simp_all

end
