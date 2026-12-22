theory KEM_Steps
  imports MLKEM_Keygen
begin

text \<open>
  Two steps between the KEM of the release theorem and ML-KEM as standardized.

  Step A. The release theorem's key generation uses a seed and fair coins. FIPS 203 key
  generation expands a short seed into the seed \<open>\<rho>\<close> and the bits of s and e. The IND-CCA
  advantages of the two differ by at most the advantage of two explicit distinguishers between
  ideal randomness and the expanded seed.

  Step B. The deployed system does not store the implicit-rejection value z; it derives z by a
  hash of (ek, secret vector). With the hash a random oracle, the IND-CCA game of the derived-z
  KEM differs from that of the uniform-z KEM by at most the probability that the adversary
  queries the oracle at (ek, secret vector), plus the probability that its run does not end.
\<close>

section \<open>Step A: the randomness of key generation\<close>

definition dist_adv :: "'x spmf \<Rightarrow> 'x spmf \<Rightarrow> ('x \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "dist_adv p q D = \<bar>spmf (p \<bind> D) True - spmf (q \<bind> D) True\<bar>"

lemma dist_adv_triangle: "dist_adv p r D \<le> dist_adv p q D + dist_adv q r D"
  unfolding dist_adv_def by linarith

lemma dist_adv_same [simp]: "dist_adv p p D = 0"
  by (simp add: dist_adv_def)

context
  fixes kg :: "'r \<Rightarrow> 'ek \<times> 'dk"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
begin

text \<open>The IND-CCA game for the key computed from fixed key-generation randomness r.\<close>

definition cca_run :: "bool \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> 'r \<Rightarrow> bool spmf" where
  "cca_run b \<A> r = kem.cca_game (return_spmf (kg r)) encaps decaps kem_key_gen b \<A>"

lemma cca_game_randomness:
  "kem.cca_game (map_spmf kg p) encaps decaps kem_key_gen b \<A> = p \<bind> cca_run b \<A>"
  by (simp add: kem.cca_game_def cca_run_def[abs_def] bind_map_spmf o_def split_def)

text \<open>If key generation is a deterministic function of randomness drawn from p or from q, the
  two IND-CCA advantages differ by at most the advantages of the distinguishers \<open>cca_run True \<A>\<close>
  and \<open>cca_run False \<A>\<close> between p and q.\<close>

theorem cca_adv_randomness:
  "kem.cca_adv (map_spmf kg p) encaps decaps kem_key_gen \<A>
   \<le> kem.cca_adv (map_spmf kg q) encaps decaps kem_key_gen \<A>
     + dist_adv p q (cca_run True \<A>) + dist_adv p q (cca_run False \<A>)"
  unfolding kem.cca_adv_def cca_game_randomness dist_adv_def by linarith

end

context mpc_release
begin

text \<open>The ideal randomness of one key: a seed and nbits fair coins.\<close>

definition ideal_rand :: "('rho \<times> bool list) spmf" where
  "ideal_rand = pair_spmf rho_gen (iid nbits coin_spmf)"

lemma bits_keygen_ideal: "bits_keygen = map_spmf (\<lambda>(\<rho>, bs). key_of \<rho> bs) ideal_rand"
  by (simp add: bits_keygen_def ideal_rand_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)

text \<open>Seeded key generation: a short seed is drawn from \<open>seed_gen\<close> and expanded by \<open>expand\<close> into
  the seed \<open>\<rho>\<close> and the nbits bits; the key is the same function \<open>key_of\<close> of these. For FIPS 203
  ML-KEM.KeyGen, \<open>seed_gen\<close> is the uniform 32-byte d, and \<open>expand d\<close> is \<open>\<rho>\<close> together with the
  concatenated outputs PRF(\<open>\<sigma>\<close>, 0), ..., PRF(\<open>\<sigma>\<close>, 2k - 1), where (\<open>\<rho>\<close>, \<open>\<sigma>\<close>) = G(d || k).\<close>

definition seeded_keygen :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list) \<Rightarrow> ('ek \<times> ('m \<Rightarrow> gf3329)) spmf" where
  "seeded_keygen seed_gen expand = map_spmf (\<lambda>(\<rho>, bs). key_of \<rho> bs) (map_spmf expand seed_gen)"

text \<open>The pseudorandom-generator advantage of a distinguisher D against \<open>expand\<close>.\<close>

definition prg_adv :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list) \<Rightarrow> ('rho \<times> bool list \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "prg_adv seed_gen expand D = dist_adv ideal_rand (map_spmf expand seed_gen) D"

text \<open>The distinguisher: build the key from the given randomness and run the IND-CCA game with
  bit b against \<open>\<A>\<close>.\<close>

definition keygen_distinguisher ::
    "bool \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> 'rho \<times> bool list \<Rightarrow> bool spmf" where
  "keygen_distinguisher b \<A> = cca_run (\<lambda>(\<rho>, bs). key_of \<rho> bs) encaps decaps kem_key_gen b \<A>"

text \<open>IND-CCA with keys from ideal randomness reduces to IND-CCA with seeded key generation and
  the pseudorandomness of the expansion.\<close>

theorem seeded_keygen_step:
  "cca_adv \<A> \<le> kem.cca_adv (seeded_keygen seed_gen expand) encaps decaps kem_key_gen \<A>
     + prg_adv seed_gen expand (keygen_distinguisher True \<A>)
     + prg_adv seed_gen expand (keygen_distinguisher False \<A>)"
  unfolding bits_keygen_ideal seeded_keygen_def prg_adv_def keygen_distinguisher_def
  by (rule cca_adv_randomness)

text \<open>The release theorem against the MPC's keys and squares, in terms of the IND-CCA advantage
  of the KEM with seeded key generation.\<close>

theorem mpc_release_secure_seeded:
  "leak_adv \<A> \<le> length slot_list *
     (kem.cca_adv (seeded_keygen seed_gen expand) encaps decaps kem_key_gen (leak_reduction \<A>)
      + prg_adv seed_gen expand (keygen_distinguisher True (leak_reduction \<A>))
      + prg_adv seed_gen expand (keygen_distinguisher False (leak_reduction \<A>)))"
proof -
  have "leak_adv \<A> \<le> length slot_list * cca_adv (leak_reduction \<A>)" by (rule mpc_release_secure)
  also have "\<dots> \<le> length slot_list *
     (kem.cca_adv (seeded_keygen seed_gen expand) encaps decaps kem_key_gen (leak_reduction \<A>)
      + prg_adv seed_gen expand (keygen_distinguisher True (leak_reduction \<A>))
      + prg_adv seed_gen expand (keygen_distinguisher False (leak_reduction \<A>)))"
    by (rule mult_left_mono[OF seeded_keygen_step]) simp
  finally show ?thesis .
qed

text \<open>
  The expansion of FIPS 203 has two parts: G maps the seed to (\<open>\<rho>\<close>, \<open>\<sigma>\<close>), and \<open>xof \<sigma>\<close> is the
  concatenation of the PRF outputs under \<open>\<sigma>\<close> at the fixed counters. The pseudorandom-generator
  advantage splits accordingly: G against an independent (\<open>\<rho>\<close>, \<open>\<sigma>\<close>), and the PRF outputs under
  a random \<open>\<sigma>\<close> against fair coins.
\<close>

lemma prg_adv_two_step:
  fixes G :: "'seed \<Rightarrow> 'rho \<times> 'sigma" and xof :: "'sigma \<Rightarrow> bool list" and sigma_gen :: "'sigma spmf"
  shows "prg_adv seed_gen (\<lambda>s. (fst (G s), xof (snd (G s)))) D
    \<le> dist_adv (pair_spmf rho_gen sigma_gen) (map_spmf G seed_gen) (\<lambda>x. D (fst x, xof (snd x)))
      + dist_adv (iid nbits coin_spmf) (map_spmf xof sigma_gen) (\<lambda>bs. rho_gen \<bind> (\<lambda>\<rho>. D (\<rho>, bs)))"
proof -
  define mid where "mid = map_spmf (\<lambda>x. (fst x, xof (snd x))) (pair_spmf rho_gen sigma_gen)"
  have e1: "ideal_rand \<bind> D = iid nbits coin_spmf \<bind> (\<lambda>bs. rho_gen \<bind> (\<lambda>\<rho>. D (\<rho>, bs)))"
  proof -
    have "ideal_rand \<bind> D = rho_gen \<bind> (\<lambda>\<rho>. iid nbits coin_spmf \<bind> (\<lambda>bs. D (\<rho>, bs)))"
      by (simp add: ideal_rand_def pair_spmf_alt_def bind_spmf_assoc)
    also have "\<dots> = iid nbits coin_spmf \<bind> (\<lambda>bs. rho_gen \<bind> (\<lambda>\<rho>. D (\<rho>, bs)))"
      by (rule bind_commute_spmf)
    finally show ?thesis .
  qed
  have e2: "mid \<bind> D = map_spmf xof sigma_gen \<bind> (\<lambda>bs. rho_gen \<bind> (\<lambda>\<rho>. D (\<rho>, bs)))"
  proof -
    have "mid \<bind> D = rho_gen \<bind> (\<lambda>\<rho>. sigma_gen \<bind> (\<lambda>\<sigma>. D (\<rho>, xof \<sigma>)))"
      by (simp add: mid_def pair_spmf_alt_def bind_spmf_assoc map_spmf_conv_bind_spmf)
    also have "\<dots> = sigma_gen \<bind> (\<lambda>\<sigma>. rho_gen \<bind> (\<lambda>\<rho>. D (\<rho>, xof \<sigma>)))"
      by (rule bind_commute_spmf)
    also have "\<dots> = map_spmf xof sigma_gen \<bind> (\<lambda>bs. rho_gen \<bind> (\<lambda>\<rho>. D (\<rho>, bs)))"
      by (simp add: bind_map_spmf o_def)
    finally show ?thesis .
  qed
  have e3: "map_spmf (\<lambda>s. (fst (G s), xof (snd (G s)))) seed_gen \<bind> D
      = map_spmf G seed_gen \<bind> (\<lambda>x. D (fst x, xof (snd x)))"
    by (simp add: bind_map_spmf o_def)
  have e4: "pair_spmf rho_gen sigma_gen \<bind> (\<lambda>x. D (fst x, xof (snd x))) = mid \<bind> D"
    by (simp add: mid_def bind_map_spmf o_def)
  have m: "spmf (pair_spmf rho_gen sigma_gen \<bind> (\<lambda>x. D (fst x, xof (snd x)))) True
      = spmf (map_spmf xof sigma_gen \<bind> (\<lambda>bs. rho_gen \<bind> (\<lambda>\<rho>. D (\<rho>, bs)))) True"
    by (simp only: e4 e2)
  show ?thesis
    unfolding prg_adv_def dist_adv_def e1 e3 using m by linarith
qed

end

section \<open>Step B: z derived from (ek, secret vector) by a random oracle\<close>

lemma ord_spmf_mapI:
  assumes "ord_spmf (=) p q"
  shows "ord_spmf (=) (map_spmf f p) (map_spmf f q)"
  unfolding map_spmf_conv_bind_spmf using assms by (rule ord_spmf_bindI) simp

lemma weight_split:
  "weight_spmf p = measure (measure_spmf p) {x. P x} + measure (measure_spmf p) {x. \<not> P x}"
proof -
  have "measure (measure_spmf p) ({x. P x} \<union> {x. \<not> P x})
      = measure (measure_spmf p) {x. P x} + measure (measure_spmf p) {x. \<not> P x}"
    by (rule measure_spmf.finite_measure_Union) auto
  moreover have "{x. P x} \<union> {x. \<not> P x} = UNIV" by auto
  ultimately show ?thesis by (simp add: weight_spmf_def)
qed

lemma ord_spmf_diff_weight:
  assumes "ord_spmf (=) p q"
  shows "spmf q x - spmf p x \<le> weight_spmf q - weight_spmf p"
proof -
  have m: "weight_spmf r = spmf r x + measure (measure_spmf r) {y. y \<noteq> x}" for r :: "'a spmf"
    using weight_split[of r "\<lambda>y. y = x"] by (simp add: spmf_conv_measure_spmf)
  have "measure (measure_spmf p) {y. y \<noteq> x} \<le> measure (measure_spmf q) {y. y \<noteq> x}"
    using assms by (rule ord_spmf_eqD_measure)
  then show ?thesis using m[of p] m[of q] by simp
qed

text \<open>A lazily sampled random oracle with outputs drawn from \<open>zgen\<close>.\<close>

definition ro :: "'z spmf \<Rightarrow> ('x \<rightharpoonup> 'z) \<Rightarrow> 'x \<Rightarrow> ('z \<times> ('x \<rightharpoonup> 'z)) spmf" where
  "ro zgen T x = (case T x of Some y \<Rightarrow> return_spmf (y, T)
                  | None \<Rightarrow> map_spmf (\<lambda>y. (y, T(x \<mapsto> y))) zgen)"

text \<open>An oracle that fails on the query \<open>Inr x\<close> and otherwise behaves as Q.\<close>

definition stop_at :: "'x \<Rightarrow> ('s \<Rightarrow> 'q + 'x \<Rightarrow> 'r spmf) \<Rightarrow> 's \<Rightarrow> 'q + 'x \<Rightarrow> 'r spmf" where
  "stop_at x Q s q = (if q = Inr x then return_pmf None else Q s q)"

lemma stop_le: "ord_spmf (=) (exec_gpv (stop_at x Q) \<A> s) (exec_gpv Q \<A> s)"
  by (rule ord_spmf_exec_gpv) (simp add: stop_at_def)

text \<open>
  \<open>decaps_z ek sk z c\<close> is decapsulation with the secret vector sk and the implicit-rejection
  value z given separately (for ML-KEM, Decaps with dk = sk || ek || H(ek) || z).
  The uniform-z KEM is the standard one: z is drawn at key generation and is part of the
  decapsulation key. In the derived-z KEM, z = H(ek, sk) for a random oracle H that the adversary
  can also query.
\<close>

locale kem_derived_z =
  fixes keygen :: "('ek \<times> 'sk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> 'sk \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and zgen :: "'z spmf"
begin

definition keygen_z :: "('ek \<times> 'sk \<times> 'z) spmf" where
  "keygen_z = do { (ek, sk) \<leftarrow> keygen; z \<leftarrow> zgen; return_spmf (ek, sk, z) }"

definition decaps_pair :: "'ek \<Rightarrow> 'sk \<times> 'z \<Rightarrow> 'c \<Rightarrow> 'k option" where
  "decaps_pair ek dk c = decaps_z ek (fst dk) (snd dk) c"

abbreviation uz_oracle :: "bool \<Rightarrow> 'ek \<Rightarrow> 'sk \<times> 'z \<Rightarrow> 'c option \<Rightarrow> 'c cca_call \<Rightarrow> (('c, 'k) cca_ret \<times> 'c option) spmf" where
  "uz_oracle \<equiv> kem.cca_oracle encaps decaps_pair kem_key_gen"

text \<open>The oracle of the random-oracle games. A query \<open>Inl q\<close> is an IND-CCA query, answered with
  the key (ek, sk, z); a query \<open>Inr x\<close> is a hash query. The state is the oracle's table and the
  challenge ciphertext.\<close>

fun rom_oracle :: "bool \<Rightarrow> 'ek \<Rightarrow> 'sk \<Rightarrow> 'z \<Rightarrow> ('ek \<times> 'sk \<rightharpoonup> 'z) \<times> 'c option \<Rightarrow> 'c cca_call + 'ek \<times> 'sk \<Rightarrow>
    ((('c, 'k) cca_ret + 'z) \<times> ('ek \<times> 'sk \<rightharpoonup> 'z) \<times> 'c option) spmf" where
  "rom_oracle b ek sk z (T, cs) (Inl q) = map_spmf (\<lambda>(r, cs'). (Inl r, T, cs')) (uz_oracle b ek (sk, z) cs q)"
| "rom_oracle b ek sk z (T, cs) (Inr x) = map_spmf (\<lambda>(y, T'). (Inr y, T', cs)) (ro zgen T x)"

text \<open>Derived z: z is the oracle's value at (ek, sk), computed at key generation.\<close>

definition rom_cca_derived ::
    "bool \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> 'sk, ('c, 'k) cca_ret + 'z) gpv) \<Rightarrow> bool spmf" where
  "rom_cca_derived b \<A> = do {
     (ek, sk) \<leftarrow> keygen;
     (z, T) \<leftarrow> ro zgen Map.empty (ek, sk);
     map_spmf fst (exec_gpv (rom_oracle b ek sk z) (\<A> ek) (T, None)) }"

text \<open>Uniform z: z is drawn independently of the oracle. The run returns the adversary's output
  and whether the oracle was queried at (ek, sk).\<close>

definition rom_uniform_run ::
    "bool \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> 'sk, ('c, 'k) cca_ret + 'z) gpv) \<Rightarrow> (bool \<times> bool) spmf" where
  "rom_uniform_run b \<A> = do {
     (ek, sk) \<leftarrow> keygen;
     z \<leftarrow> zgen;
     map_spmf (\<lambda>(b', T, cs). (b', (ek, sk) \<in> dom T)) (exec_gpv (rom_oracle b ek sk z) (\<A> ek) (Map.empty, None)) }"

definition rom_cca_uniform ::
    "bool \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> 'sk, ('c, 'k) cca_ret + 'z) gpv) \<Rightarrow> bool spmf" where
  "rom_cca_uniform b \<A> = map_spmf fst (rom_uniform_run b \<A>)"

text \<open>The key-recovery term: the probability that, in the uniform-z game, the adversary queries
  the oracle at (ek, sk).\<close>

definition rom_hit :: "bool \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> 'sk, ('c, 'k) cca_ret + 'z) gpv) \<Rightarrow> real" where
  "rom_hit b \<A> = measure (measure_spmf (rom_uniform_run b \<A>)) {x. snd x}"

lemma ro_empty: "ro zgen Map.empty x = map_spmf (\<lambda>z. (z, [x \<mapsto> z])) zgen"
  by (simp add: ro_def)

text \<open>Until the oracle is queried at x = (ek, sk), the two games run identically: the table of
  the derived game is the table of the uniform game with the entry x \<mapsto> z added.\<close>

lemma stop_bisim:
  "map_spmf fst (exec_gpv (stop_at x (rom_oracle b (fst x) (snd x) z)) \<A> ([x \<mapsto> z], None))
   = map_spmf fst (exec_gpv (stop_at x (rom_oracle b (fst x) (snd x) z)) \<A> (Map.empty, None))"
proof -
  define X where "X = (\<lambda>(s1 :: ('ek \<times> 'sk \<rightharpoonup> 'z) \<times> 'c option) (s2 :: ('ek \<times> 'sk \<rightharpoonup> 'z) \<times> 'c option).
      snd s1 = snd s2 \<and> fst s1 = (fst s2)(x \<mapsto> z) \<and> x \<notin> dom (fst s2))"
  define Q where "Q = stop_at x (rom_oracle b (fst x) (snd x) z)"
  have step: "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> X s1' s2') (Q s1 q) (Q s2 q)" if "X s1 s2" for s1 s2 q
  proof -
    obtain T cs where s2: "s2 = (T, cs)" and s1: "s1 = (T(x \<mapsto> z), cs)" and nx: "x \<notin> dom T"
      using \<open>X s1 s2\<close> by (cases s1; cases s2) (auto simp add: X_def)
    show ?thesis
    proof (cases q)
      case (Inl q')
      show ?thesis unfolding Inl s1 s2 Q_def
        by (auto simp add: stop_at_def spmf_rel_map X_def nx split_def intro!: rel_spmf_reflI)
    next
      case (Inr y)
      show ?thesis
      proof (cases "y = x")
        case True then show ?thesis unfolding Inr Q_def by (simp add: stop_at_def)
      next
        case False
        then have xy: "x \<noteq> y" by simp
        show ?thesis
        proof (cases "T y")
          case None
          then show ?thesis unfolding Inr s1 s2 Q_def using False xy nx
            by (auto simp add: stop_at_def ro_def spmf_rel_map X_def split_def fun_upd_twist intro!: rel_spmf_reflI)
        next
          case (Some v)
          then show ?thesis unfolding Inr s1 s2 Q_def using False xy nx
            by (simp add: stop_at_def ro_def X_def)
        qed
      qed
    qed
  qed
  have init: "X ([x \<mapsto> z], None) (Map.empty, None)" by (simp add: X_def)
  have "rel_spmf (\<lambda>(a, s1') (b', s2'). a = b' \<and> X s1' s2')
      (exec_gpv Q \<A> ([x \<mapsto> z], None)) (exec_gpv Q \<A> (Map.empty, None))"
    using init step by (rule exec_gpv_oracle_bisim')
  then have "rel_spmf (=) (map_spmf fst (exec_gpv Q \<A> ([x \<mapsto> z], None))) (map_spmf fst (exec_gpv Q \<A> (Map.empty, None)))"
    unfolding spmf_rel_map by (rule rel_spmf_mono) auto
  then show ?thesis by (simp add: spmf_rel_eq Q_def)
qed

text \<open>The stopped uniform game is the uniform game restricted to the runs in which the oracle
  was not queried at x.\<close>

lemma stop_uniform:
  "exec_gpv (stop_at x (rom_oracle b ek sk z)) \<A> (Map.empty, None)
   = exec_gpv (rom_oracle b ek sk z) \<A> (Map.empty, None) \<bind> keep (\<lambda>(a, s'). x \<notin> dom (fst s'))"
proof -
  have step: "stop_at x (rom_oracle b ek sk z) s q
      = rom_oracle b ek sk z s q \<bind> keep (\<lambda>(y, s'). x \<notin> dom (fst s'))" if "x \<notin> dom (fst s)" for s q
  proof -
    obtain T cs where s: "s = (T, cs)" by (cases s)
    have nx: "T x = None" using that by (simp add: s domIff)
    show ?thesis
    proof (cases q)
      case (Inl q')
      show ?thesis unfolding Inl s
        by (simp add: stop_at_def keep_def split_def nx domIff map_spmf_conv_bind_spmf bind_spmf_assoc)
    next
      case (Inr y)
      show ?thesis
      proof (cases "y = x")
        case True
        show ?thesis unfolding Inr s True
          by (simp add: stop_at_def ro_def nx keep_def bind_map_spmf o_def)
      next
        case False
        then have xy: "x \<noteq> y" by simp
        show ?thesis unfolding Inr s using False xy nx
          by (cases "T y") (simp_all add: stop_at_def ro_def keep_def domIff map_spmf_conv_bind_spmf bind_spmf_assoc)
      qed
    qed
  qed
  have sticky: "x \<in> dom (fst s')" if "x \<in> dom (fst s)" "(y, s') \<in> set_spmf (rom_oracle b ek sk z s q)" for s q y s'
  proof -
    obtain T cs where s: "s = (T, cs)" by (cases s)
    show ?thesis using that unfolding s
      by (cases q) (auto simp add: ro_def split: option.split_asm)
  qed
  show ?thesis
    apply (rule exec_gpv_stop[where bad="\<lambda>s. x \<in> dom (fst s)"])
      apply (erule step)
     apply (erule (1) sticky)
    apply simp
    done
qed

text \<open>
  The derived-z step. In the random-oracle model, the probability that the adversary outputs
  True in the IND-CCA game of the derived-z KEM differs from that in the game of the uniform-z
  KEM by at most the probability that it queries the oracle at (ek, sk) in the uniform-z game,
  plus the probability that the uniform-z game does not end. No assumption is made.
\<close>

theorem derived_z_step:
  "\<bar>spmf (rom_cca_derived b \<A>) True - spmf (rom_cca_uniform b \<A>) True\<bar>
   \<le> rom_hit b \<A> + (1 - weight_spmf (rom_cca_uniform b \<A>))"
proof -
  define Q where "Q kp z = rom_oracle b (fst kp) (snd kp) z" for kp :: "'ek \<times> 'sk" and z
  define Dk where "Dk kp z = exec_gpv (Q kp z) (\<A> (fst kp)) ([kp \<mapsto> z], None)" for kp z
  define Uk where "Uk kp z = exec_gpv (Q kp z) (\<A> (fst kp)) (Map.empty, None)" for kp z
  define Sk where "Sk kp z = exec_gpv (stop_at kp (Q kp z)) (\<A> (fst kp)) (Map.empty, None)" for kp z
  define St where "St = keygen \<bind> (\<lambda>kp. zgen \<bind> (\<lambda>z. map_spmf fst (Sk kp z)))"
  define hitf where "hitf kp = (\<lambda>x :: bool \<times> ('ek \<times> 'sk \<rightharpoonup> 'z) \<times> 'c option. (fst x, kp \<in> dom (fst (snd x))))" for kp :: "'ek \<times> 'sk"
  have d: "rom_cca_derived b \<A> = keygen \<bind> (\<lambda>kp. zgen \<bind> (\<lambda>z. map_spmf fst (Dk kp z)))"
    by (simp add: rom_cca_derived_def ro_empty Dk_def Q_def bind_map_spmf o_def split_def)
  have r: "rom_uniform_run b \<A> = keygen \<bind> (\<lambda>kp. zgen \<bind> (\<lambda>z. map_spmf (hitf kp) (Uk kp z)))"
    by (simp add: rom_uniform_run_def Uk_def Q_def hitf_def split_def)
  have u: "rom_cca_uniform b \<A> = keygen \<bind> (\<lambda>kp. zgen \<bind> (\<lambda>z. map_spmf fst (Uk kp z)))"
    by (simp add: rom_cca_uniform_def r map_bind_spmf o_def spmf.map_comp hitf_def)
  have k1: "ord_spmf (=) (map_spmf fst (Sk kp z)) (map_spmf fst (Dk kp z))" for kp z
  proof -
    have eq: "map_spmf fst (Sk kp z) = map_spmf fst (exec_gpv (stop_at kp (Q kp z)) (\<A> (fst kp)) ([kp \<mapsto> z], None))"
      unfolding Sk_def Q_def by (rule stop_bisim[symmetric])
    show ?thesis unfolding eq Dk_def by (rule ord_spmf_mapI) (rule stop_le)
  qed
  have k2: "ord_spmf (=) (map_spmf fst (Sk kp z)) (map_spmf fst (Uk kp z))" for kp z
    unfolding Sk_def Uk_def by (rule ord_spmf_mapI) (rule stop_le)
  have le_d: "ord_spmf (=) St (rom_cca_derived b \<A>)"
    unfolding St_def d by (intro ord_spmf_bind_reflI k1)
  have le_u: "ord_spmf (=) St (rom_cca_uniform b \<A>)"
    unfolding St_def u by (intro ord_spmf_bind_reflI k2)
  have pt: "map_spmf fst (Sk kp z) = map_spmf fst (map_spmf (hitf kp) (Uk kp z) \<bind> keep (\<lambda>x. \<not> snd x))" for kp z
  proof -
    have sk: "Sk kp z = Uk kp z \<bind> keep (\<lambda>(a, s'). kp \<notin> dom (fst s'))"
      unfolding Sk_def Uk_def Q_def by (rule stop_uniform)
    show ?thesis
      unfolding sk map_spmf_conv_bind_spmf bind_spmf_assoc
      by (rule bind_spmf_cong[OF refl]) (auto simp add: keep_def hitf_def)
  qed
  have St2: "St = map_spmf fst (rom_uniform_run b \<A> \<bind> keep (\<lambda>x. \<not> snd x))"
    unfolding St_def pt r by (simp add: map_bind_spmf bind_spmf_assoc o_def)
  have wSt: "weight_spmf St = measure (measure_spmf (rom_uniform_run b \<A>)) {x. \<not> snd x}"
  proof -
    have "weight_spmf St = weight_spmf (rom_uniform_run b \<A> \<upharpoonleft> {x. \<not> snd x})"
      by (simp add: St2 restrict_conv_keep)
    also have "\<dots> = measure (measure_spmf (rom_uniform_run b \<A>)) {x. \<not> snd x}"
      by (simp add: weight_spmf_def)
    finally show ?thesis .
  qed
  have W: "weight_spmf (rom_cca_uniform b \<A>) = rom_hit b \<A> + measure (measure_spmf (rom_uniform_run b \<A>)) {x. \<not> snd x}"
    unfolding rom_cca_uniform_def rom_hit_def using weight_split[of "rom_uniform_run b \<A>" snd] by simp
  have a1: "spmf St True \<le> spmf (rom_cca_derived b \<A>) True" using le_d by (rule ord_spmf_eq_leD)
  have a2: "spmf (rom_cca_derived b \<A>) True - spmf St True \<le> weight_spmf (rom_cca_derived b \<A>) - weight_spmf St"
    using le_d by (rule ord_spmf_diff_weight)
  have b1: "spmf St True \<le> spmf (rom_cca_uniform b \<A>) True" using le_u by (rule ord_spmf_eq_leD)
  have b2: "spmf (rom_cca_uniform b \<A>) True - spmf St True \<le> weight_spmf (rom_cca_uniform b \<A>) - weight_spmf St"
    using le_u by (rule ord_spmf_diff_weight)
  have w1: "weight_spmf (rom_cca_derived b \<A>) \<le> 1" by (rule weight_spmf_le_1)
  have w2: "weight_spmf (rom_cca_uniform b \<A>) \<le> 1" by (rule weight_spmf_le_1)
  show ?thesis using a1 a2 b1 b2 w1 w2 wSt W by linarith
qed

subsection \<open>The uniform-z game is the standard-model game\<close>

text \<open>In the uniform-z game the oracle is independent of the key, so the adversary can run it
  itself. \<open>with_ro \<A>\<close> is that standard-model adversary; it returns \<open>\<A>\<close>'s output and the table of
  hash queries. \<open>sim_ro \<A>\<close> returns only the output.\<close>

definition ro_callee :: "('ek \<times> 'sk \<rightharpoonup> 'z) \<Rightarrow> 'c cca_call + 'ek \<times> 'sk \<Rightarrow>
    ((('c, 'k) cca_ret + 'z) \<times> ('ek \<times> 'sk \<rightharpoonup> 'z), 'c cca_call, ('c, 'k) cca_ret) gpv" where
  "ro_callee T q = (case q of
       Inl q' \<Rightarrow> Pause q' (\<lambda>r. Done (Inl r, T))
     | Inr x \<Rightarrow> lift_spmf (map_spmf (\<lambda>(y, T'). (Inr y, T')) (ro zgen T x)))"

definition with_ro :: "('ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> 'sk, ('c, 'k) cca_ret + 'z) gpv) \<Rightarrow> 'ek \<Rightarrow>
    (bool \<times> ('ek \<times> 'sk \<rightharpoonup> 'z), 'c cca_call, ('c, 'k) cca_ret) gpv" where
  "with_ro \<A> ek = inline ro_callee (\<A> ek) Map.empty"

definition sim_ro :: "('ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> 'sk, ('c, 'k) cca_ret + 'z) gpv) \<Rightarrow> 'ek \<Rightarrow>
    (bool, 'c cca_call, ('c, 'k) cca_ret) gpv" where
  "sim_ro \<A> ek = with_ro \<A> ek \<bind> (\<lambda>(b', T). Done b')"

lemma rom_oracle_composite:
  "(\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv (uz_oracle b ek dk) (ro_callee s' y) s))
   = rom_oracle b ek (fst dk) (snd dk)"
proof -
  have *: "map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv (uz_oracle b ek dk) (ro_callee T y) cs)
      = rom_oracle b ek (fst dk) (snd dk) (T, cs) y" for T cs y
    by (cases y) (simp_all add: ro_callee_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  show ?thesis by (simp add: fun_eq_iff *)
qed

lemma exec_with_ro:
  "exec_gpv (uz_oracle b ek dk) (with_ro \<A> ek) None
   = map_spmf (\<lambda>(x, s', s). ((x, s'), s)) (exec_gpv (rom_oracle b ek (fst dk) (snd dk)) (\<A> ek) (Map.empty, None))"
  unfolding with_ro_def exec_gpv_inline rom_oracle_composite ..

text \<open>The uniform-z random-oracle run is a run of the standard IND-CCA game of the uniform-z KEM
  against \<open>with_ro \<A>\<close>; the key-recovery event is that the returned table contains (ek, sk).\<close>

theorem rom_uniform_run_std:
  "rom_uniform_run b \<A> = do {
     (ek, sk, z) \<leftarrow> keygen_z;
     ((b', T), _) \<leftarrow> exec_gpv (uz_oracle b ek (sk, z)) (with_ro \<A> ek) None;
     return_spmf (b', (ek, sk) \<in> dom T) }"
  by (simp add: rom_uniform_run_def keygen_z_def exec_with_ro bind_spmf_assoc split_def bind_map_spmf o_def
      map_spmf_conv_bind_spmf)

theorem rom_cca_uniform_std:
  "rom_cca_uniform b \<A> = kem.cca_game keygen_z encaps decaps_pair kem_key_gen b (sim_ro \<A>)"
  by (simp add: rom_cca_uniform_def rom_uniform_run_std kem.cca_game_def sim_ro_def exec_gpv_bind
      map_spmf_conv_bind_spmf bind_spmf_assoc split_def)

text \<open>The derived-z KEM in the random-oracle model against the standard uniform-z KEM: the
  IND-CCA difference grows by at most the two key-recovery terms.\<close>

theorem derived_z_cca:
  "\<bar>spmf (rom_cca_derived True \<A>) True - spmf (rom_cca_derived False \<A>) True\<bar>
   \<le> kem.cca_adv keygen_z encaps decaps_pair kem_key_gen (sim_ro \<A>)
     + (rom_hit True \<A> + (1 - weight_spmf (rom_cca_uniform True \<A>)))
     + (rom_hit False \<A> + (1 - weight_spmf (rom_cca_uniform False \<A>)))"
proof -
  have "\<bar>spmf (rom_cca_derived True \<A>) True - spmf (rom_cca_derived False \<A>) True\<bar>
      \<le> \<bar>spmf (rom_cca_uniform True \<A>) True - spmf (rom_cca_uniform False \<A>) True\<bar>
        + (rom_hit True \<A> + (1 - weight_spmf (rom_cca_uniform True \<A>)))
        + (rom_hit False \<A> + (1 - weight_spmf (rom_cca_uniform False \<A>)))"
    using derived_z_step[of True \<A>] derived_z_step[of False \<A>] by linarith
  then show ?thesis by (simp only: kem.cca_adv_def rom_cca_uniform_std)
qed

end

text \<open>An instance (the toy KEM of \<open>GF3329\<close> with a boolean z).\<close>

global_interpretation toy_rom: kem_derived_z toy_keygen toy_encaps
  "\<lambda>ek s z c. if z then toy_decaps ek s c else None" "spmf_of_set UNIV" coin_spmf .

section \<open>The deployed shape: only the secret vector is shared, z is a function of (ek, vector)\<close>

text \<open>
  The deployed system shares only \<open>\<hat>s\<close> and computes z = hz ek \<open>\<hat>s\<close> (a hash) whenever it
  decapsulates. For any fixed function \<open>hz\<close> this is an instance of the release theorem: the KEM
  on the right-hand side is the one whose decapsulation derives z this way. With \<open>hz\<close> a random
  oracle, @{thm [source] kem_derived_z.derived_z_cca} relates the IND-CCA game of that KEM to the
  one of the uniform-z KEM for adversaries that access \<open>hz\<close> by queries.
\<close>

locale mlkem768_derived_z_release =
  mlkem768_mpc_release rho_gen mk encaps "\<lambda>ek s. decaps_z ek s (hz ek s)" kem_key_gen n d slot_list
  for rho_gen :: "'rho spmf"
    and mk :: "'rho \<Rightarrow> int list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and hz :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list"
begin

theorem derived_z_release_secure:
  "leak_adv \<A> \<le> length slot_list *
     kem.cca_adv bits_keygen encaps (\<lambda>ek s. decaps_z ek s (hz ek s)) kem_key_gen (leak_reduction \<A>)"
  by (rule mpc_release_secure)

end

global_interpretation toy_dz: mlkem768_derived_z_release "return_spmf ()"
  "\<lambda>_ se. (of_int (hd se) + 1, \<lambda>_ :: unit. of_int (hd se))"
  toy_encaps "\<lambda>ek s z c. if z then toy_decaps ek s c else None" "\<lambda>ek s. ek = s () + 1"
  "spmf_of_set UNIV" 4 2 "[0, 1, 2 :: nat]"
  by unfold_locales simp_all

end
