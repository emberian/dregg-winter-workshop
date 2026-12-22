theory ROM_Release
  imports Random_Function
begin

text \<open>
  The release game in the random-oracle model, and its reduction to the IND-CCA game of the
  KEM with a uniform implicit-rejection value z.

  The deployed system shares only the secret vector and computes z = H(ek, vector) whenever it
  decapsulates. Here H is a random function on pairs (ek, vector), drawn once; every slot's
  decapsulation uses it, and the adversary may query it at any point, at any time. The theorem
  bounds the release advantage by the number of slots times the sum of
  (1) the IND-CCA advantage, against the KEM whose z is drawn uniformly at key generation, of
      an explicit adversary that answers hash queries by lazy sampling, and
  (2) for each challenge bit, the probability that this adversary's table of hash queries
      contains the challenge key (ek, vector) (key recovery under chosen-ciphertext attack),
      and the probability that the IND-CCA game against it does not end.

  Modelling hypothesis (domain separation). H is an oracle of its own: \<open>mk\<close>, \<open>encaps\<close> and
  \<open>decaps_z\<close> are fixed functions that do not depend on it. This matches the implementation
  only if the function (ek, vector) \<mapsto> SHAKE256("pqtr/mpc/v2/z" || ek || ByteEncode12(vector))
  may be treated as independent of the hash functions inside ML-KEM (SHA3-256, SHA3-512,
  SHAKE128, and SHAKE256 as J and as the PRF). The theorem says nothing if those functions are
  modelled as one oracle that the tagged inputs do not separate from ML-KEM's own inputs.
\<close>

section \<open>Key recovery under chosen-ciphertext attack\<close>

context kem_derived_z
begin

text \<open>A standard-model game for the uniform-z KEM: the adversary has the IND-CCA oracle (with
  challenge bit b) and outputs a table; it wins if the table is defined at (ek, sk).\<close>

definition kr_game :: "bool \<Rightarrow> ('ek \<Rightarrow> ('a \<times> ('ek \<times> 'sk \<rightharpoonup> 'z), 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> bool spmf" where
  "kr_game b \<A> = do {
     (ek, sk, z) \<leftarrow> keygen_z;
     ((a, T), _) \<leftarrow> exec_gpv (uz_oracle b ek (sk, z)) (\<A> ek) None;
     return_spmf ((ek, sk) \<in> dom T) }"

definition kr_adv :: "bool \<Rightarrow> ('ek \<Rightarrow> ('a \<times> ('ek \<times> 'sk \<rightharpoonup> 'z), 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> real" where
  "kr_adv b \<A> = spmf (kr_game b \<A>) True"

lemma rom_hit_kr: "rom_hit b \<A> = kr_adv b (with_ro \<A>)"
proof -
  have m: "map_spmf snd (rom_uniform_run b \<A>) = kr_game b (with_ro \<A>)"
    unfolding rom_uniform_run_std kr_game_def
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  have "rom_hit b \<A> = spmf (map_spmf snd (rom_uniform_run b \<A>)) True"
    unfolding rom_hit_def spmf_map
    by (rule arg_cong[where f="measure (measure_spmf (rom_uniform_run b \<A>))"]) auto
  then show ?thesis by (simp add: m kr_adv_def)
qed

end

section \<open>Giving up without failing\<close>

text \<open>\<open>soft p s\<close> runs p; where p fails it returns a refusal with the old state and a raised
  flag.\<close>

definition soft :: "(('ek, 'dk, 'sh, 'c, 'k) ranswer \<times> 's) spmf \<Rightarrow> 's \<Rightarrow> (('ek, 'dk, 'sh, 'c, 'k) ranswer \<times> 's \<times> bool) spmf" where
  "soft p s = spmf_of_pmf (map_pmf (\<lambda>r. case r of None \<Rightarrow> (ARefused, (s, True)) | Some (a, s') \<Rightarrow> (a, (s', False))) p)"

lemma lossless_soft [simp]: "lossless_spmf (soft p s)"
  by (simp add: soft_def)

lemma soft_bind:
  assumes "F (ARefused, (s, True)) = return_pmf None" and "\<And>a s'. F (a, (s', False)) = k (a, s')"
  shows "soft p s \<bind> F = p \<bind> k"
proof -
  have "soft p s \<bind> F = bind_pmf p (\<lambda>r. F (case r of None \<Rightarrow> (ARefused, (s, True)) | Some (a, s') \<Rightarrow> (a, (s', False))))"
    by (simp add: soft_def bind_map_pmf)
  also have "\<dots> = bind_pmf p (\<lambda>r. case r of None \<Rightarrow> return_pmf None | Some x \<Rightarrow> k x)"
    by (rule bind_pmf_cong[OF refl]) (auto simp add: assms split: option.split)
  also have "\<dots> = p \<bind> k" by (simp add: bind_spmf_def)
  finally show ?thesis .
qed

definition unflag :: "('a \<times> ('s \<times> bool)) \<times> 't \<Rightarrow> (('a \<times> 's) \<times> 't) spmf" where
  "unflag = (\<lambda>x. if snd (snd (fst x)) then return_pmf None else return_spmf ((fst (fst x), fst (snd (fst x))), snd x))"

lemma spmf_bind_diff:
  fixes p :: "'a spmf" and f1 f0 g1 g0 :: "'a \<Rightarrow> 'b spmf"
  assumes "\<And>x. spmf (f1 x) y - spmf (f0 x) y = c * (spmf (g1 x) y - spmf (g0 x) y)"
  shows "spmf (p \<bind> f1) y - spmf (p \<bind> f0) y = c * (spmf (p \<bind> g1) y - spmf (p \<bind> g0) y)"
proof -
  have i: "integrable (measure_spmf p) (\<lambda>x. spmf (f x) y)" for f :: "'a \<Rightarrow> 'b spmf"
    by (rule measure_spmf.integrable_const_bound[where B=1]) (auto simp add: pmf_le_1)
  have "spmf (p \<bind> f1) y - spmf (p \<bind> f0) y = (\<integral>x. spmf (f1 x) y - spmf (f0 x) y \<partial>measure_spmf p)"
    by (simp add: spmf_bind integral_diff i)
  also have "\<dots> = (\<integral>x. c * (spmf (g1 x) y - spmf (g0 x) y) \<partial>measure_spmf p)"
    by (simp only: assms)
  also have "\<dots> = c * (spmf (p \<bind> g1) y - spmf (p \<bind> g0) y)"
    by (simp add: spmf_bind integral_diff i)
  finally show ?thesis .
qed

lemma lossless_prequery:
  assumes "\<And>s x. lossless_spmf (Q2 s x)"
  shows "lossless_spmf (exec_gpv (plus_oracle Q Q2) (prequery xs) s)"
  using assms by (induction xs arbitrary: s) (simp_all add: exec_gpv_bind split_def)

lemma dist_adv_pair:
  "dist_adv (pair_spmf p r) (pair_spmf q r) D = dist_adv p q (\<lambda>x. r \<bind> (\<lambda>z. D (x, z)))"
  by (simp add: dist_adv_def pair_spmf_alt_def bind_spmf_assoc)

section \<open>The release game with a random oracle\<close>

text \<open>
  The parameters are those of \<open>mpc_release\<close>, with \<open>decaps_z ek s z c\<close> in place of
  decapsulation and \<open>zp\<close>, the distribution of one oracle value (uniform 32 bytes for ML-KEM).
  The type of encapsulation keys is finite: the oracle is a random function on
  (ek, vector) pairs.
\<close>

locale rom_release =
  fixes rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek::finite \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and zp :: "'z pmf"
    and n d :: nat
    and slot_list :: "'slot list"
  assumes rom_distinct_slots: "distinct slot_list"
    and rom_slots_nonempty: "slot_list \<noteq> []"
    and rom_d_less_n: "d < n"
    and rom_n_le: "n \<le> 3328"
    and rom_lossless_rho: "lossless_spmf rho_gen"
begin

lemmas rom_axs = rom_distinct_slots rom_slots_nonempty rom_d_less_n rom_n_le rom_lossless_rho

subsection \<open>For a fixed oracle function\<close>

text \<open>With the oracle fixed to a function h, the KEM whose decapsulation computes
  z = h (ek, vector) is an instance of \<open>mpc_release\<close>; everything proved there holds for it.\<close>

context
  fixes h :: "'ek \<times> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z"
begin

interpretation D: mpc_release rho_gen key_of nbits encaps "\<lambda>ek s. decaps_z ek s (h (ek, s))" kem_key_gen n d slot_list
  by unfold_locales (rule rom_axs)+

text \<open>Names for what does not depend on h: key generation from a seed and fair bits, the pool
  the MPC produces, the ideal key-generation functionality, the opened squares.\<close>

definition keys :: "('ek \<times> ('m \<Rightarrow> gf3329)) spmf" where "keys = D.bits_keygen"
definition pool where "pool = D.mpc_pool"
definition fkg where "fkg = D.f_keygen"
definition squares where "squares = iid (length slot_list) D.sq_gen"
definition ideal where "ideal = D.ideal_rand"

text \<open>And for what does: the release oracle and the reduction's oracle, with z = h (ek, vector).\<close>

definition gO where "gO = D.game_oracle"
definition redO where "redO = D.red_oracle"

definition leakH where "leakH b \<A> = D.leak_game b (\<lambda>sqs. with_h h (\<A> sqs))"
definition ccaH where "ccaH b \<A> = D.cca_game b (D.leak_reduction (\<lambda>sqs. with_h h (\<A> sqs)))"

lemma leakH_alt:
  "leakH b \<A> = pool \<bind> (\<lambda>(sqs, K). exec_gpv (plus_oracle (gO b None False K) (hO h)) (\<A> sqs) (rinit, Map.empty)
       \<bind> (\<lambda>(b', _). return_spmf b'))"
  by (simp add: leakH_def D.leak_game_def exec_with_h pool_def gO_def split_def)

lemma leakH_exact:
  "spmf (leakH True \<A>) True - spmf (leakH False \<A>) True
   = length slot_list * (spmf (ccaH True \<A>) True - spmf (ccaH False \<A>) True)"
  unfolding leakH_def ccaH_def by (rule D.mpc_release_exact)

text \<open>The reduction's oracle that marks a give-up instead of failing. Its state carries a flag;
  once the flag is up every query is refused.\<close>

definition red_tot where
  "red_tot g K = (\<lambda>(stL, dead) q. if dead then Done (ARefused, (stL, True)) else
     (case q of
        QDecaps s c \<Rightarrow>
          if s = g \<and> rchal (fst stL) \<noteq> Some (s, c) then
            Pause (CDecaps c) (\<lambda>r. Done (case r of RDec x \<Rightarrow> (ADec x, (stL, False)) | RChal _ _ \<Rightarrow> (ARefused, (stL, True))))
          else lift_spmf (soft (D.game_oracle True (Some g) True K stL q) stL)
      | QChallenge s \<Rightarrow>
          if s = g \<and> rchal (fst stL) = None \<and> s \<in> set slot_list \<and> s \<notin> rreleased (fst stL) \<and> card (D.opened (fst stL) s) \<le> d then
            Pause CChallenge (\<lambda>r. Done (case r of
                RChal c k \<Rightarrow> (AChal c k, (((fst stL)\<lparr>rchal := Some (s, c)\<rparr>, snd stL), False))
              | RDec _ \<Rightarrow> (ARefused, (stL, True))))
          else lift_spmf (soft (D.game_oracle True (Some g) True K stL q) stL)
      | _ \<Rightarrow> lift_spmf (soft (D.game_oracle True (Some g) True K stL q) stL)))"

lemma red_tot_dead: "red_tot g K (stL, True) q = Done (ARefused, (stL, True))"
  by (simp add: red_tot_def)

lemma red_tot_step:
  "exec_gpv Q (redO g K stL q) s = exec_gpv Q (red_tot g K (stL, False) q) s \<bind> unflag"
proof -
  let ?p = "D.game_oracle True (Some g) True K stL q"
  have dflt: "exec_gpv Q (lift_spmf (soft ?p stL)) s \<bind> unflag = exec_gpv Q (lift_spmf ?p) s"
  proof -
    have "exec_gpv Q (lift_spmf (soft ?p stL)) s \<bind> unflag = soft ?p stL \<bind> (\<lambda>x. unflag (x, s))"
      by (simp add: bind_spmf_assoc)
    also have "\<dots> = ?p \<bind> (\<lambda>x. return_spmf (x, s))"
      by (rule soft_bind) (simp_all add: unflag_def)
    finally show ?thesis by simp
  qed
  let ?fd = "\<exists>c. q = QDecaps g c \<and> rchal (fst stL) \<noteq> Some (g, c)"
  let ?fc = "q = QChallenge g \<and> rchal (fst stL) = None \<and> g \<in> set slot_list \<and> g \<notin> rreleased (fst stL) \<and> card (D.opened (fst stL) g) \<le> d"
  show ?thesis
  proof (cases "?fd \<or> ?fc")
    case True
    then show ?thesis
    proof
      assume ?fd
      then obtain c where q: "q = QDecaps g c" and ne: "rchal (fst stL) \<noteq> Some (g, c)" by blast
      show ?thesis unfolding q redO_def using ne
        by (auto simp add: red_tot_def unflag_def bind_spmf_assoc split_def intro!: bind_spmf_cong split: cca_ret.split)
    next
      assume fc: ?fc
      then have q: "q = QChallenge g" by simp
      show ?thesis unfolding q redO_def using fc
        by (auto simp add: red_tot_def unflag_def bind_spmf_assoc split_def intro!: bind_spmf_cong split: cca_ret.split)
    qed
  next
    case False
    have r1: "redO g K stL q = lift_spmf ?p"
      unfolding redO_def using False by (cases q) (auto simp del: D.game_oracle.simps)
    have r2: "red_tot g K (stL, False) q = lift_spmf (soft ?p stL)"
      unfolding red_tot_def using False by (cases q) (auto simp del: D.game_oracle.simps)
    show ?thesis unfolding r1 r2 dflt ..
  qed
qed

text \<open>Run against any oracles, the failing reduction oracle is the marking one with the marked
  runs discarded.\<close>

lemma red_tot_exec:
  fixes Q :: "'qs \<Rightarrow> 'c cca_call \<Rightarrow> (('c, 'k) cca_ret \<times> 'qs) spmf"
  shows "exec_gpv (plus_oracle Q Q2) (inline (pass (redO g K)) \<G> st0) s
   = exec_gpv (plus_oracle Q Q2) (inline (pass (red_tot g K)) \<G> (st0, False)) s \<bind> unflag"
proof -
  define Cf where "Cf = plus_oracle (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv Q (redO g K s' y) s))
       (\<lambda>(s', s) x. map_spmf (\<lambda>(z, s). (z, s', s)) (Q2 s x))"
  define Ct where "Ct = plus_oracle (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv Q (red_tot g K s' y) s))
       (\<lambda>(s', s) x. map_spmf (\<lambda>(z, s). (z, s', s)) (Q2 s x))"
  define proj where "proj = (\<lambda>t :: ((('slot, 'c) rstate \<times> (nat \<rightharpoonup> 'm \<Rightarrow> gf3329)) \<times> bool) \<times> 'qs. (fst (fst t), snd t))"
  define bad where "bad = (\<lambda>t :: ((('slot, 'c) rstate \<times> (nat \<rightharpoonup> 'm \<Rightarrow> gf3329)) \<times> bool) \<times> 'qs. snd (fst t))"
  have step: "Cf (proj t) q = Ct t q \<bind> (\<lambda>(a, t'). if bad t' then return_pmf None else return_spmf (a, proj t'))"
    if nb: "\<not> bad t" for t q
  proof -
    obtain st sx where t: "t = ((st, False), sx)" using nb by (cases t) (auto simp add: bad_def)
    show ?thesis
    proof (cases q)
      case (Inl q')
      show ?thesis unfolding Inl t Cf_def Ct_def
        by (auto simp add: proj_def red_tot_step[of Q g K st q' sx] map_spmf_conv_bind_spmf bind_spmf_assoc split_def
              apfst_def map_prod_def unflag_def bad_def intro!: bind_spmf_cong)
    next
      case (Inr x)
      show ?thesis unfolding Inr t Cf_def Ct_def
        by (simp add: proj_def bad_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def apfst_def map_prod_def)
    qed
  qed
  have sticky: "bad t'" if bt: "bad t" and mem: "(a, t') \<in> set_spmf (Ct t q)" for t q a t'
  proof -
    obtain st sx where t: "t = ((st, True), sx)" using bt by (cases t) (auto simp add: bad_def)
    show ?thesis using mem unfolding t Ct_def
      by (cases q) (auto simp add: red_tot_dead bad_def)
  qed
  have "exec_gpv Cf \<G> (proj ((st0, False), s))
      = exec_gpv Ct \<G> ((st0, False), s) \<bind> (\<lambda>(a, t'). if bad t' then return_pmf None else return_spmf (a, proj t'))"
  proof (rule exec_gpv_flag[where bad=bad and proj=proj])
    show "Cf (proj t) q = Ct t q \<bind> (\<lambda>(a, t'). if bad t' then return_pmf None else return_spmf (a, proj t'))"
      if "\<not> bad t" for t q using that by (rule step)
    show "bad t'" if "bad t" "(a, t') \<in> set_spmf (Ct t q)" for t q a t' using that by (rule sticky)
    show "\<not> bad ((st0, False), s)" by (simp add: bad_def)
  qed
  then have e: "exec_gpv Cf \<G> (st0, s)
      = exec_gpv Ct \<G> ((st0, False), s) \<bind> (\<lambda>(a, t'). if bad t' then return_pmf None else return_spmf (a, proj t'))"
    by (simp add: proj_def)
  show ?thesis
    unfolding exec_gpv_inline pass_composite Cf_def[symmetric] Ct_def[symmetric] e
    unfolding map_spmf_conv_bind_spmf bind_spmf_assoc
    by (rule bind_spmf_cong[OF refl]) (auto simp add: unflag_def bad_def proj_def)
qed

end

subsection \<open>The game\<close>

text \<open>
  \<open>rom_leak_game\<close>: a random function h is drawn; the MPC produces the pool (every slot's opened
  squares, key and Shamir sharing); the adversary is given the squares and plays the release
  game in which every decapsulation uses z = h (ek, vector); it may query h (queries \<open>Inr x\<close>)
  at any time.
\<close>

definition rom_leak_game :: "bool \<Rightarrow> (gf3329 list list \<Rightarrow>
    (bool, ('slot, 'c) rquery + 'ek \<times> ('m \<Rightarrow> gf3329), ('ek, 'm \<Rightarrow> gf3329, 'm \<Rightarrow> gf3329, 'c, 'k) ranswer + 'z) gpv) \<Rightarrow> bool spmf" where
  "rom_leak_game b \<A> = do {
     h \<leftarrow> rand_fun zp Map.empty;
     (sqs, K) \<leftarrow> pool;
     (b', _) \<leftarrow> exec_gpv (plus_oracle (gO h b None False K) (hO h)) (\<A> sqs) (rinit, Map.empty);
     return_spmf b' }"

definition rom_leak_adv :: "(gf3329 list list \<Rightarrow>
    (bool, ('slot, 'c) rquery + 'ek \<times> ('m \<Rightarrow> gf3329), ('ek, 'm \<Rightarrow> gf3329, 'm \<Rightarrow> gf3329, 'c, 'k) ranswer + 'z) gpv) \<Rightarrow> real" where
  "rom_leak_adv \<A> = \<bar>spmf (rom_leak_game True \<A>) True - spmf (rom_leak_game False \<A>) True\<bar>"

lemma rom_leak_game_h: "rom_leak_game b \<A> = rand_fun zp Map.empty \<bind> (\<lambda>h. leakH h b \<A>)"
  by (simp add: rom_leak_game_def leakH_alt)

subsection \<open>The uniform-z KEM and the derived-z games\<close>

sublocale kz: kem_derived_z keys encaps decaps_z kem_key_gen "spmf_of_pmf zp" .

text \<open>The derived-z IND-CCA game with the oracle drawn as a function at the start.\<close>

definition eager_derived :: "bool \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> ('m \<Rightarrow> gf3329), ('c, 'k) cca_ret + 'z) gpv) \<Rightarrow> bool spmf" where
  "eager_derived b R = rand_fun zp Map.empty \<bind> (\<lambda>h. keys \<bind> (\<lambda>kp.
     map_spmf fst (exec_gpv (plus_oracle (kz.uz_oracle b (fst kp) (snd kp, h kp)) (hO h)) (R (fst kp)) None)))"

text \<open>It is the lazily sampled game of \<open>KEM_Steps\<close>.\<close>

lemma eager_derived: "eager_derived b R = kz.rom_cca_derived b R"
proof -
  have rom: "kz.rom_oracle b ek sk z = lazy_plus zp (kz.uz_oracle b ek (sk, z))" for ek sk z
  proof (intro ext)
    fix st q show "kz.rom_oracle b ek sk z st q = lazy_plus zp (kz.uz_oracle b ek (sk, z)) st q"
      by (cases st; cases q) (simp_all add: lazy_plus_simps)
  qed
  have pt: "rand_fun zp Map.empty \<bind> (\<lambda>h. map_spmf fst (exec_gpv (plus_oracle (kz.uz_oracle b (fst kp) (snd kp, h kp)) (hO h)) (R (fst kp)) None))
      = spmf_of_pmf zp \<bind> (\<lambda>z. map_spmf fst (exec_gpv (kz.rom_oracle b (fst kp) (snd kp) z) (R (fst kp)) ([kp \<mapsto> z], None)))" for kp
  proof -
    let ?F = "\<lambda>h z. map_spmf fst (exec_gpv (plus_oracle (kz.uz_oracle b (fst kp) (snd kp, z)) (hO h)) (R (fst kp)) None)"
    have st: "rand_fun zp Map.empty = spmf_of_pmf zp \<bind> (\<lambda>y. rand_fun zp [kp \<mapsto> y])"
      by (rule rand_fun_step) simp
    have "rand_fun zp Map.empty \<bind> (\<lambda>h. ?F h (h kp)) = spmf_of_pmf zp \<bind> (\<lambda>z. rand_fun zp [kp \<mapsto> z] \<bind> (\<lambda>h. ?F h (h kp)))"
      by (subst st) (simp only: bind_spmf_assoc)
    also have "\<dots> = spmf_of_pmf zp \<bind> (\<lambda>z. rand_fun zp [kp \<mapsto> z] \<bind> (\<lambda>h. ?F h z))"
    proof (intro bind_spmf_cong refl)
      fix z h assume "h \<in> set_spmf (rand_fun zp [kp \<mapsto> z])"
      then have "h kp = z" by (rule rand_fun_fixed) simp
      then show "?F h (h kp) = ?F h z" by simp
    qed
    also have "\<dots> = spmf_of_pmf zp \<bind> (\<lambda>z. map_spmf fst (exec_gpv (kz.rom_oracle b (fst kp) (snd kp) z) (R (fst kp)) ([kp \<mapsto> z], None)))"
      by (simp only: rand_fun_exec_fst rom)
    finally show ?thesis .
  qed
  have "eager_derived b R = keys \<bind> (\<lambda>kp. rand_fun zp Map.empty \<bind> (\<lambda>h.
      map_spmf fst (exec_gpv (plus_oracle (kz.uz_oracle b (fst kp) (snd kp, h kp)) (hO h)) (R (fst kp)) None)))"
    unfolding eager_derived_def by (rule bind_commute_spmf)
  also have "\<dots> = kz.rom_cca_derived b R"
    unfolding pt by (simp add: kz.rom_cca_derived_def kz.ro_empty bind_map_spmf bind_map_pmf o_def split_def)
  finally show ?thesis .
qed

subsection \<open>The reduction as an oracle algorithm\<close>

text \<open>The points at which the reduction evaluates the oracle for its own slots: (ek, vector) of
  every slot other than the guessed one.\<close>

definition hpoints :: "'slot \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> ('m \<Rightarrow> gf3329) \<times> ('m \<Rightarrow> gf3329) list)) \<Rightarrow> ('ek \<times> ('m \<Rightarrow> gf3329)) list" where
  "hpoints g K = map (\<lambda>s. (fst (the (K s)), fst (snd (the (K s))))) (filter (\<lambda>s. s \<noteq> g) slot_list)"

lemma gO_cong:
  assumes agree: "\<And>s. s \<in> set slot_list \<Longrightarrow> s \<noteq> g \<Longrightarrow>
        h1 (fst (the (K s)), fst (snd (the (K s)))) = h2 (fst (the (K s)), fst (snd (the (K s))))"
    and ng: "\<And>c. q = QDecaps g c \<Longrightarrow> rchal (fst stL) = Some (g, c)"
  shows "gO h1 b gs lz K stL q = gO h2 b gs lz K stL q"
proof -
  interpret D1: mpc_release rho_gen key_of nbits encaps "\<lambda>ek s. decaps_z ek s (h1 (ek, s))" kem_key_gen n d slot_list
    by unfold_locales (rule rom_axs)+
  interpret D2: mpc_release rho_gen key_of nbits encaps "\<lambda>ek s. decaps_z ek s (h2 (ek, s))" kem_key_gen n d slot_list
    by unfold_locales (rule rom_axs)+
  show ?thesis
  proof (cases q)
    case (QDecaps s c)
    show ?thesis
    proof (cases "s = g")
      case True
      then show ?thesis unfolding gO_def QDecaps using ng[of c] QDecaps by simp
    next
      case False
      then show ?thesis unfolding gO_def QDecaps using agree[of s] by (auto simp add: D1.ek_of_def D1.dk_of_def)
    qed
  qed (simp_all add: gO_def)
qed

lemma redO_cong:
  assumes agree: "\<And>s. s \<in> set slot_list \<Longrightarrow> s \<noteq> g \<Longrightarrow>
        h1 (fst (the (K s)), fst (snd (the (K s)))) = h2 (fst (the (K s)), fst (snd (the (K s))))"
  shows "redO h1 g K = redO h2 g K"
proof (intro ext)
  fix stL q
  interpret D1: mpc_release rho_gen key_of nbits encaps "\<lambda>ek s. decaps_z ek s (h1 (ek, s))" kem_key_gen n d slot_list
    by unfold_locales (rule rom_axs)+
  interpret D2: mpc_release rho_gen key_of nbits encaps "\<lambda>ek s. decaps_z ek s (h2 (ek, s))" kem_key_gen n d slot_list
    by unfold_locales (rule rom_axs)+
  show "redO h1 g K stL q = redO h2 g K stL q"
  proof (cases "\<exists>c. q = QDecaps g c \<and> rchal (fst stL) \<noteq> Some (g, c)")
    case True
    then obtain c where "q = QDecaps g c" "rchal (fst stL) \<noteq> Some (g, c)" by blast
    then show ?thesis by (simp add: redO_def)
  next
    case False
    have e: "gO h1 True (Some g) True K stL q = gO h2 True (Some g) True K stL q"
      by (rule gO_cong) (use agree False in auto)
    show ?thesis unfolding redO_def using False e[unfolded gO_def]
      by (cases q) (auto simp del: D1.game_oracle.simps D2.game_oracle.simps)
  qed
qed

lemma red_tot_cong:
  assumes agree: "\<And>s. s \<in> set slot_list \<Longrightarrow> s \<noteq> g \<Longrightarrow>
        h1 (fst (the (K s)), fst (snd (the (K s)))) = h2 (fst (the (K s)), fst (snd (the (K s))))"
  shows "red_tot h1 g K = red_tot h2 g K"
proof (intro ext)
  fix sd :: "(('slot, 'c) rstate \<times> (nat \<rightharpoonup> 'm \<Rightarrow> gf3329)) \<times> bool" and q
  interpret D1: mpc_release rho_gen key_of nbits encaps "\<lambda>ek s. decaps_z ek s (h1 (ek, s))" kem_key_gen n d slot_list
    by unfold_locales (rule rom_axs)+
  interpret D2: mpc_release rho_gen key_of nbits encaps "\<lambda>ek s. decaps_z ek s (h2 (ek, s))" kem_key_gen n d slot_list
    by unfold_locales (rule rom_axs)+
  obtain stL dead where sd: "sd = (stL, dead)" by (cases sd)
  show "red_tot h1 g K sd q = red_tot h2 g K sd q"
  proof (cases "\<exists>c. q = QDecaps g c \<and> rchal (fst stL) \<noteq> Some (g, c)")
    case True
    then obtain c where "q = QDecaps g c" "rchal (fst stL) \<noteq> Some (g, c)" by blast
    then show ?thesis by (simp add: red_tot_def sd)
  next
    case False
    have e: "gO h1 True (Some g) True K stL q = gO h2 True (Some g) True K stL q"
      by (rule gO_cong) (use agree False in auto)
    show ?thesis unfolding red_tot_def sd using False e[unfolded gO_def]
      by (cases q) (auto simp del: D1.game_oracle.simps D2.game_oracle.simps)
  qed
qed

lemma redO_tab: "redO (tab_fun (hpoints g K) (map h (hpoints g K))) g K = redO h g K"
  by (rule redO_cong, rule tab_fun_map) (auto simp add: hpoints_def)

lemma red_tot_tab: "red_tot (tab_fun (hpoints g K) (map h (hpoints g K))) g K = red_tot h g K"
  by (rule red_tot_cong, rule tab_fun_map) (auto simp add: hpoints_def)

text \<open>
  The reduction, as an IND-CCA adversary with access to the hash oracle. It draws the squares,
  guesses the challenge slot g, generates the other slots' keys and sharings, asks the oracle
  for z at each of its own slots' keys, and then runs the adversary: release queries go to the
  marking reduction oracle of the release theorem (slot g's decapsulations and the challenge go
  to its own IND-CCA oracle), and the adversary's hash queries go to its own hash oracle. A run in which it
  gave up outputs False.

  \<open>rom_red_fail\<close> is the same algorithm with the original, failing reduction oracle; it is used
  only in the proof.
\<close>

definition rom_red_fail :: "(gf3329 list list \<Rightarrow>
    (bool, ('slot, 'c) rquery + 'ek \<times> ('m \<Rightarrow> gf3329), ('ek, 'm \<Rightarrow> gf3329, 'm \<Rightarrow> gf3329, 'c, 'k) ranswer + 'z) gpv)
    \<Rightarrow> 'ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> ('m \<Rightarrow> gf3329), ('c, 'k) cca_ret + 'z) gpv" where
  "rom_red_fail \<A> ek = do {
     sqs \<leftarrow> lift_spmf squares;
     g \<leftarrow> lift_spmf (spmf_of_set (set slot_list));
     K \<leftarrow> lift_spmf fkg;
     let K' = K(g \<mapsto> (ek, undefined, undefined));
     let xs = hpoints g K';
     zs \<leftarrow> prequery xs;
     (b', _) \<leftarrow> inline (pass (redO (tab_fun xs zs) g K')) (\<A> sqs) (rinit, Map.empty);
     Done b' }"

definition rom_red :: "(gf3329 list list \<Rightarrow>
    (bool, ('slot, 'c) rquery + 'ek \<times> ('m \<Rightarrow> gf3329), ('ek, 'm \<Rightarrow> gf3329, 'm \<Rightarrow> gf3329, 'c, 'k) ranswer + 'z) gpv)
    \<Rightarrow> 'ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> ('m \<Rightarrow> gf3329), ('c, 'k) cca_ret + 'z) gpv" where
  "rom_red \<A> ek = do {
     sqs \<leftarrow> lift_spmf squares;
     g \<leftarrow> lift_spmf (spmf_of_set (set slot_list));
     K \<leftarrow> lift_spmf fkg;
     let K' = K(g \<mapsto> (ek, undefined, undefined));
     let xs = hpoints g K';
     zs \<leftarrow> prequery xs;
     (b', st) \<leftarrow> inline (pass (red_tot (tab_fun xs zs) g K')) (\<A> sqs) ((rinit, Map.empty), False);
     Done (b' \<and> \<not> snd st) }"

lemma rom_red_fail_exec:
  "exec_gpv (plus_oracle Q (hO h)) (rom_red_fail \<A> ek) s
   = squares \<bind> (\<lambda>sqs. spmf_of_set (set slot_list) \<bind> (\<lambda>g. fkg \<bind> (\<lambda>K.
       exec_gpv (plus_oracle Q (hO h)) (inline (pass (redO h g (K(g \<mapsto> (ek, undefined, undefined))))) (\<A> sqs) (rinit, Map.empty)) s
         \<bind> (\<lambda>x. return_spmf (fst (fst x), snd x)))))"
  by (simp add: rom_red_fail_def exec_gpv_bind_lift_spmf exec_gpv_bind exec_prequery redO_tab Let_def split_def)

lemma rom_red_exec:
  "exec_gpv (plus_oracle Q (hO h)) (rom_red \<A> ek) s
   = squares \<bind> (\<lambda>sqs. spmf_of_set (set slot_list) \<bind> (\<lambda>g. fkg \<bind> (\<lambda>K.
       exec_gpv (plus_oracle Q (hO h)) (inline (pass (red_tot h g (K(g \<mapsto> (ek, undefined, undefined))))) (\<A> sqs) ((rinit, Map.empty), False)) s
         \<bind> (\<lambda>x. return_spmf (fst (fst x) \<and> \<not> snd (snd (fst x)), snd x)))))"
  by (simp add: rom_red_def exec_gpv_bind_lift_spmf exec_gpv_bind exec_prequery red_tot_tab Let_def split_def)

lemma rom_red_mass:
  "spmf (map_spmf fst (exec_gpv (plus_oracle Q (hO h)) (rom_red_fail \<A> ek) s)) True
   = spmf (map_spmf fst (exec_gpv (plus_oracle Q (hO h)) (rom_red \<A> ek) s)) True"
  unfolding rom_red_fail_exec rom_red_exec red_tot_exec map_spmf_conv_bind_spmf bind_spmf_assoc
  by (intro spmf_bind_pointwise) (auto simp add: unflag_def)

context
  fixes h :: "'ek \<times> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z"
begin

interpretation D: mpc_release rho_gen key_of nbits encaps "\<lambda>ek s. decaps_z ek s (h (ek, s))" kem_key_gen n d slot_list
  by unfold_locales (rule rom_axs)+

text \<open>For a fixed oracle function, the IND-CCA game of the release theorem's reduction, run on
  the adversary with its hash queries answered, is the game of \<open>rom_red_fail\<close> with oracle
  access.\<close>

lemma ccaH_eager:
  "ccaH h b \<A> = keys \<bind> (\<lambda>kp. map_spmf fst
     (exec_gpv (plus_oracle (kz.uz_oracle b (fst kp) (snd kp, h kp)) (hO h)) (rom_red_fail \<A> (fst kp)) None))"
proof -
  have co: "D.cca_oracle b ek sk = kz.uz_oracle b ek (sk, h (ek, sk))" for ek sk
    by (auto simp add: fun_eq_iff kem.cca_oracle_def kz.decaps_pair_def split: cca_call.split option.split)
  have R: "exec_gpv Q (D.leak_reduction (\<lambda>sqs. with_h h (\<A> sqs)) ek) s
      = squares \<bind> (\<lambda>sqs. spmf_of_set (set slot_list) \<bind> (\<lambda>g. fkg \<bind> (\<lambda>K.
          exec_gpv (plus_oracle Q (hO h)) (inline (pass (redO h g (K(g \<mapsto> (ek, undefined, undefined))))) (\<A> sqs) (rinit, Map.empty)) s
            \<bind> (\<lambda>x. return_spmf (fst (fst x), snd x)))))" for Q ek s
    by (simp add: D.leak_reduction_def D.release_reduction_def exec_gpv_bind_lift_spmf exec_gpv_bind exec_inline_with_h
          squares_def fkg_def redO_def split_def)
  show ?thesis
    by (simp add: ccaH_def D.cca_game_def co R rom_red_fail_exec keys_def map_spmf_conv_bind_spmf split_def)
qed

end

subsection \<open>The theorem\<close>

text \<open>
  The exact step. The signed difference of the release game in the random-oracle model is M
  times the signed difference of the derived-z IND-CCA game in the random-oracle model against
  the explicit oracle adversary \<open>rom_red \<A>\<close>.
\<close>

theorem rom_leak_exact:
  "spmf (rom_leak_game True \<A>) True - spmf (rom_leak_game False \<A>) True
   = length slot_list * (spmf (kz.rom_cca_derived True (rom_red \<A>)) True - spmf (kz.rom_cca_derived False (rom_red \<A>)) True)"
proof -
  have m: "spmf (rand_fun zp Map.empty \<bind> (\<lambda>h. ccaH h b \<A>)) True = spmf (kz.rom_cca_derived b (rom_red \<A>)) True" for b
  proof -
    have "rand_fun zp Map.empty \<bind> (\<lambda>h. ccaH h b \<A>) = eager_derived b (rom_red_fail \<A>)"
      by (simp add: eager_derived_def ccaH_eager)
    moreover have "spmf (eager_derived b (rom_red_fail \<A>)) True = spmf (eager_derived b (rom_red \<A>)) True"
      unfolding eager_derived_def by (intro spmf_bind_pointwise) (rule rom_red_mass)
    ultimately show ?thesis by (simp add: eager_derived)
  qed
  have "spmf (rom_leak_game True \<A>) True - spmf (rom_leak_game False \<A>) True
      = length slot_list * (spmf (rand_fun zp Map.empty \<bind> (\<lambda>h. ccaH h True \<A>)) True
          - spmf (rand_fun zp Map.empty \<bind> (\<lambda>h. ccaH h False \<A>)) True)"
    unfolding rom_leak_game_h by (rule spmf_bind_diff) (rule leakH_exact)
  then show ?thesis by (simp only: m)
qed

text \<open>
  The release theorem in the random-oracle model, against standard-model quantities of the
  uniform-z KEM (key generation \<open>kz.keygen_z\<close>: a key from \<open>keys\<close> and an independent z;
  decapsulation \<open>kz.decaps_pair\<close>):
  the IND-CCA advantage of \<open>kz.sim_ro (rom_red \<A>)\<close>, which runs \<open>rom_red \<A>\<close> and answers its
  hash queries by lazy sampling; the key-recovery probabilities of \<open>kz.with_ro (rom_red \<A>)\<close>,
  the same algorithm returning its table of hash queries; and the probabilities that the
  IND-CCA game does not end.
\<close>

theorem rom_leak_secure:
  "rom_leak_adv \<A> \<le> length slot_list *
     (kem.cca_adv kz.keygen_z encaps kz.decaps_pair kem_key_gen (kz.sim_ro (rom_red \<A>))
      + (kz.kr_adv True (kz.with_ro (rom_red \<A>))
         + (1 - weight_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen True (kz.sim_ro (rom_red \<A>)))))
      + (kz.kr_adv False (kz.with_ro (rom_red \<A>))
         + (1 - weight_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen False (kz.sim_ro (rom_red \<A>))))))"
proof -
  have "rom_leak_adv \<A> = length slot_list *
      \<bar>spmf (kz.rom_cca_derived True (rom_red \<A>)) True - spmf (kz.rom_cca_derived False (rom_red \<A>)) True\<bar>"
    unfolding rom_leak_adv_def rom_leak_exact by (simp add: abs_mult)
  also have "\<dots> \<le> length slot_list *
     (kem.cca_adv kz.keygen_z encaps kz.decaps_pair kem_key_gen (kz.sim_ro (rom_red \<A>))
      + (kz.kr_adv True (kz.with_ro (rom_red \<A>))
         + (1 - weight_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen True (kz.sim_ro (rom_red \<A>)))))
      + (kz.kr_adv False (kz.with_ro (rom_red \<A>))
         + (1 - weight_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen False (kz.sim_ro (rom_red \<A>))))))"
    by (rule mult_left_mono[OF kz.derived_z_cca[unfolded kz.rom_hit_kr kz.rom_cca_uniform_std]]) simp
  finally show ?thesis .
qed

subsection \<open>Seeded key generation: the standard KEM\<close>

text \<open>
  \<open>kz.keygen_z\<close> builds the key from a seed \<open>\<rho>\<close> and fair bits, with an independent z. ML-KEM.KeyGen
  as standardized draws a short seed and z, and expands the seed into \<open>\<rho>\<close> and the bits:
  \<open>std_keygen seed_gen expand\<close>. The two IND-CCA advantages differ by at most the advantages of
  two explicit distinguishers between (\<open>\<rho>\<close>, fair bits) and the expansion of a seed.
\<close>

definition kgz :: "('rho \<times> bool list) \<times> 'z \<Rightarrow> 'ek \<times> (('m \<Rightarrow> gf3329) \<times> 'z)" where
  "kgz rz = (fst (key_of (fst (fst rz)) (snd (fst rz))), (snd (key_of (fst (fst rz)) (snd (fst rz))), snd rz))"

definition std_keygen :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list) \<Rightarrow> ('ek \<times> (('m \<Rightarrow> gf3329) \<times> 'z)) spmf" where
  "std_keygen seed_gen expand = map_spmf kgz (pair_spmf (map_spmf expand seed_gen) (spmf_of_pmf zp))"

lemma keygen_z_ideal: "kz.keygen_z = map_spmf kgz (pair_spmf ideal (spmf_of_pmf zp))"
proof -
  interpret D: mpc_release rho_gen key_of nbits encaps "\<lambda>ek s. decaps_z ek s undefined" kem_key_gen n d slot_list
    by unfold_locales (rule rom_axs)+
  show ?thesis
    unfolding kz.keygen_z_def
    by (simp add: keys_def D.bits_keygen_ideal ideal_def kgz_def pair_spmf_alt_def
          map_spmf_conv_bind_spmf bind_spmf_assoc split_def del: bind_spmf_of_pmf)
qed

text \<open>The distinguisher: build the key from the given (\<open>\<rho>\<close>, bits) and a fresh z, and run the
  IND-CCA game with bit b against the adversary.\<close>

definition uz_distinguisher ::
    "bool \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> 'rho \<times> bool list \<Rightarrow> bool spmf" where
  "uz_distinguisher b \<B> r = spmf_of_pmf zp \<bind> (\<lambda>z. cca_run kgz encaps kz.decaps_pair kem_key_gen b \<B> (r, z))"

theorem uz_seeded_step:
  "kem.cca_adv kz.keygen_z encaps kz.decaps_pair kem_key_gen \<B>
   \<le> kem.cca_adv (std_keygen seed_gen expand) encaps kz.decaps_pair kem_key_gen \<B>
     + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher True \<B>)
     + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher False \<B>)"
proof -
  have e: "dist_adv (pair_spmf p (spmf_of_pmf zp)) (pair_spmf q (spmf_of_pmf zp)) (cca_run kgz encaps kz.decaps_pair kem_key_gen b \<B>)
      = dist_adv p q (uz_distinguisher b \<B>)" for p q b
    unfolding dist_adv_pair uz_distinguisher_def[abs_def] ..
  show ?thesis unfolding keygen_z_ideal std_keygen_def e[symmetric] by (rule cca_adv_randomness)
qed

text \<open>
  The bound, for an oracle IND-CCA adversary R (below, the reduction): the IND-CCA advantage
  against the standard KEM of the adversary that runs R and answers its hash queries by lazy
  sampling; the two pseudorandomness terms; and, for each challenge bit, the key-recovery
  probability of R's table of hash queries and the probability that the IND-CCA game against R
  does not end. The last four are measured in the game of the KEM with ideal key-generation
  randomness (\<open>kz.keygen_z\<close>).
\<close>

definition rom_bound :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list)
    \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> ('m \<Rightarrow> gf3329), ('c, 'k) cca_ret + 'z) gpv) \<Rightarrow> real" where
  "rom_bound seed_gen expand R =
     kem.cca_adv (std_keygen seed_gen expand) encaps kz.decaps_pair kem_key_gen (kz.sim_ro R)
     + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher True (kz.sim_ro R))
     + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher False (kz.sim_ro R))
     + (kz.kr_adv True (kz.with_ro R)
        + (1 - weight_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen True (kz.sim_ro R))))
     + (kz.kr_adv False (kz.with_ro R)
        + (1 - weight_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen False (kz.sim_ro R))))"

text \<open>The bound without the two non-termination terms, and when the two bounds agree.\<close>

definition rom_bound0 :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list)
    \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call + 'ek \<times> ('m \<Rightarrow> gf3329), ('c, 'k) cca_ret + 'z) gpv) \<Rightarrow> real" where
  "rom_bound0 seed_gen expand R =
     kem.cca_adv (std_keygen seed_gen expand) encaps kz.decaps_pair kem_key_gen (kz.sim_ro R)
     + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher True (kz.sim_ro R))
     + dist_adv ideal (map_spmf expand seed_gen) (uz_distinguisher False (kz.sim_ro R))
     + kz.kr_adv True (kz.with_ro R) + kz.kr_adv False (kz.with_ro R)"

lemma rom_bound_lossless:
  assumes "\<And>b. lossless_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen b (kz.sim_ro R))"
  shows "rom_bound seed_gen expand R = rom_bound0 seed_gen expand R"
  using assms[of True, THEN lossless_weight_spmfD] assms[of False, THEN lossless_weight_spmfD]
  by (simp add: rom_bound_def rom_bound0_def)

text \<open>The release theorem in the random-oracle model against the standard KEM.\<close>

theorem rom_leak_secure_seeded:
  "rom_leak_adv \<A> \<le> length slot_list * rom_bound seed_gen expand (rom_red \<A>)"
  unfolding rom_bound_def
  by (rule order_trans[OF rom_leak_secure], rule mult_left_mono)
     (use uz_seeded_step[of "kz.sim_ro (rom_red \<A>)" seed_gen expand] in simp_all)

subsection \<open>Termination\<close>

lemma red_tot_lossless:
  assumes "\<And>s c. lossless_spmf (Q s c)"
  shows "lossless_spmf (exec_gpv Q (red_tot hh g K sd q) s)"
  by (cases sd; cases q) (auto simp add: red_tot_def assms split_def)

text \<open>
  If the adversary terminates with probability 1 whenever its release queries get release
  answers and its hash queries get hash values, encapsulation terminates on honest keys and
  \<open>kem_key_gen\<close> is a distribution, then the IND-CCA game of the uniform-z KEM against the
  reduction terminates with probability 1: the two non-termination terms are 0.

  The hypothesis is over the typed interface \<open>\<I>_full \<oplus>\<^sub>\<I> \<I>_full\<close>. An adversary that terminates under
  every answer, well-typed or not (\<open>lossless_gpv \<I>_full\<close>), satisfies it (\<open>plossless_full_plus\<close>); so does an adversary
  built with \<open>pass\<close> (the wrapper of \<open>Coupled_ROM\<close>), which the untyped hypothesis excludes.
\<close>

theorem rom_red_lossless:
  assumes A: "\<And>sqs. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<A> sqs)"
    and enc: "\<And>ek sk. (ek, sk) \<in> set_spmf keys \<Longrightarrow> lossless_spmf (encaps ek)"
    and kk: "lossless_spmf kem_key_gen"
  shows "lossless_spmf (kem.cca_game kz.keygen_z encaps kz.decaps_pair kem_key_gen b (kz.sim_ro (rom_red \<A>)))"
proof -
  interpret D: mpc_release rho_gen key_of nbits encaps "\<lambda>ek s. decaps_z ek s undefined" kem_key_gen n d slot_list
    by unfold_locales (rule rom_axs)+
  have lk: "lossless_spmf keys" unfolding keys_def by (rule D.lossless_keygen)
  have "(1::gf3329) \<in> gf_units" by (simp add: gf_units_def)
  then have sqne: "gf_squares \<noteq> {}" unfolding gf_squares_def by blast
  have lsq: "lossless_spmf squares" unfolding squares_def D.sq_gen_def by (simp add: lossless_iid sqne)
  have lf: "lossless_spmf fkg" unfolding fkg_def D.f_keygen_def by (simp add: lossless_iid D.lossless_key_and_shares)
  have ls: "lossless_spmf (spmf_of_set (set slot_list))" using rom_slots_nonempty by simp
  have run: "lossless_spmf (exec_gpv (kz.rom_oracle b ek sk z) (rom_red \<A> ek) st)"
    if k: "(ek, sk) \<in> set_spmf keys" for ek sk z st
  proof -
    let ?Q = "\<dagger>(kz.uz_oracle b ek (sk, z))"
    have rom: "kz.rom_oracle b ek sk z = plus_oracle ?Q (ro_st zp)"
    proof (intro ext)
      fix st q show "kz.rom_oracle b ek sk z st q = plus_oracle ?Q (ro_st zp) st q"
        by (cases st; cases q) (simp_all add: ro_st_def spmf.map_comp o_def split_def apfst_def map_prod_def)
    qed
    have lQ: "lossless_spmf (?Q s c)" for s c
      by (cases s) (auto simp add: kem.cca_oracle_def split_def enc[OF k] kk split: cca_call.split option.split)
    have lR: "lossless_spmf (ro_st zp s x)" for s x
      by (cases s) (auto simp add: ro_st_def ro_def split: option.split)
    have rtl: "lossless_spmf (exec_gpv ?Q (red_tot hh g K sd q) s)" for hh g K sd q s
      by (rule red_tot_lossless) (rule lQ)
    have lp: "lossless_spmf (exec_gpv (plus_oracle ?Q (ro_st zp)) (prequery xs) s)" for xs s
      by (rule lossless_prequery) (rule lR)
    have c: "lossless_spmf (plus_oracle (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv ?Q (red_tot hh g K s' y) s))
          (\<lambda>(s', s) x. map_spmf (\<lambda>(z, s). (z, s', s)) (ro_st zp s x)) st out)" for hh g K st out
      by (cases st; cases out) (simp_all add: rtl lR)
    have inl: "lossless_spmf (exec_gpv (plus_oracle ?Q (ro_st zp)) (inline (pass (red_tot hh g K)) (\<A> sqs) s0) s)" for hh g K sqs s0 s
      unfolding exec_gpv_inline pass_composite
      by (simp, rule plossless_exec_gpv[where \<I>="\<I>_full \<oplus>\<^sub>\<I> \<I>_full"]) (simp_all add: A c plus_oracle_typed WT_gpv_full_plus)
    show ?thesis
      unfolding rom rom_red_def
      by (simp add: exec_gpv_bind_lift_spmf exec_gpv_bind Let_def split_def lsq rom_slots_nonempty lf lp inl)
  qed
  have "lossless_spmf (kz.rom_cca_uniform b (rom_red \<A>))"
    unfolding kz.rom_cca_uniform_def kz.rom_uniform_run_def by (auto simp add: lk split_def intro!: run)
  then show ?thesis by (simp only: kz.rom_cca_uniform_std)
qed

text \<open>The bound with the non-termination terms removed.\<close>

corollary rom_leak_secure_lossless:
  assumes "\<And>sqs. plossless_gpv (\<I>_full \<oplus>\<^sub>\<I> \<I>_full) (\<A> sqs)"
    and "\<And>ek sk. (ek, sk) \<in> set_spmf keys \<Longrightarrow> lossless_spmf (encaps ek)"
    and "lossless_spmf kem_key_gen"
  shows "rom_leak_adv \<A> \<le> length slot_list * rom_bound0 seed_gen expand (rom_red \<A>)"
proof -
  have "rom_bound seed_gen expand (rom_red \<A>) = rom_bound0 seed_gen expand (rom_red \<A>)"
    by (rule rom_bound_lossless) (rule rom_red_lossless[OF assms])
  then show ?thesis using rom_leak_secure_seeded[of \<A> seed_gen expand] by simp
qed

end

text \<open>The locale has an instance (the toy KEM of \<open>GF3329\<close>, with a one-bit oracle value that
  switches decapsulation on).\<close>

global_interpretation toy_rr: rom_release "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s z c. if z then toy_decaps ek s c else None" "spmf_of_set UNIV"
  "pmf_of_set (UNIV :: bool set)" 4 2 "[0, 1, 2 :: nat]"
  by unfold_locales simp_all

end
