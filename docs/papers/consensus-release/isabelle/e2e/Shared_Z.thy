theory Shared_Z
  imports Threshold_MLKEM_Release.KEM_Steps
begin

text \<open>
  The implicit-rejection value without a random oracle.

  The committee generates, besides the secret vector \<open>\<hat>s\<close>, a second secret vector r, shares it
  in the same way, and never uses it for anything else. Decapsulation uses z = G r for a fixed
  function G. The shared secret of the release game is the pair (\<open>\<hat>s\<close>, r), written as one
  vector over the index type \<open>'m + 'w\<close>, so every theorem about the release game applies to it
  unchanged: a release publishes \<open>\<hat>s\<close> and r, a share is a share of both.

  The step from this KEM to the one whose z is uniform and part of the key is a step inside
  the single-key IND-CCA game: r occurs in that game only as G r, so the two games differ by
  the advantage of two explicit distinguishers between G r and a uniform z. There is no random
  oracle, no key-recovery event and no event up to which two games agree, so no term for runs
  that do not end appears either.

  In the code (\<open>pqtr-mpc\<close>, \<open>release::z_from_shared\<close>) r is 34 uniform field elements and G reads
  them as an integer modulo \<open>2^256\<close>. For that G the two terms are bounded by the exact
  statistical distance of z from uniform (\<open>z_of_uniform\<close>, \<open>z_eps\<close>), so the chain needs no
  assumption about G.
\<close>

section \<open>The single-key step\<close>

lemma cca_game_recode:
  "kem.cca_game (map_spmf (apsnd \<phi>) kg) enc dec kkg b \<A> = kem.cca_game kg enc (\<lambda>ek dk. dec ek (\<phi> dk)) kkg b \<A>"
proof -
  have o: "kem.cca_oracle enc dec kkg b ek (\<phi> dk) = kem.cca_oracle enc (\<lambda>ek dk. dec ek (\<phi> dk)) kkg b ek dk" for ek dk
    by (auto simp add: fun_eq_iff kem.cca_oracle_def split: cca_call.split)
  show ?thesis by (simp add: kem.cca_game_def bind_map_spmf o_def split_def o)
qed

context kem_derived_z
begin

text \<open>Key generation that also draws r from \<open>rgen\<close>, and decapsulation that computes z = G r.\<close>

definition keygen_g :: "'r spmf \<Rightarrow> ('ek \<times> 'sk \<times> 'r) spmf" where
  "keygen_g rgen = do { (ek, sk) \<leftarrow> keygen; r \<leftarrow> rgen; return_spmf (ek, sk, r) }"

definition decaps_g :: "('r \<Rightarrow> 'z) \<Rightarrow> 'ek \<Rightarrow> 'sk \<times> 'r \<Rightarrow> 'c \<Rightarrow> 'k option" where
  "decaps_g G ek dk c = decaps_z ek (fst dk) (G (snd dk)) c"

text \<open>The distinguisher for G: given a value z, generate a key pair, use z as its
  implicit-rejection value, and run the IND-CCA game with bit b against \<open>\<A>\<close>.\<close>

definition z_dist :: "bool \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> 'z \<Rightarrow> bool spmf" where
  "z_dist b \<A> z = kem.cca_game (map_spmf (\<lambda>kp. (fst kp, snd kp, z)) keygen) encaps decaps_pair kem_key_gen b \<A>"

lemma cca_oracle_g:
  "kem.cca_oracle encaps (decaps_g G) kem_key_gen b ek (sk, r) = kem.cca_oracle encaps decaps_pair kem_key_gen b ek (sk, G r)"
  by (auto simp add: fun_eq_iff kem.cca_oracle_def decaps_g_def decaps_pair_def split: cca_call.split)

lemma z_dist_alt:
  "z_dist b \<A> z = keygen \<bind> (\<lambda>kp. exec_gpv (uz_oracle b (fst kp) (snd kp, z)) (\<A> (fst kp)) None \<bind> (\<lambda>x. return_spmf (fst x)))"
  by (simp add: z_dist_def kem.cca_game_def bind_map_spmf o_def split_def)

text \<open>The IND-CCA game of the KEM with z = G r is the distinguisher run on G r.\<close>

lemma shared_z_game:
  "kem.cca_game (keygen_g rgen) encaps (decaps_g G) kem_key_gen b \<A> = map_spmf G rgen \<bind> z_dist b \<A>"
proof -
  define F where "F kp z = exec_gpv (uz_oracle b (fst kp) (snd kp, z)) (\<A> (fst kp)) None \<bind> (\<lambda>x. return_spmf (fst x))"
    for kp :: "'ek \<times> 'sk" and z
  have "kem.cca_game (keygen_g rgen) encaps (decaps_g G) kem_key_gen b \<A> = keygen \<bind> (\<lambda>kp. rgen \<bind> (\<lambda>r. F kp (G r)))"
    by (simp add: kem.cca_game_def keygen_g_def F_def cca_oracle_g split_def bind_spmf_assoc)
  also have "\<dots> = rgen \<bind> (\<lambda>r. keygen \<bind> (\<lambda>kp. F kp (G r)))" by (rule bind_commute_spmf)
  also have "\<dots> = map_spmf G rgen \<bind> z_dist b \<A>"
    by (simp add: z_dist_alt[abs_def] F_def bind_map_spmf o_def)
  finally show ?thesis .
qed

text \<open>The IND-CCA game of the uniform-z KEM is the same distinguisher run on a draw from \<open>zgen\<close>.\<close>

lemma uniform_z_game:
  "kem.cca_game keygen_z encaps decaps_pair kem_key_gen b \<A> = zgen \<bind> z_dist b \<A>"
proof -
  define F where "F kp z = exec_gpv (uz_oracle b (fst kp) (snd kp, z)) (\<A> (fst kp)) None \<bind> (\<lambda>x. return_spmf (fst x))"
    for kp :: "'ek \<times> 'sk" and z
  have "kem.cca_game keygen_z encaps decaps_pair kem_key_gen b \<A> = keygen \<bind> (\<lambda>kp. zgen \<bind> (\<lambda>z. F kp z))"
    by (simp add: kem.cca_game_def keygen_z_def F_def split_def bind_spmf_assoc)
  also have "\<dots> = zgen \<bind> (\<lambda>z. keygen \<bind> (\<lambda>kp. F kp z))" by (rule bind_commute_spmf)
  also have "\<dots> = zgen \<bind> z_dist b \<A>" by (simp add: z_dist_alt[abs_def] F_def)
  finally show ?thesis .
qed

text \<open>
  The step. For every adversary, the IND-CCA advantage against the KEM with z = G r exceeds the
  advantage of the same adversary against the uniform-z KEM by at most the advantages of two
  explicit distinguishers between G r, for r drawn from \<open>rgen\<close>, and a draw from \<open>zgen\<close>.
  Nothing is assumed.
\<close>

theorem shared_z_step:
  "kem.cca_adv (keygen_g rgen) encaps (decaps_g G) kem_key_gen \<A>
   \<le> kem.cca_adv keygen_z encaps decaps_pair kem_key_gen \<A>
     + dist_adv (map_spmf G rgen) zgen (z_dist True \<A>) + dist_adv (map_spmf G rgen) zgen (z_dist False \<A>)"
  unfolding kem.cca_adv_def shared_z_game uniform_z_game dist_adv_def by linarith

end

section \<open>The pair (\<open>\<hat>s\<close>, r) as one shared vector\<close>

text \<open>Decapsulation from the shared vector: the first part is \<open>\<hat>s\<close>, and z is G of the second.\<close>

definition dec_shared :: "('ek \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option) \<Rightarrow> (('w \<Rightarrow> 'f) \<Rightarrow> 'z)
    \<Rightarrow> 'ek \<Rightarrow> ('m + 'w \<Rightarrow> 'f) \<Rightarrow> 'c \<Rightarrow> 'k option" where
  "dec_shared decaps_z G ek v c = decaps_z ek (fst (vsplit v)) (G (snd (vsplit v))) c"

lemma iid_length: "xs \<in> set_spmf (iid k q) \<Longrightarrow> length xs = k"
  by (rule set_iid_length)

section \<open>The release game with the shared vector (\<open>\<hat>s\<close>, r)\<close>

text \<open>
  \<open>shared_z_release\<close> is \<open>mpc_release\<close> (keys built from a seed and fair bits, every opened
  square given to the adversary, Shamir over GF(3329)) for a key function whose secret vector
  has two parts, with decapsulation \<open>dec_shared decaps_z G\<close>. The one assumption beyond
  \<open>mpc_release\<close> is \<open>r_indep\<close>: the second part of the vector is distributed as \<open>rgen\<close> and is
  independent of the public key and the first part, which are distributed as \<open>keys0\<close>.
  \<open>keys0\<close> is the key generation of the KEM on the right-hand side; \<open>zgen\<close> is the distribution
  of its implicit-rejection value.
\<close>

locale shared_z_release =
  mpc_release rho_gen key_of nbits encaps "dec_shared decaps_z G" kem_key_gen n d slot_list
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite + 'w::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and G :: "('w \<Rightarrow> gf3329) \<Rightarrow> 'z"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list" +
  fixes keys0 :: "('ek \<times> ('m \<Rightarrow> gf3329)) spmf"
    and rgen :: "('w \<Rightarrow> gf3329) spmf"
    and zgen :: "'z spmf"
  assumes r_indep: "bits_keygen = do { (ek, s) \<leftarrow> keys0; r \<leftarrow> rgen; return_spmf (ek, vjoin (s, r)) }"
begin

sublocale kz: kem_derived_z keys0 encaps decaps_z kem_key_gen zgen .

lemma bits_keygen_g: "bits_keygen = map_spmf (apsnd vjoin) (kz.keygen_g rgen)"
  by (simp add: r_indep kz.keygen_g_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)

text \<open>The single-key IND-CCA game of the release theorem is the game of the KEM with z = G r.\<close>

lemma cca_game_shared:
  "cca_game b \<B> = kem.cca_game (kz.keygen_g rgen) encaps (kz.decaps_g G) kem_key_gen b \<B>"
proof -
  have d: "(\<lambda>ek dk. dec_shared decaps_z G ek (vjoin dk)) = kz.decaps_g G"
    by (simp add: fun_eq_iff dec_shared_def kz.decaps_g_def)
  show ?thesis unfolding bits_keygen_g cca_game_recode d ..
qed

text \<open>The right-hand side for one reduction \<open>\<B>\<close>: its IND-CCA advantage against the uniform-z
  KEM, and the two pseudorandom-generator terms for G.\<close>

definition sz_bound :: "('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> real" where
  "sz_bound \<B> = kem.cca_adv kz.keygen_z encaps kz.decaps_pair kem_key_gen \<B>
     + dist_adv (map_spmf G rgen) zgen (kz.z_dist True \<B>)
     + dist_adv (map_spmf G rgen) zgen (kz.z_dist False \<B>)"

theorem shared_z_cca: "cca_adv \<B> \<le> sz_bound \<B>"
  unfolding cca_adv_def cca_game_shared sz_bound_def
  using kz.shared_z_step[of rgen G \<B>] by (simp add: kem.cca_adv_def)

text \<open>
  The release bound in the standard model. Against keys from the ideal key generation, with
  every opened square given to the adversary and with z = G r for the shared r, the release
  advantage is at most the number of slots times (IND-CCA advantage of the uniform-z KEM for
  the same explicit reduction as before + two pseudorandom-generator terms for G).
\<close>

theorem shared_z_leak_secure:
  "leak_adv \<A> \<le> length slot_list * sz_bound (leak_reduction \<A>)"
proof -
  have "leak_adv \<A> \<le> length slot_list * cca_adv (leak_reduction \<A>)" by (rule mpc_release_secure)
  also have "\<dots> \<le> length slot_list * sz_bound (leak_reduction \<A>)"
    by (rule mult_left_mono[OF shared_z_cca]) simp
  finally show ?thesis .
qed

end

section \<open>The implicit-rejection value as the integer of r\<close>

text \<open>
  The code computes z from the shared randomness r without a hash (\<open>release::z_from_shared\<close>):
  r is a list of k field elements (k = 34), read as the integer \<open>\<Sum> r\<^sub>i q\<^sup>i\<close> with q = 3329, and
  z is that integer modulo \<open>2^256\<close> (written as 32 little-endian bytes; here z is the integer
  below \<open>2^256\<close>). For uniform r the integer is uniform below \<open>N = q^k\<close>, and a uniform value
  below N reduced modulo M is at statistical distance \<open>b (M - b) / (N M)\<close> from uniform, where
  \<open>b = N mod M\<close>. So the two terms that a generator G would contribute to the bound are at most
  that number for every distinguisher: no assumption, no oracle.
\<close>

lemma sum_mod_blocks:
  fixes g :: "nat \<Rightarrow> real"
  assumes M: "0 < M" and b: "b \<le> M"
  shows "(\<Sum>x<a * M + b. g (x mod M)) = real a * (\<Sum>c<M. g c) + (\<Sum>c<b. g c)"
proof -
  have blk: "(\<Sum>x\<in>{m * M..<m * M + k}. g (x mod M)) = (\<Sum>c<k. g c)" if "k \<le> M" for m k
  proof -
    have "(\<Sum>x\<in>{m * M..<m * M + k}. g (x mod M)) = (\<Sum>i\<in>{0..<k}. g ((i + m * M) mod M))"
      using sum.shift_bounds_nat_ivl[of "\<lambda>x. g (x mod M)" 0 "m * M" k] by (simp add: add.commute)
    also have "\<dots> = (\<Sum>i\<in>{0..<k}. g i)" by (rule sum.cong[OF refl]) (use that in simp)
    finally show ?thesis by (simp add: lessThan_atLeast0)
  qed
  have "(\<Sum>x<a * M. g (x mod M)) = (\<Sum>m<a. \<Sum>x\<in>{m * M..<m * M + M}. g (x mod M))"
    by (rule sum.nat_group[symmetric])
  also have "\<dots> = (\<Sum>m<a. \<Sum>c<M. g c)" by (simp add: blk)
  also have "\<dots> = real a * (\<Sum>c<M. g c)" by simp
  finally have full: "(\<Sum>x<a * M. g (x mod M)) = real a * (\<Sum>c<M. g c)" .
  have "(\<Sum>x<a * M + b. g (x mod M)) = (\<Sum>x\<in>{0..<a * M}. g (x mod M)) + (\<Sum>x\<in>{a * M..<a * M + b}. g (x mod M))"
    by (simp add: lessThan_atLeast0 sum.atLeastLessThan_concat)
  then show ?thesis using full blk[OF b, of a] by (simp add: lessThan_atLeast0)
qed

text \<open>For every distinguisher: a uniform value below N reduced modulo M, against a uniform
  value below M.\<close>

lemma mod_uniform_dist:
  fixes D :: "nat \<Rightarrow> bool spmf"
  assumes M: "0 < M" and N: "0 < N"
  shows "dist_adv (map_spmf (\<lambda>x. x mod M) (spmf_of_set {..<N})) (spmf_of_set {..<M}) D
       \<le> real ((N mod M) * (M - N mod M)) / real (N * M)"
proof -
  define g where "g c = spmf (D c) True" for c
  define a where "a = N div M"
  define b where "b = N mod M"
  have Nab: "N = a * M + b" by (simp add: a_def b_def)
  have bM: "b < M" using M by (simp add: b_def)
  have g0: "0 \<le> g c" and g1: "g c \<le> 1" for c by (simp_all add: g_def pmf_le_1)
  define S1 where "S1 = (\<Sum>c<b. g c)"
  define S2 where "S2 = (\<Sum>c\<in>{b..<M}. g c)"
  have S: "(\<Sum>c<M. g c) = S1 + S2"
    using bM by (simp add: S1_def S2_def lessThan_atLeast0 sum.atLeastLessThan_concat)
  have S1b: "0 \<le> S1" "S1 \<le> real b"
    using sum_bounded_above[of "{..<b}" g 1] g1 by (simp_all add: S1_def sum_nonneg g0)
  have S2b: "0 \<le> S2" "S2 \<le> real M - real b"
    using sum_bounded_above[of "{b..<M}" g 1] g1 bM by (simp_all add: S2_def sum_nonneg g0 of_nat_diff)
  have L: "spmf (map_spmf (\<lambda>x. x mod M) (spmf_of_set {..<N}) \<bind> D) True = (real a * (S1 + S2) + S1) / real N"
  proof -
    have "spmf (map_spmf (\<lambda>x. x mod M) (spmf_of_set {..<N}) \<bind> D) True = (\<Sum>x<N. g (x mod M)) / real N"
      by (simp add: bind_map_spmf o_def spmf_bind integral_spmf_of_set g_def)
    also have "(\<Sum>x<N. g (x mod M)) = real a * (S1 + S2) + S1"
      unfolding Nab using sum_mod_blocks[OF M, of b g a] bM by (simp add: S S1_def)
    finally show ?thesis .
  qed
  have R: "spmf (spmf_of_set {..<M} \<bind> D) True = (S1 + S2) / real M"
    by (simp add: spmf_bind integral_spmf_of_set g_def[symmetric] S)
  have rN: "real N = real a * real M + real b" by (simp add: Nab)
  have rM: "0 < real M" and rNp: "0 < real N" using M N by simp_all
  have id: "(real a * (S1 + S2) + S1) / real N - (S1 + S2) / real M
      = ((real M - real b) * S1 - real b * S2) / (real N * real M)"
    using rM rNp by (simp add: rN field_simps)
  have up: "(real M - real b) * S1 - real b * S2 \<le> real b * (real M - real b)"
  proof -
    have "(real M - real b) * S1 \<le> (real M - real b) * real b" using S1b(2) bM by (intro mult_left_mono) simp_all
    moreover have "0 \<le> real b * S2" using S2b(1) by simp
    ultimately show ?thesis by (simp add: mult.commute)
  qed
  have lo: "- (real b * (real M - real b)) \<le> (real M - real b) * S1 - real b * S2"
  proof -
    have "real b * S2 \<le> real b * (real M - real b)" using S2b(2) by (intro mult_left_mono) simp_all
    moreover have "0 \<le> (real M - real b) * S1" using S1b(1) bM by simp
    ultimately show ?thesis by simp
  qed
  have "\<bar>((real M - real b) * S1 - real b * S2) / (real N * real M)\<bar> \<le> (real b * (real M - real b)) / (real N * real M)"
  proof -
    have "\<bar>(real M - real b) * S1 - real b * S2\<bar> \<le> real b * (real M - real b)" using up lo by (simp add: abs_le_iff)
    then show ?thesis using rM rNp by (simp add: abs_divide divide_right_mono)
  qed
  note fin = this
  have rb: "real (M - b) = real M - real b" using bM by (simp add: of_nat_diff)
  show ?thesis
    unfolding dist_adv_def L R id b_def[symmetric] using fin by (simp add: rb)
qed

text \<open>The integer of a list of field elements, least significant first.\<close>

primrec zint :: "gf3329 list \<Rightarrow> nat" where
  "zint [] = 0"
| "zint (x # xs) = gf_res x + 3329 * zint xs"

lemma zint_lt: "zint xs < 3329 ^ length xs"
proof (induction xs)
  case Nil show ?case by simp
next
  case (Cons a xs)
  have "3329 * (zint xs + 1) \<le> 3329 * 3329 ^ length xs" using Cons.IH by (intro mult_le_mono2) simp
  then show ?case using gf_res_lt[of a] by simp
qed

lemma zint_inj: "length xs = length ys \<Longrightarrow> zint xs = zint ys \<Longrightarrow> xs = ys"
proof (induction xs ys rule: list_induct2)
  case Nil show ?case by simp
next
  case (Cons a xs b ys)
  have m: "(gf_res c + 3329 * k) mod 3329 = gf_res c" and dv: "(gf_res c + 3329 * k) div 3329 = k" for c k
    using gf_res_lt[of c] by simp_all
  have e: "gf_res a + 3329 * zint xs = gf_res b + 3329 * zint ys" using Cons.prems by simp
  have "gf_res a = gf_res b" using arg_cong[OF e, of "\<lambda>v. v mod 3329"] by (simp only: m)
  then have ab: "a = b" using inj_gf_res by (simp add: inj_def)
  have "zint xs = zint ys" using arg_cong[OF e, of "\<lambda>v. v div 3329"] by (simp only: dv)
  then show ?case using Cons.IH ab by simp
qed

text \<open>\<open>wl\<close> lists the coordinates of r in the order of the code. \<open>z_of wl r\<close> is z.\<close>

definition z_of :: "'w list \<Rightarrow> ('w \<Rightarrow> gf3329) \<Rightarrow> nat" where
  "z_of wl r = zint (map r wl) mod 2 ^ 256"

lemma zint_uniform:
  assumes wl: "distinct wl" "set wl = (UNIV :: 'w::finite set)"
  shows "map_spmf (\<lambda>r. zint (map r wl)) (spmf_of_set (UNIV :: ('w \<Rightarrow> gf3329) set)) = spmf_of_set {..<3329 ^ length wl}"
proof -
  let ?f = "\<lambda>r :: 'w \<Rightarrow> gf3329. zint (map r wl)"
  have inj: "inj ?f"
  proof (rule injI)
    fix r r' :: "'w \<Rightarrow> gf3329" assume "zint (map r wl) = zint (map r' wl)"
    then have "map r wl = map r' wl" by (intro zint_inj) simp_all
    then have "r w = r' w" for w using wl(2) by (auto simp add: map_eq_conv)
    then show "r = r'" by (rule ext)
  qed
  have sub: "range ?f \<subseteq> {..<3329 ^ length wl}" using zint_lt[of "map r wl" for r] by auto
  have "card (UNIV :: ('w \<Rightarrow> gf3329) set) = card (PiE (UNIV :: 'w set) (\<lambda>_. UNIV :: gf3329 set))" by simp
  also have "\<dots> = 3329 ^ CARD('w)" by (subst card_PiE) (simp_all add: card_gf3329)
  also have "CARD('w) = length wl" using distinct_card[OF wl(1)] wl(2) by simp
  finally have cu: "card (UNIV :: ('w \<Rightarrow> gf3329) set) = 3329 ^ length wl" .
  have "card (range ?f) = 3329 ^ length wl" using card_image[OF inj] cu by simp
  then have "range ?f = {..<3329 ^ length wl}" using sub by (intro card_subset_eq) simp_all
  then show ?thesis using map_spmf_of_set_inj_on[OF inj] by simp
qed

text \<open>The distance of z from uniform for k field elements, and its value for the code's k.\<close>

definition z_eps :: "nat \<Rightarrow> real" where
  "z_eps k = real ((3329 ^ k mod 2 ^ 256) * (2 ^ 256 - 3329 ^ k mod 2 ^ 256)) / real (3329 ^ k * 2 ^ 256)"

theorem z_of_uniform:
  assumes wl: "distinct wl" "set wl = (UNIV :: 'w::finite set)"
  shows "dist_adv (map_spmf (z_of wl) (spmf_of_set (UNIV :: ('w \<Rightarrow> gf3329) set))) (spmf_of_set {..<2 ^ 256}) D \<le> z_eps (length wl)"
proof -
  have "map_spmf (z_of wl) (spmf_of_set (UNIV :: ('w \<Rightarrow> gf3329) set))
      = map_spmf (\<lambda>x. x mod 2 ^ 256) (map_spmf (\<lambda>r. zint (map r wl)) (spmf_of_set UNIV))"
    by (simp add: spmf.map_comp o_def z_of_def[abs_def])
  also have "\<dots> = map_spmf (\<lambda>x. x mod 2 ^ 256) (spmf_of_set {..<3329 ^ length wl})"
    by (simp only: zint_uniform[OF wl])
  finally show ?thesis
    unfolding z_eps_def using mod_uniform_dist[of "2 ^ 256" "3329 ^ length wl" D] by simp
qed

lemma z_eps_nonneg: "0 \<le> z_eps k"
  by (simp add: z_eps_def)

text \<open>With 34 field elements the distance is below \<open>2^-148\<close> (it is about \<open>2^-148.57\<close>).\<close>

lemma z_eps_34: "z_eps 34 < 1 / 2 ^ 148"
  unfolding z_eps_def by simp

section \<open>The release bound for z as the integer of r\<close>

text \<open>
  \<open>int_z_release\<close> is \<open>shared_z_release\<close> for the code's map: r uniform on \<open>'w \<Rightarrow> gf3329\<close>,
  \<open>G = z_of wl\<close>, z uniform below \<open>2^256\<close>. The two terms for G are replaced by twice the
  distance \<open>z_eps (length wl)\<close>.
\<close>

locale int_z_release =
  shared_z_release rho_gen key_of nbits encaps decaps_z "z_of wl" kem_key_gen n d slot_list
    keys0 "spmf_of_set UNIV" "spmf_of_set {..<2 ^ 256}"
  for rho_gen :: "'rho spmf"
    and key_of :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite + 'w::finite \<Rightarrow> gf3329)"
    and nbits :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> 'c \<Rightarrow> 'k option"
    and wl :: "'w list"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list"
    and keys0 :: "('ek \<times> ('m \<Rightarrow> gf3329)) spmf" +
  assumes wl: "distinct wl" "set wl = UNIV"
begin

definition iz_bound :: "('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> real" where
  "iz_bound \<B> = kem.cca_adv kz.keygen_z encaps kz.decaps_pair kem_key_gen \<B> + 2 * z_eps (length wl)"

lemma sz_bound_int: "sz_bound \<B> \<le> iz_bound \<B>"
  unfolding sz_bound_def iz_bound_def
  using z_of_uniform[OF wl, of "kz.z_dist True \<B>"] z_of_uniform[OF wl, of "kz.z_dist False \<B>"] by simp

theorem int_z_cca: "cca_adv \<B> \<le> iz_bound \<B>"
  using shared_z_cca[of \<B>] sz_bound_int[of \<B>] by simp

text \<open>
  The release bound for the code's z. Against keys from the ideal key generation, with every
  opened square given to the adversary and with z the integer of the shared r modulo \<open>2^256\<close>,
  the release advantage is at most the number of slots times (IND-CCA advantage of the
  uniform-z KEM for the explicit reduction + twice the distance of z from uniform).
\<close>

theorem int_z_leak_secure:
  "leak_adv \<A> \<le> length slot_list * iz_bound (leak_reduction \<A>)"
proof -
  have "leak_adv \<A> \<le> length slot_list * cca_adv (leak_reduction \<A>)" by (rule mpc_release_secure)
  also have "\<dots> \<le> length slot_list * iz_bound (leak_reduction \<A>)"
    by (rule mult_left_mono[OF int_z_cca]) simp
  finally show ?thesis .
qed

end

section \<open>The ideal key generation with r an independent uniform vector\<close>

text \<open>
  The committee produces r as the code does: a vector of uniform field elements, shared like
  the secret vector, never squared, with nothing about it opened. In the ideal key generation r
  is therefore an independent uniform draw; it is passed to the key function together with the
  seed (unlike the seed it is not part of the public key). \<open>key_of0\<close>, \<open>nbits0\<close> are the key
  function and bit count of the KEM itself; the opened squares the adversary is given are those
  of the bits of s and e, and there are none for r.
\<close>

locale mpc_shared_z =
  fixes rho_gen :: "'rho spmf"
    and key_of0 :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits0 :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> 'z \<Rightarrow> 'c \<Rightarrow> 'k option"
    and G :: "('w::finite \<Rightarrow> gf3329) \<Rightarrow> 'z"
    and kem_key_gen :: "'k spmf"
    and zgen :: "'z spmf"
    and n d :: nat
    and slot_list :: "'slot list"
  assumes msz_distinct_slots: "distinct slot_list"
    and msz_slots_nonempty: "slot_list \<noteq> []"
    and msz_d_less_n: "d < n"
    and msz_n_le: "n \<le> 3328"
    and msz_lossless_rho: "lossless_spmf rho_gen"
begin

lemmas msz_axs = msz_distinct_slots msz_slots_nonempty msz_d_less_n msz_n_le msz_lossless_rho

definition key_of :: "'rho \<times> ('w \<Rightarrow> gf3329) \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m + 'w \<Rightarrow> gf3329)" where
  "key_of \<rho>r bs = (fst (key_of0 (fst \<rho>r) bs), vjoin (snd (key_of0 (fst \<rho>r) bs), snd \<rho>r))"

text \<open>The ideal randomness of the KEM's own key, its key generation, and the distribution of r.\<close>

definition ideal0 :: "('rho \<times> bool list) spmf" where
  "ideal0 = pair_spmf rho_gen (iid nbits0 coin_spmf)"

definition keys0 :: "('ek \<times> ('m \<Rightarrow> gf3329)) spmf" where
  "keys0 = map_spmf (\<lambda>x. key_of0 (fst x) (snd x)) ideal0"

definition rgen :: "('w \<Rightarrow> gf3329) spmf" where
  "rgen = spmf_of_set UNIV"

end

sublocale mpc_shared_z \<subseteq> sz: shared_z_release "pair_spmf rho_gen rgen" key_of nbits0 encaps decaps_z G kem_key_gen n d slot_list
    keys0 rgen zgen
proof (intro shared_z_release.intro shared_z_release_axioms.intro)
  show m: "mpc_release (pair_spmf rho_gen rgen) n d slot_list"
    by unfold_locales (simp_all add: msz_axs rgen_def pair_spmf_alt_def)
  interpret m: mpc_release "pair_spmf rho_gen rgen" key_of nbits0 encaps "dec_shared decaps_z G" kem_key_gen n d slot_list
    by (rule m)
  have "m.bits_keygen = rho_gen \<bind> (\<lambda>\<rho>. rgen \<bind> (\<lambda>r. iid nbits0 coin_spmf \<bind> (\<lambda>bs.
      return_spmf (fst (key_of0 \<rho> bs), vjoin (snd (key_of0 \<rho> bs), r)))))"
    by (subst m.bits_keygen_def) (simp add: key_of_def pair_spmf_alt_def bind_spmf_assoc)
  also have "\<dots> = rho_gen \<bind> (\<lambda>\<rho>. iid nbits0 coin_spmf \<bind> (\<lambda>bs. rgen \<bind> (\<lambda>r.
      return_spmf (fst (key_of0 \<rho> bs), vjoin (snd (key_of0 \<rho> bs), r)))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = keys0 \<bind> (\<lambda>(ek, s). rgen \<bind> (\<lambda>r. return_spmf (ek, vjoin (s, r))))"
    by (simp add: keys0_def ideal0_def pair_spmf_alt_def bind_map_spmf o_def split_def bind_spmf_assoc
        map_spmf_conv_bind_spmf)
  finally show "m.bits_keygen = keys0 \<bind> (\<lambda>(ek, s). rgen \<bind> (\<lambda>r. return_spmf (ek, vjoin (s, r))))" .
qed

context mpc_shared_z
begin

text \<open>
  Seeded key generation of the KEM on the right-hand side, as FIPS 203 has it: a short seed is
  expanded into \<open>\<rho>\<close> and the bits, the key is \<open>key_of0\<close> of them, and z is an independent draw.
  There is no r in this KEM.
\<close>

definition kgz :: "('rho \<times> bool list) \<times> 'z \<Rightarrow> 'ek \<times> (('m \<Rightarrow> gf3329) \<times> 'z)" where
  "kgz xz = (fst (key_of0 (fst (fst xz)) (snd (fst xz))), (snd (key_of0 (fst (fst xz)) (snd (fst xz))), snd xz))"

definition std_keygen :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list) \<Rightarrow> ('ek \<times> (('m \<Rightarrow> gf3329) \<times> 'z)) spmf" where
  "std_keygen seed_gen expand = map_spmf kgz (pair_spmf (map_spmf expand seed_gen) zgen)"

lemma keygen_z_ideal: "sz.kz.keygen_z = map_spmf kgz (pair_spmf ideal0 zgen)"
  unfolding sz.kz.keygen_z_def
  by (simp add: keys0_def kgz_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)

text \<open>The distinguisher for the seed expansion: build the key from the given (\<open>\<rho>\<close>, bits), draw z,
  and run the IND-CCA game with bit b.\<close>

definition seed_dist :: "bool \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> 'rho \<times> bool list \<Rightarrow> bool spmf" where
  "seed_dist b \<B> x = zgen \<bind> (\<lambda>z. cca_run kgz encaps sz.kz.decaps_pair kem_key_gen b \<B> (x, z))"

theorem uz_seeded:
  "kem.cca_adv sz.kz.keygen_z encaps sz.kz.decaps_pair kem_key_gen \<B>
   \<le> kem.cca_adv (std_keygen seed_gen expand) encaps sz.kz.decaps_pair kem_key_gen \<B>
     + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist True \<B>)
     + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist False \<B>)"
proof -
  have e: "dist_adv (pair_spmf p zgen) (pair_spmf q zgen) (cca_run kgz encaps sz.kz.decaps_pair kem_key_gen b \<B>)
      = dist_adv p q (seed_dist b \<B>)" for p q b
    by (simp add: dist_adv_def pair_spmf_alt_def bind_spmf_assoc seed_dist_def[abs_def])
  show ?thesis unfolding keygen_z_ideal std_keygen_def e[symmetric] by (rule cca_adv_randomness)
qed

text \<open>The whole right-hand side for one reduction and an arbitrary map G: IND-CCA of the KEM
  with seeded key generation and uniform z, the two terms for the seed expansion, the two terms
  for G on r.\<close>

definition std_bound :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list)
    \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> real" where
  "std_bound seed_gen expand \<B> =
     kem.cca_adv (std_keygen seed_gen expand) encaps sz.kz.decaps_pair kem_key_gen \<B>
     + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist True \<B>)
     + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist False \<B>)
     + dist_adv (map_spmf G rgen) zgen (sz.kz.z_dist True \<B>)
     + dist_adv (map_spmf G rgen) zgen (sz.kz.z_dist False \<B>)"

lemma sz_bound_std: "sz.sz_bound \<B> \<le> std_bound seed_gen expand \<B>"
  unfolding sz.sz_bound_def std_bound_def using uz_seeded[of \<B> seed_gen expand] by linarith

theorem mpc_shared_z_leak_secure:
  "sz.leak_adv \<A> \<le> length slot_list * std_bound seed_gen expand (sz.leak_reduction \<A>)"
proof -
  have "sz.leak_adv \<A> \<le> length slot_list * sz.sz_bound (sz.leak_reduction \<A>)" by (rule sz.shared_z_leak_secure)
  also have "\<dots> \<le> length slot_list * std_bound seed_gen expand (sz.leak_reduction \<A>)"
    by (rule mult_left_mono[OF sz_bound_std]) simp
  finally show ?thesis .
qed

end

text \<open>
  The code's form: \<open>G = z_of wl\<close>, z uniform below \<open>2^256\<close>. The bound has no term that depends
  on an assumption about a generator: IND-CCA of the KEM with seeded key generation and
  uniform z, the two terms of the seed expansion, and twice the distance of z from uniform.
\<close>

locale mpc_int_z =
  mpc_shared_z rho_gen key_of0 nbits0 encaps decaps_z "z_of wl" kem_key_gen "spmf_of_set {..<2 ^ 256}" n d slot_list
  for rho_gen :: "'rho spmf"
    and key_of0 :: "'rho \<Rightarrow> bool list \<Rightarrow> 'ek \<times> ('m::finite \<Rightarrow> gf3329)"
    and nbits0 :: nat
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps_z :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> 'c \<Rightarrow> 'k option"
    and wl :: "'w::finite list"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list" +
  assumes miz_wl: "distinct wl" "set wl = UNIV"

sublocale mpc_int_z \<subseteq> iz: int_z_release "pair_spmf rho_gen rgen" key_of nbits0 encaps decaps_z wl kem_key_gen n d slot_list keys0
  using sz.shared_z_release_axioms miz_wl
  by (simp add: int_z_release_def int_z_release_axioms_def rgen_def)

context mpc_int_z
begin

definition int_bound :: "'seed spmf \<Rightarrow> ('seed \<Rightarrow> 'rho \<times> bool list)
    \<Rightarrow> ('ek \<Rightarrow> (bool, 'c cca_call, ('c, 'k) cca_ret) gpv) \<Rightarrow> real" where
  "int_bound seed_gen expand \<B> =
     kem.cca_adv (std_keygen seed_gen expand) encaps sz.kz.decaps_pair kem_key_gen \<B>
     + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist True \<B>)
     + dist_adv ideal0 (map_spmf expand seed_gen) (seed_dist False \<B>)
     + 2 * z_eps (length wl)"

lemma std_bound_int: "std_bound seed_gen expand \<B> \<le> int_bound seed_gen expand \<B>"
  unfolding std_bound_def int_bound_def rgen_def
  using z_of_uniform[OF miz_wl, of "sz.kz.z_dist True \<B>"] z_of_uniform[OF miz_wl, of "sz.kz.z_dist False \<B>"] by simp

text \<open>
  The release bound against standard key generation for the code's z: the release advantage is
  at most the number of slots times (IND-CCA advantage against the KEM whose key is expanded
  from a seed and whose z is uniform + two seed-expansion terms + twice the distance of z from
  uniform, which for 34 field elements is below \<open>2^-148\<close>).
\<close>

theorem mpc_int_z_leak_secure:
  "sz.leak_adv \<A> \<le> length slot_list * int_bound seed_gen expand (sz.leak_reduction \<A>)"
proof -
  have "sz.leak_adv \<A> \<le> length slot_list * std_bound seed_gen expand (sz.leak_reduction \<A>)"
    by (rule mpc_shared_z_leak_secure)
  also have "\<dots> \<le> length slot_list * int_bound seed_gen expand (sz.leak_reduction \<A>)"
    by (rule mult_left_mono[OF std_bound_int]) simp
  finally show ?thesis .
qed

lemma z_eps_code: "length wl = 34 \<Longrightarrow> z_eps (length wl) < 1 / 2 ^ 148"
  using z_eps_34 by simp

end

text \<open>
  Instances. \<open>toy_sz\<close>: the toy KEM of \<open>GF3329\<close> (insecure, so that no advantage is forced to
  0), one bit for the key, one field element r, z a boolean, G r true iff r is at most 1664;
  four parties, degree 2, three slots. \<open>toy_iz\<close>: the same key with z the integer of r, for
  one field element (the distance \<open>z_eps 1\<close> is then large: with one element z takes 3329 of
  the \<open>2^256\<close> values). \<open>toy_iz34\<close>: the same with r indexed by a type of 34 elements, the
  code's count, where \<open>z_eps_code\<close> applies.
\<close>

global_interpretation toy_sz: mpc_shared_z "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s z c. if z then toy_decaps ek s c else None" "\<lambda>r :: unit \<Rightarrow> gf3329. gf_bit (r ())"
  "spmf_of_set UNIV" coin_spmf 4 2 "[0, 1, 2 :: nat]"
  by unfold_locales simp_all

global_interpretation toy_iz: mpc_int_z "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s (z :: nat) c. if even z then toy_decaps ek s c else None" "[()]"
  "spmf_of_set UNIV" 4 2 "[0, 1, 2 :: nat]"
  by unfold_locales (simp_all add: UNIV_unit)

global_interpretation toy_iz34: mpc_int_z "return_spmf ()"
  "\<lambda>_ bs. (of_bool (hd bs) + 1, \<lambda>_ :: unit. of_bool (hd bs))" 1
  toy_encaps "\<lambda>ek s (z :: nat) c. if even z then toy_decaps ek s c else None" "Enum.enum :: 34 list"
  "spmf_of_set UNIV" 4 2 "[0, 1, 2 :: nat]"
  by unfold_locales (simp_all add: enum_distinct UNIV_enum[symmetric])

lemma toy_iz34_eps: "z_eps (length (Enum.enum :: 34 list)) < 1 / 2 ^ 148"
  by (rule toy_iz34.z_eps_code) (simp add: card_UNIV_length_enum[symmetric])

end
