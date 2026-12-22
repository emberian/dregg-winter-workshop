theory Packed_Code_Session
  imports Packed_Chunk Packed_Refill Packed_Chunk_Toy
begin

text \<open>
  The code's squaring step makes the packed session an instance of \<open>packed_session\<close>, and so,
  with the stored blocks and the randomness behind z, of \<open>chunk_keygen\<close>.

  \<open>packed_session\<close> asks three things of the squaring step: the public data and the bits of
  the l keys are independent and the bits fair (\<open>ps_split\<close>), the bit rows are polynomials of
  degree \<open>\<tau> + 2l - 2\<close> (\<open>ps_bits\<close>), and at slot u they are key u's bits (\<open>ps_bit_slot\<close>).
  \<open>Packed_Refill\<close> proves them for the code's step (\<open>Round::Roots\<close>, the dead-slot refill,
  the closure \<open>bit\<close> of \<open>Round::TSend\<close>): \<open>refill_S1_lists\<close>, \<open>refill_S2\<close>, \<open>bsh_slot\<close>. Here
  they are put in the locale's shape. The selection \<open>'sec\<close> is the table x of slot values
  (rows \<open>'b + 's\<close>: bit rows and spares, at the slots \<open>'u\<close>), drawn uniformly given that the
  announced squares are sufficient (\<open>sgen\<close>); the public data is the table of squares
  (\<open>sqf\<close>); the slot points are \<open>\<beta>\<close> of an enumeration \<open>ul\<close> of the slots; key i's bits are
  \<open>bitf x (ul ! i)\<close> over the bit list.
\<close>

locale code_squaring = core_session rho_gen enc rho_of that_of A Ls Le bl encaps decaps kem_key_gen n d slot_list
    + rf: refill \<beta> bl sl
  for rho_gen :: "'rho spmf"
    and enc :: "'rho \<Rightarrow> ('m::finite \<Rightarrow> gf3329) \<Rightarrow> 'ek"
    and rho_of :: "'ek \<Rightarrow> 'rho"
    and that_of :: "'ek \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and A :: "'rho \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and Ls Le :: "('b::finite \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)"
    and bl :: "'b list"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> ('m + 'w::finite \<Rightarrow> gf3329) \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and slot_list :: "'slot list"
    and \<beta> :: "'u::finite \<Rightarrow> gf3329"
    and sl :: "'s::finite list" +
  fixes ul :: "'u list" and \<tau> :: nat and ls :: nat and blk :: "('m \<Rightarrow> gf3329) \<Rightarrow> ('tb::finite \<Rightarrow> gf3329) list"
  assumes ul: "distinct ul" "set ul = UNIV"
    and slot_pts: "distinct (map \<beta> ul @ gf_points n)"
    and tau: "d \<le> \<tau>" "\<tau> + length ul \<le> n"
    and ls_le: "ls \<le> length ul"
    and blk_len: "\<And>s. length (blk s) = ls"
begin

definition xsl :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> ('b + 's \<Rightarrow> gf3329) list" where
  "xsl x = map (\<lambda>u r. x (r, u)) ul"

definition bitsof :: "(('b + 's) \<times> 'u \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> bool list" where
  "bitsof x i = map (rf.bitf x (ul ! i)) bl"

lemma card_u: "CARD('u) = length ul"
  using distinct_card[OF ul(1)] ul(2) by simp

lemma split_code:
  "map_spmf (\<lambda>s. (rf.sqf s, map (bitsof s) [0..<length (map \<beta> ul)])) rf.sgen
   = pair_spmf rf.ygen (iid (length (map \<beta> ul)) (iid (length bl) coin_spmf))"
proof -
  have "map (bitsof s) [0..<length ul] = map (\<lambda>u. map (rf.bitf s u) bl) ul" for s
  proof -
    have "map (bitsof s) [0..<length ul] = map (\<lambda>u. map (rf.bitf s u) bl) (map ((!) ul) [0..<length ul])"
      by (simp add: bitsof_def)
    also have "map ((!) ul) [0..<length ul] = ul" by (rule map_nth)
    finally show ?thesis .
  qed
  then show ?thesis using rf.refill_S1_lists[OF ul] by simp
qed

lemma bits_code:
  assumes sec: "sec \<in> set_spmf rf.sgen" and lcs: "length cs = \<tau> + length (map \<beta> ul)"
    and sl0: "map (pev cs) (map \<beta> ul) = xsl sec"
  shows "pdeg (\<tau> + 2 * length (map \<beta> ul) - 1) (\<lambda>x. rf.bsh (rf.sqf sec) x (pev cs x))"
proof -
  have at: "pev cs (\<beta> u) = (\<lambda>r. sec (r, u))" for u
  proof -
    have "u \<in> set ul" using ul(2) by simp
    then show ?thesis using sl0 by (auto simp add: xsl_def map_eq_conv)
  qed
  have sv: "rf.slotv cs = sec" by (simp add: rf.slotv_def at fun_eq_iff)
  have len: "0 < length cs" using lcs ul(2) by (cases ul) auto
  have suf: "rf.sufficient (rf.sqf (rf.slotv cs))" unfolding sv by (rule rf.sgen_sufficient[OF sec])
  obtain Bc where Bc: "length Bc = length cs + CARD('u) - 1" "\<forall>x. pev Bc x = rf.bsh (rf.sqf (rf.slotv cs)) x (pev cs x)"
    using rf.refill_S2[OF len suf] by blast
  have "length Bc = \<tau> + 2 * length (map \<beta> ul) - 1" using Bc(1) lcs card_u by simp
  then show ?thesis unfolding pdeg_def using Bc(2) sv by metis
qed

lemma bit_slot_code:
  assumes sec: "sec \<in> set_spmf rf.sgen" and u: "u < length (map \<beta> ul)"
  shows "rf.bsh (rf.sqf sec) (map \<beta> ul ! u) (xsl sec ! u) = core_session.bvec bl (bitsof sec u)"
proof (rule ext)
  fix b :: 'b
  have suf: "rf.sufficient (rf.sqf sec)" by (rule rf.sgen_sufficient[OF sec])
  have "rf.bsh (rf.sqf sec) (map \<beta> ul ! u) (xsl sec ! u) b = rf.bsh (rf.sqf sec) (\<beta> (ul ! u)) (\<lambda>r. sec (r, ul ! u)) b"
    using u by (simp add: xsl_def)
  also have "\<dots> = of_bool (rf.bitf sec (ul ! u) b)" by (rule rf.bsh_slot[OF suf])
  also have "\<dots> = core_session.bvec bl (bitsof sec u) b"
    by (simp add: bvec_def bitsof_def idx)
  finally show "rf.bsh (rf.sqf sec) (map \<beta> ul ! u) (xsl sec ! u) b = core_session.bvec bl (bitsof sec u) b" .
qed

end

sublocale code_squaring \<subseteq> cps: packed_session rho_gen enc rho_of that_of A Ls Le bl encaps decaps kem_key_gen n d slot_list
    \<tau> "map \<beta> ul" ls blk rf.sgen xsl rf.sqf bitsof rf.bsh rf.ygen
proof unfold_locales
  show "distinct (map \<beta> ul @ gf_points n)" by (rule slot_pts)
  show "0 < length (map \<beta> ul)" using ul(2) by (cases ul) auto
  show "ls \<le> length (map \<beta> ul)" using ls_le by simp
  show "d \<le> \<tau>" "\<tau> + length (map \<beta> ul) \<le> n" using tau by simp_all
  show "length (blk s) = ls" for s by (rule blk_len)
  show "length (xsl sec) = length (map \<beta> ul)" for sec by (simp add: xsl_def)
  show "map_spmf (\<lambda>s. (rf.sqf s, map (bitsof s) [0..<length (map \<beta> ul)])) rf.sgen
      = pair_spmf rf.ygen (iid (length (map \<beta> ul)) (iid (length bl) coin_spmf))" by (rule split_code)
  show "pdeg (\<tau> + 2 * length (map \<beta> ul) - 1) (\<lambda>x. rf.bsh (rf.sqf sec) x (pev cs x))"
    if "sec \<in> set_spmf rf.sgen" "length cs = \<tau> + length (map \<beta> ul)" "map (pev cs) (map \<beta> ul) = xsl sec" for sec cs
    using that by (rule bits_code)
  show "rf.bsh (rf.sqf sec) (map \<beta> ul ! u) (xsl sec ! u) = core_session.bvec bl (bitsof sec u)"
    if "sec \<in> set_spmf rf.sgen" "u < length (map \<beta> ul)" for sec u
    using that by (rule bit_slot_code)
qed

text \<open>The selection is lossless: a table with no zero value has no dead slot, so it is sufficient.\<close>

lemma (in refill) lossless_sgen: "lossless_spmf sgen"
proof -
  define x0 :: "('b + 's) \<times> 'u \<Rightarrow> gf3329" where "x0 = (\<lambda>_. 1)"
  have "sufficient (sqf x0)" by (simp add: sufficient_def dl_def sqf_def x0_def)
  then have "x0 \<in> set_spmf sgen0" by (auto simp add: sgen0_def)
  then have "sgen0 \<noteq> return_pmf None" by auto
  then have "weight_spmf (mk_lossless sgen0) = 1" by (simp add: weight_mk_lossless)
  then show ?thesis by (simp add: sgen_def lossless_spmf_def)
qed

locale code_chunk = code_squaring +
  fixes \<kappa> :: nat
  assumes code_dvd: "length ul dvd length slot_list"

sublocale code_chunk \<subseteq> cpc: packed_chunk rho_gen enc rho_of that_of A Ls Le bl encaps decaps kem_key_gen n d slot_list
    \<tau> "map \<beta> ul" ls blk rf.sgen xsl rf.sqf bitsof rf.bsh rf.ygen \<kappa>
  by unfold_locales (simp_all add: code_dvd rf.lossless_sgen)

text \<open>
  The adaptive theorem for the packed session with the code's squaring step: the release game
  after S packed sessions of \<open>length ul\<close> keys each, with adaptive corruptions and aborts before
  the openings, is the release game on independent ideal keys run by a simulator.
\<close>

theorem (in code_chunk) code_packed_real_is_ideal: "cpc.ch.real_game b \<sigma> \<A> = cpc.pr.release_game b (cpc.ch.sim \<sigma> \<A>)"
  by (rule cpc.packed_chunk_real_is_ideal)

lemmas (in code_chunk) code_packed_secure = cpc.packed_chunk_secure

subsection \<open>An instance\<close>

text \<open>The toy core session, one slot (at the fifth field point), one spare row, \<open>\<tau> = 1\<close>, one
  stored block per key; three sessions of one key.\<close>

global_interpretation toy_code: code_chunk "return_spmf ()" "\<lambda>(\<rho> :: unit) (t :: unit \<Rightarrow> gf3329). t" "\<lambda>_. ()" "\<lambda>t. t"
  "\<lambda>_ s. s" "\<lambda>v _. v False" "\<lambda>v _. v True" "[False, True]"
  "\<lambda>ek. toy_encaps (ek ())" "\<lambda>ek (v :: unit + unit \<Rightarrow> gf3329). toy_decaps (ek ()) (fst (vsplit v))" "spmf_of_set UNIV" 4 1 "[0, 1, 2 :: nat]"
  "\<lambda>_ :: unit. tbs ! 0" "[() :: unit]" "[()]" 1 1 "\<lambda>s :: unit \<Rightarrow> gf3329. [s]" "Suc 0"
proof unfold_locales
  have t: "distinct (tbs @ gf_points 4)" by (rule tbs_points)
  have "tbs ! 0 \<in> set tbs" using tbs_len by simp
  then show "distinct (map (\<lambda>_ :: unit. tbs ! 0) [()] @ gf_points 4)" using t by auto
qed (simp_all add: inj_def UNIV_unit UNIV_bool tbs_len lossless_iid)

end
