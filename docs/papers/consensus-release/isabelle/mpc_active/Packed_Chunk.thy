theory Packed_Chunk
  imports Chunk_Keygen MPC_Adaptive.Packed_Session
begin

text \<open>
  The packed session as a session that yields several keys.

  \<open>Packed_Session\<close> proves, for the secret-vector part of a key, the fact a session of
  \<open>length bs\<close> keys has to provide (\<open>packed_static\<close>). This theory adds what the release game
  needs beside it and makes the packed session an instance of \<open>chunk_keygen\<close>:
  \<^item> the randomness behind z: per key an independent uniform vector with a sharing of degree
    d of its own, as the code deals it (family \<open>FZ\<close>, one secret at 0, not packed);
  \<^item> what a member keeps per key: its share of the stored blocks of that key joined with its
    share of that key's z;
  \<^item> the release game's sharing for such keys (\<open>pshare\<close>): the blocks of the secret vector on
    the first \<open>ls\<close> slot points with d free values, and z by Shamir at degree d; any d kept
    shares are uniform.
  The view, the opening and the simulated opening are those of \<open>Packed_Session\<close> with the
  corrupted members' shares of z added to the view. Nothing over z is opened.
\<close>

section \<open>Lists\<close>

lemma map_upt_cong: "(\<And>i. i < k \<Longrightarrow> f i = g i) \<Longrightarrow> map f [0..<k] = map g [0..<k]"
  by simp

lemma map_vjoin_zip: "map vjoin (zip (map f xs) (map g xs)) = map (\<lambda>x. vjoin (f x, g x)) xs"
  by (induction xs) simp_all

definition pc_JE :: "'e \<times> ('m \<Rightarrow> 'f) \<times> ('t \<Rightarrow> 'f) list \<Rightarrow> 'v \<times> ('w \<Rightarrow> 'f) \<times> ('w \<Rightarrow> 'f) list
    \<Rightarrow> 'e \<times> ('m + 'w \<Rightarrow> 'f) \<times> ('t + 'w \<Rightarrow> 'f) list" where
  "pc_JE e b = (fst e, vjoin (fst (snd e), fst (snd b)), map vjoin (zip (snd (snd e)) (snd (snd b))))"

definition pc_J where
  "pc_J a bl = (fst a, (fst (snd a), map fst bl),
     map_option (\<lambda>oe. (fst oe, map (\<lambda>(e, b). pc_JE e b) (zip (snd oe) bl))) (snd (snd a)))"

lemma pc_JE_maps: "pc_JE (ek, s, map f xs) (v, z, map g xs) = (ek, vjoin (s, z), map (\<lambda>x. vjoin (f x, g x)) xs)"
  by (simp add: pc_JE_def map_vjoin_zip)

lemma zipJ2: "length ys = k \<Longrightarrow> map (\<lambda>(e, b). F e b) (zip (map f [0..<k]) (map t ys)) = map (\<lambda>u. F (f u) (t (ys ! u))) [0..<k]"
  by (rule nth_equalityI) simp_all

lemma zipJ3: "length ys = k \<Longrightarrow> length zs = k
    \<Longrightarrow> map (\<lambda>(e, b). F e b) (zip (map f [0..<k]) (map t (zip ys zs))) = map (\<lambda>u. F (f u) (t (ys ! u, zs ! u))) [0..<k]"
  by (rule nth_equalityI) simp_all

section \<open>The release game's sharing for a packed key\<close>

text \<open>The randomness of one packed session (that of \<open>Packed_Session\<close>), and the same with the
  sharings of z per key.\<close>

type_synonym ('sec, 'row, 'm, 'tb) pkr =
  "'sec \<times> ('row \<Rightarrow> gf3329) list \<times> ('m \<Rightarrow> gf3329) list \<times> ('m \<Rightarrow> gf3329) list \<times> ('tb \<Rightarrow> gf3329) list list"

type_synonym ('sec, 'row, 'm, 'tb, 'w) pzr =
  "('sec, 'row, 'm, 'tb) pkr \<times> (('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list) list"

locale packed_chunk = packed_session rho_gen enc rho_of that_of A Ls Le bl encaps decaps kem_key_gen n d slot_list
    \<tau> bs ls blk sgen xsl pubof bitsof bsh ygen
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
    and \<tau> :: nat
    and bs :: "gf3329 list"
    and ls :: nat
    and blk :: "('m \<Rightarrow> gf3329) \<Rightarrow> ('tb::finite \<Rightarrow> gf3329) list"
    and sgen :: "'sec spmf"
    and xsl :: "'sec \<Rightarrow> ('row::finite \<Rightarrow> gf3329) list"
    and pubof :: "'sec \<Rightarrow> 'y"
    and bitsof :: "'sec \<Rightarrow> nat \<Rightarrow> bool list"
    and bsh :: "'y \<Rightarrow> gf3329 \<Rightarrow> ('row \<Rightarrow> gf3329) \<Rightarrow> ('b \<Rightarrow> gf3329)"
    and ygen :: "'y spmf" +
  fixes \<kappa> :: nat
  assumes pc_dvd: "length bs dvd length slot_list"
    and pc_sgen: "lossless_spmf sgen"
begin

definition pshare :: "('m + 'w \<Rightarrow> gf3329) \<Rightarrow> ('tb + 'w \<Rightarrow> gf3329) list spmf" where
  "pshare dk = do { vs \<leftarrow> iid d (spmf_of_set UNIV); qs \<leftarrow> iid d (spmf_of_set UNIV);
     return_spmf (map (\<lambda>j. vjoin (pev (fsh bss F0d (blk (fst (vsplit dk))) vs) (pts ! j),
                                   shamir_eval (snd (vsplit dk)) qs (pts ! j))) [0..<n]) }"

lemma lossless_pshare: "lossless_spmf (pshare dk)"
  by (simp add: pshare_def lossless_iid)

lemma pshare_at:
  assumes "distinct js" "set js \<subseteq> {..<n}" "length js = d"
  shows "map_spmf (\<lambda>sh. map ((!) sh) js) (pshare dk) = iid d (spmf_of_set UNIV)"
proof -
  let ?Ut = "spmf_of_set (UNIV :: ('tb \<Rightarrow> gf3329) set)" and ?Uw = "spmf_of_set (UNIV :: ('w \<Rightarrow> gf3329) set)"
  define sl where "sl = blk (fst (vsplit dk))"
  define z where "z = snd (vsplit dk)"
  interpret f: ppts bss F0d by unfold_locales (rule F0_facts(3))
  have A: "map_spmf (\<lambda>vs. map (pev (fsh bss F0d sl vs)) (map ((!) pts) js)) (iid d ?Ut) = iid d ?Ut"
    using f.fsh_at_uniform[OF slots_parties(2)[OF assms(1,2)], of sl]
    by (simp add: F0_facts(4) assms(3) sl_def ps_blk length_bss)
  have nthj: "map ((!) (map h pts)) js = map (\<lambda>j. h (pts ! j)) js" for h :: "gf3329 \<Rightarrow> 'w \<Rightarrow> gf3329"
    by (rule map_cong[OF refl]) (use assms(2) pts_facts(2) in auto)
  have B0: "map_spmf (\<lambda>sh. map ((!) sh) js) (shamir_share pts d z) = iid (length js) ?Uw"
    by (rule shamir_shares_uniform) (use gf_points[OF mpc_n_le] mpc_d_less_n assms in auto)
  have B: "map_spmf (\<lambda>qs. map (\<lambda>j. shamir_eval z qs (pts ! j)) js) (iid d ?Uw) = iid d ?Uw"
    using B0 by (simp add: shamir_share_def spmf.map_comp o_def nthj assms(3))
  have nth2: "map ((!) (map h [0..<n])) js = map h js" for h :: "nat \<Rightarrow> 'tb + 'w \<Rightarrow> gf3329"
    by (rule map_cong[OF refl]) (use assms(2) in auto)
  have "map_spmf (\<lambda>sh. map ((!) sh) js) (pshare dk)
      = iid d ?Ut \<bind> (\<lambda>vs. iid d ?Uw \<bind> (\<lambda>qs.
          return_spmf (map (\<lambda>j. vjoin (pev (fsh bss F0d sl vs) (pts ! j), shamir_eval z qs (pts ! j))) js)))"
    by (simp add: pshare_def sl_def z_def map_spmf_conv_bind_spmf bind_spmf_assoc nth2)
  also have "\<dots> = map_spmf (\<lambda>(xs, ys). map vjoin (zip xs ys))
        (pair_spmf (map_spmf (\<lambda>vs. map (pev (fsh bss F0d sl vs)) (map ((!) pts) js)) (iid d ?Ut))
                   (map_spmf (\<lambda>qs. map (\<lambda>j. shamir_eval z qs (pts ! j)) js) (iid d ?Uw)))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc map_vjoin_zip o_def)
  also have "\<dots> = map_spmf (\<lambda>(xs, ys). map vjoin (zip xs ys)) (pair_spmf (iid d ?Ut) (iid d ?Uw))"
    by (simp only: A B)
  also have "\<dots> = iid d (spmf_of_set UNIV)" by (rule iid_vjoin[symmetric])
  finally show ?thesis .
qed

lemma pshare_uniform:
  assumes js: "distinct js" "set js \<subseteq> {..<n}" "length js \<le> d"
  shows "map_spmf (\<lambda>sh. map ((!) sh) js) (pshare dk) = iid (length js) (spmf_of_set UNIV)"
proof -
  define rest where "rest = sorted_list_of_set ({..<n} - set js)"
  have r: "distinct rest" "set rest = {..<n} - set js" by (simp_all add: rest_def)
  have "card ({..<n} - set js) = n - length js"
    using js(2) distinct_card[OF js(1)] by (simp add: card_Diff_subset)
  then have lr: "length rest = n - length js" using distinct_card[OF r(1)] r(2) by simp
  define js' where "js' = js @ take (d - length js) rest"
  have j1: "distinct js'" using js(1) r by (auto simp add: js'_def dest: in_set_takeD)
  have j2: "set js' \<subseteq> {..<n}" using js(2) r by (auto simp add: js'_def dest: in_set_takeD)
  have j3: "length js' = d" using js(3) lr mpc_d_less_n by (simp add: js'_def)
  have tk: "map ((!) sh) js = take (length js) (map ((!) sh) js')" for sh :: "('tb + 'w \<Rightarrow> gf3329) list"
    by (simp add: js'_def)
  have "map_spmf (\<lambda>sh. map ((!) sh) js) (pshare dk)
      = map_spmf (take (length js)) (map_spmf (\<lambda>sh. map ((!) sh) js') (pshare dk))"
    by (simp add: spmf.map_comp o_def tk)
  also have "\<dots> = map_spmf (take (length js)) (iid d (spmf_of_set UNIV))"
    by (simp only: pshare_at[OF j1 j2 j3])
  also have "\<dots> = iid (length js) (spmf_of_set UNIV)"
    by (rule iid_take) (use js(3) in simp_all)
  finally show ?thesis .
qed

end

sublocale packed_chunk \<subseteq> pr: threshold_release bits_keygen encaps decaps kem_key_gen n d pshare slot_list
proof
  show "distinct slot_list" by (rule distinct_slots)
  show "slot_list \<noteq> []" by (rule slots_nonempty)
  show "lossless_spmf bits_keygen" by (rule lossless_keygen)
  show "lossless_spmf (pshare dk)" for dk by (rule lossless_pshare)
  show "finite (UNIV :: ('tb + 'w \<Rightarrow> gf3329) set)" by simp
  show "map_spmf (\<lambda>sh. map ((!) sh) js) (pshare dk) = iid (length js) (spmf_of_set UNIV)"
    if "distinct js" "set js \<subseteq> {..<n}" "length js \<le> d" for js dk
    using that by (rule pshare_uniform)
qed

section \<open>The session with the randomness behind z\<close>

context packed_chunk
begin

text \<open>The randomness of a session: that of \<open>Packed_Session\<close> and, per key, z with its sharing.\<close>

definition zmu where "zmu = pair_spmf pmu (iid (length bs) rmu)"

definition zview where "zview C (rz :: ('sec, 'row, 'm, 'tb, 'w) pzr) = (pkview C (fst rz), map (kview pts C) (snd rz))"

definition zres where "zres C v = (pkres C (fst v), map (\<lambda>(f :: nat \<Rightarrow> ('w \<Rightarrow> gf3329) option). \<lambda>j. if j \<in> C then f j else None) (snd v))"

definition zkp where
  "zkp \<rho>s (rz :: ('sec, 'row, 'm, 'tb, 'w) pzr) u = (fst (pkp \<rho>s (fst rz) u), vjoin (snd (pkp \<rho>s (fst rz) u), fst (snd rz ! u)))"

definition zssh where
  "zssh \<rho>s (rz :: ('sec, 'row, 'm, 'tb, 'w) pzr) u = (\<lambda>j. vjoin (pssh (fst rz) u j, ksh pts (snd rz ! u) j))"

definition zopn where "zopn \<rho>s (rz :: ('sec, 'row, 'm, 'tb, 'w) pzr) = popn \<rho>s (fst rz)"

definition zsopn where "zsopn C (rz :: ('sec, 'row, 'm, 'tb, 'w) pzr) eks x = psopn C (fst rz) eks x"

definition ztr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'tb + 'w \<Rightarrow> gf3329) \<Rightarrow> (nat \<Rightarrow> 'tb + 'w \<Rightarrow> gf3329) \<Rightarrow> nat
    \<Rightarrow> ('tb + 'w \<Rightarrow> gf3329) \<Rightarrow> ('tb + 'w \<Rightarrow> gf3329)" where
  "ztr C w g j v = vjoin (pctr C (\<lambda>i. fst (vsplit (w i))) (\<lambda>i. fst (vsplit (g i))) j (fst (vsplit v)),
     trsh pts (PD C) C (\<lambda>i. snd (vsplit (w i))) (\<lambda>i. snd (vsplit (g i))) j (snd (vsplit v)))"

text \<open>An ideal key with its kept shares, from the ideal key of \<open>Packed_Session\<close> and a sharing of z.\<close>

definition JK where
  "JK (kq :: ('ek \<times> ('m \<Rightarrow> gf3329) \<times> ('tb \<Rightarrow> gf3329) list) \<times> ('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list) = (fst (fst kq), vjoin (fst (snd (fst kq)), fst (snd kq)),
            map (\<lambda>j. vjoin (snd (snd (fst kq)) ! j, ksh pts (snd kq) j)) [0..<n])"

lemma zview_res:
  assumes "C \<subseteq> C'"
  shows "zview C r = zres C (zview C' r)"
proof -
  have k: "kview pts C q = (\<lambda>j. if j \<in> C then kview pts C' q j else None)"
    for q :: "('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list"
    using assms by (auto simp add: kview_def fun_eq_iff)
  show ?thesis by (simp add: zview_def zres_def pkview_res[OF assms] k o_def)
qed

lemma ztr_local:
  assumes a: "\<And>j. j \<in> C \<Longrightarrow> g j = g' j"
  shows "ztr C w g = ztr C w g'"
proof -
  have p: "pctr C w1 (\<lambda>i. fst (vsplit (g i))) = pctr C w1 (\<lambda>i. fst (vsplit (g' i)))" for w1 :: "nat \<Rightarrow> 'tb \<Rightarrow> gf3329"
    by (rule pctr_local) (simp add: a)
  have t: "trsh pts (PD C) C w2 (\<lambda>i. snd (vsplit (g i))) = trsh pts (PD C) C w2 (\<lambda>i. snd (vsplit (g' i)))"
    for w2 :: "nat \<Rightarrow> 'w \<Rightarrow> gf3329"
    by (rule trsh_local) (simp add: a)
  show ?thesis by (intro ext) (simp add: ztr_def p t)
qed

lemma lossless_pmu: "lossless_spmf pmu"
  by (simp add: pmu_def pc_sgen lossless_iid)

lemma lossless_zmu: "lossless_spmf zmu"
  by (simp add: zmu_def pair_spmf_alt_def lossless_pmu lossless_iid lossless_rmu)

text \<open>The functionality's key and kept shares: the key and stored blocks of \<open>pkas\<close> and an
  independent sharing of an independent uniform z, joined.\<close>

lemma pkas_split: "pr.key_and_shares = pkas \<bind> (\<lambda>k0. rmu \<bind> (\<lambda>q. return_spmf (JK (k0, q))))"
proof -
  let ?Uw = "spmf_of_set (UNIV :: ('w \<Rightarrow> gf3329) set)"
  let ?B = "iid (length bl) coin_spmf"
  let ?V = "iid d (spmf_of_set (UNIV :: ('tb \<Rightarrow> gf3329) set))"
  let ?Ww = "iid d ?Uw"
  define R where "R \<rho> bits vs r cr = (enc \<rho> (LT \<rho> (bvec bits)), vjoin (Ls (bvec bits), r),
      map (\<lambda>j. vjoin (pev (fsh bss F0d (blk (Ls (bvec bits))) vs) (pts ! j), shamir_eval r cr (pts ! j))) [0..<n])"
    for \<rho> bits and vs :: "('tb \<Rightarrow> gf3329) list" and r :: "'w \<Rightarrow> gf3329" and cr
  have "pr.key_and_shares = rho_gen \<bind> (\<lambda>\<rho>. ?Uw \<bind> (\<lambda>r. ?B \<bind> (\<lambda>bits. ?V \<bind> (\<lambda>vs. ?Ww \<bind> (\<lambda>cr.
      return_spmf (R \<rho> bits vs r cr))))))"
    by (subst pr.key_and_shares_def, subst bits_keygen_def)
       (simp add: key_ofz_def key_of_def pshare_def R_def pair_spmf_alt_def map_spmf_conv_bind_spmf
        bind_spmf_assoc split_def)
  also have "\<dots> = rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bits. ?Uw \<bind> (\<lambda>r. ?V \<bind> (\<lambda>vs. ?Ww \<bind> (\<lambda>cr.
      return_spmf (R \<rho> bits vs r cr))))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = rho_gen \<bind> (\<lambda>\<rho>. ?B \<bind> (\<lambda>bits. ?V \<bind> (\<lambda>vs. ?Uw \<bind> (\<lambda>r. ?Ww \<bind> (\<lambda>cr.
      return_spmf (R \<rho> bits vs r cr))))))"
    by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = pkas \<bind> (\<lambda>k0. rmu \<bind> (\<lambda>q. return_spmf (JK (k0, q))))"
  proof -
    have e: "JK ((ek, s, map (\<lambda>j. pev cs (pts ! j)) [0..<n]), (r, cr))
        = (ek, vjoin (s, r), map (\<lambda>j. vjoin (pev cs (pts ! j), shamir_eval r cr (pts ! j))) [0..<n])"
      for ek and s :: "'m \<Rightarrow> gf3329" and cs :: "('tb \<Rightarrow> gf3329) list" and r :: "'w \<Rightarrow> gf3329" and cr
      by (simp add: JK_def ksh_def)
    show ?thesis
      by (simp add: pkas_def rmu_def e R_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  qed
  finally show ?thesis .
qed

end

section \<open>The packed session is a session of several keys\<close>

sublocale packed_chunk \<subseteq> ch: chunk_keygen bits_keygen encaps decaps kem_key_gen n d pshare slot_list
    "length bs" "iid (length bs) rho_gen" "map rho_of" zmu zview zres "\<lambda>_. True" zkp zssh zopn
    "iid TT (spmf_of_set UNIV)" zsopn ztr "{}" \<kappa>
proof
  interpret g: chunk_game bits_keygen encaps decaps kem_key_gen n d pshare slot_list
    "length bs" "iid (length bs) rho_gen" "map rho_of" zmu zview zres "\<lambda>_. True" zkp zssh zopn
    "iid TT (spmf_of_set UNIV)" zsopn ztr "{}" \<kappa> ..
  show "0 < length bs" by (rule ps_slots)
  show "length bs dvd length slot_list" by (rule pc_dvd)
  show "zview C r = zres C (zview C' r)" if "C \<subseteq> C'" for C C' r using that by (rule zview_res)
  show "ztr C w g = ztr C w g'" if "\<And>j. j \<in> C \<Longrightarrow> g j = g' j" for C g g' w using that by (rule ztr_local)
  show "lossless_spmf zmu" by (rule lossless_zmu)
  show "{} \<subseteq> {..<n}" "card ({} :: nat set) \<le> d" by simp_all
  show "map_spmf (\<lambda>z. (fst z, zview C (snd z), if True then Some (g.chand (fst z) (snd z)) else None))
          (pair_spmf (iid (length bs) rho_gen) zmu)
     = map_spmf (\<lambda>w. (g.cipub (snd w), zview C (fst w), if True then Some (g.cshand C (fst w) (snd w)) else None))
         (pair_spmf zmu (pair_spmf (iid (length bs) pr.key_and_shares) (iid TT (spmf_of_set UNIV))))"
    if C: "{} \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C
  proof -
    let ?l = "length bs"
    let ?X = "iid TT (spmf_of_set (UNIV :: ('m \<Rightarrow> gf3329) set))"
    note bc = bind_spmf_cong[OF refl]
    define LA where "LA = (\<lambda>z :: 'rho list \<times> ('sec, 'row, 'm, 'tb) pkr. (fst z, pkview C (snd z), Some (popn (fst z) (snd z),
            map (\<lambda>u. (fst (pkp (fst z) (snd z) u), snd (pkp (fst z) (snd z) u), map (pssh (snd z) u) [0..<n])) [0..<length bs])))"
    define RA where "RA = (\<lambda>w :: ('sec, 'row, 'm, 'tb) pkr \<times> ('ek \<times> ('m \<Rightarrow> gf3329) \<times> ('tb \<Rightarrow> gf3329) list) list \<times> ('m \<Rightarrow> gf3329) list. (map rho_of (map fst (fst (snd w))), pkview C (fst w),
            Some (psopn C (fst w) (map fst (fst (snd w))) (snd (snd w)),
              map (\<lambda>u. (fst (fst (snd w) ! u), fst (snd (fst (snd w) ! u)),
                 map (\<lambda>j. pctr C (pssh (fst w) u) (\<lambda>i. snd (snd (fst (snd w) ! u)) ! i) j (snd (snd (fst (snd w) ! u)) ! j)) [0..<n])) [0..<length bs])))"
    define T where "T = (\<lambda>q :: ('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list. (kview pts C q, fst q, map (ksh pts q) [0..<n]))"
    define T' where "T' = (\<lambda>qq :: (('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list) \<times> (('w \<Rightarrow> gf3329) \<times> ('w \<Rightarrow> gf3329) list).
        (kview pts C (fst qq), fst (snd qq),
         map (\<lambda>k. trsh pts (PD C) C (ksh pts (fst qq)) (ksh pts (snd qq)) k (ksh pts (snd qq) k)) [0..<n]))"
    define FLp where "FLp = (\<lambda>z. (fst z, zview C (snd z), Some (g.chand (fst z) (snd z))))"
    define FRp where "FRp = (\<lambda>w. (g.cipub (snd w), zview C (fst w), Some (g.cshand C (fst w) (snd w))))"

    text \<open>The two facts for a fixed set: the packed session without z, and one sharing of z.\<close>
    have M1: "map_spmf LA (pair_spmf (iid ?l rho_gen) pmu) = map_spmf RA (pair_spmf pmu (pair_spmf (iid ?l pkas) ?X))"
      unfolding LA_def RA_def by (rule packed_static[OF C(2) C(3)])
    note e = padl[OF C(2) C(3) mpc_d_less_n]
    have ev: "evpts (map ((!) pts) (padl n d C))"
      by (rule padl_points[OF gf_points(1)[OF mpc_n_le] gf_points(2)[OF mpc_n_le] gf_points(3)[OF mpc_n_le] C(2) C(3) mpc_d_less_n])
    have k1: "map_spmf T rmu = map_spmf T' (pair_spmf rmu rmu)"
      unfolding T_def T'_def rmu_def PD_def
      using kept_sharing_static[OF ev e(1) e(4), where 'w='w and n=n] by (simp add: e(3))
    have M2: "map_spmf (map T) (iid ?l rmu) = map_spmf (map T') (iid ?l (pair_spmf rmu rmu))"
    proof -
      have "map_spmf (map T) (iid ?l rmu) = iid ?l (map_spmf T rmu)" by (rule iid_map)
      also have "\<dots> = iid ?l (map_spmf T' (pair_spmf rmu rmu))" by (simp only: k1)
      also have "\<dots> = map_spmf (map T') (iid ?l (pair_spmf rmu rmu))" by (rule iid_map[symmetric])
      finally show ?thesis .
    qed
    have IK: "iid ?l pr.key_and_shares = map_spmf (\<lambda>t. map JK (zip (fst t) (snd t))) (pair_spmf (iid ?l pkas) (iid ?l rmu))"
    proof -
      have "pr.key_and_shares = map_spmf JK (pair_spmf pkas rmu)"
        unfolding pkas_split by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
      then have "iid ?l pr.key_and_shares = map_spmf (map JK) (iid ?l (pair_spmf pkas rmu))"
        by (simp only: iid_map)
      also have "\<dots> = map_spmf (map JK) (map_spmf (\<lambda>(xs, ys). zip xs ys) (pair_spmf (iid ?l pkas) (iid ?l rmu)))"
        by (simp only: iid_unzip)
      also have "\<dots> = map_spmf (\<lambda>t. map JK (zip (fst t) (snd t))) (pair_spmf (iid ?l pkas) (iid ?l rmu))"
        by (simp add: spmf.map_comp o_def split_def)
      finally show ?thesis .
    qed
    have ZZ: "iid ?l (pair_spmf rmu rmu) = map_spmf (\<lambda>t. zip (fst t) (snd t)) (pair_spmf (iid ?l rmu) (iid ?l rmu))"
      by (simp add: iid_unzip split_def)

    text \<open>The real side at a point.\<close>
    have ptL: "pc_J (LA (\<rho>s, r)) (map T zq) = FLp (\<rho>s, r, zq)" if "length zq = length bs" for \<rho>s r zq
      by (simp add: pc_J_def LA_def FLp_def T_def zipJ2[OF that] pc_JE_maps zview_def g.chand_def zopn_def zkp_def
          zssh_def o_def)

    text \<open>The simulated side at a point.\<close>
    have ptR: "FRp ((r, zq), (map JK (zip ks0 qs), x)) = pc_J (RA (r, (ks0, x))) (map T' (zip zq qs))"
      if l: "length ks0 = length bs" "length qs = length bs" "length zq = length bs" for r zq ks0 qs x
    proof -
      define K where "K = map JK (zip ks0 qs)"
      define ENT where "ENT u = (fst (K ! u), fst (snd (K ! u)),
          map (\<lambda>j. ztr C (\<lambda>j. vjoin (pssh r u j, ksh pts (zq ! u) j)) (\<lambda>i. snd (snd (K ! u)) ! i) j (snd (snd (K ! u)) ! j)) [0..<n])"
        for u
      define ER where "ER u = (fst (ks0 ! u), fst (snd (ks0 ! u)),
          map (\<lambda>j. pctr C (pssh r u) (\<lambda>i. snd (snd (ks0 ! u)) ! i) j (snd (snd (ks0 ! u)) ! j)) [0..<n])" for u
      have K1: "map fst K = map fst ks0"
        by (rule nth_equalityI) (simp_all add: K_def l JK_def)
      have V: "map fst (map T' (zip zq qs)) = map (kview pts C) zq"
        by (rule nth_equalityI) (simp_all add: T'_def l)
      have ent: "ENT u = pc_JE (ER u) (T' (zq ! u, qs ! u))" if u: "u < length bs" for u
      proof -
        define sh0 where "sh0 = snd (snd (ks0 ! u))"
        define q where "q = qs ! u"
        define G2 where "G2 = (\<lambda>i. vjoin (sh0 ! i, ksh pts q i))"
        have Ku: "K ! u = JK (ks0 ! u, q)" using u l by (simp add: K_def q_def)
        have s3: "snd (snd (K ! u)) = map G2 [0..<n]" by (simp add: Ku JK_def G2_def sh0_def)
        have f1: "fst (K ! u) = fst (ks0 ! u)" and f2: "fst (snd (K ! u)) = vjoin (fst (snd (ks0 ! u)), fst q)"
          by (simp_all add: Ku JK_def)
        have loc: "ztr C (\<lambda>j. vjoin (pssh r u j, ksh pts (zq ! u) j)) (\<lambda>i. map G2 [0..<n] ! i)
            = ztr C (\<lambda>j. vjoin (pssh r u j, ksh pts (zq ! u) j)) G2"
        proof (rule ztr_local)
          fix i assume "i \<in> C"
          then have "i < n" using C(2) by auto
          then show "map G2 [0..<n] ! i = G2 i" by simp
        qed
        have m: "map (\<lambda>j. ztr C (\<lambda>j. vjoin (pssh r u j, ksh pts (zq ! u) j)) (\<lambda>i. map G2 [0..<n] ! i) j (map G2 [0..<n] ! j)) [0..<n]
            = map (\<lambda>j. vjoin (pctr C (pssh r u) (\<lambda>i. sh0 ! i) j (sh0 ! j),
                             trsh pts (PD C) C (ksh pts (zq ! u)) (ksh pts q) j (ksh pts q j))) [0..<n]"
          unfolding loc by (rule map_upt_cong) (simp add: ztr_def G2_def)
        have "ENT u = (fst (ks0 ! u), vjoin (fst (snd (ks0 ! u)), fst q),
            map (\<lambda>j. vjoin (pctr C (pssh r u) (\<lambda>i. sh0 ! i) j (sh0 ! j),
                           trsh pts (PD C) C (ksh pts (zq ! u)) (ksh pts q) j (ksh pts q j))) [0..<n])"
          unfolding ENT_def f1 f2 s3 m ..
        also have "\<dots> = pc_JE (ER u) (T' (zq ! u, qs ! u))"
          by (simp add: ER_def T'_def pc_JE_maps q_def sh0_def)
        finally show ?thesis .
      qed
      have ee: "map ENT [0..<length bs] = map (\<lambda>u. pc_JE (ER u) (T' (zq ! u, qs ! u))) [0..<length bs]"
        by (rule map_upt_cong) (rule ent)
      have c1: "g.cipub (K, x) = map rho_of (map fst ks0)" by (simp add: g.cipub_def K1)
      have c2: "g.cshand C (r, zq) (K, x) = (psopn C r (map fst ks0) x, map ENT [0..<length bs])"
        by (simp add: g.cshand_def zsopn_def zssh_def K1 ENT_def)
      have ra: "RA (r, (ks0, x)) = (map rho_of (map fst ks0), pkview C r, Some (psopn C r (map fst ks0) x, map ER [0..<length bs]))"
        by (simp add: RA_def ER_def)
      have jr: "pc_J (RA (r, (ks0, x))) (map T' (zip zq qs))
          = (map rho_of (map fst ks0), (pkview C r, map (kview pts C) zq),
             Some (psopn C r (map fst ks0) x, map (\<lambda>u. pc_JE (ER u) (T' (zq ! u, qs ! u))) [0..<length bs]))"
      proof -
        have Z: "map (\<lambda>(e, b). pc_JE e b) (zip (map ER [0..<length bs]) (map T' (zip zq qs)))
            = map (\<lambda>u. pc_JE (ER u) (T' (zq ! u, qs ! u))) [0..<length bs]"
          by (rule zipJ3[OF l(3) l(2)])
        show ?thesis unfolding ra pc_J_def by (simp only: fst_conv snd_conv option.map Z V)
      qed
      show ?thesis unfolding K_def[symmetric] jr by (simp add: FRp_def c1 c2 ee zview_def)
    qed

    text \<open>The real side.\<close>
    have "map_spmf FLp (pair_spmf (iid ?l rho_gen) zmu)
        = iid ?l rho_gen \<bind> (\<lambda>\<rho>s. pmu \<bind> (\<lambda>r. iid ?l rmu \<bind> (\<lambda>zq. return_spmf (FLp (\<rho>s, r, zq)))))"
      by (simp add: zmu_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = iid ?l rho_gen \<bind> (\<lambda>\<rho>s. pmu \<bind> (\<lambda>r. iid ?l rmu \<bind> (\<lambda>zq. return_spmf (pc_J (LA (\<rho>s, r)) (map T zq)))))"
    proof (intro bind_spmf_cong refl)
      fix \<rho>s r zq assume "zq \<in> set_spmf (iid ?l rmu)"
      then have "length zq = length bs" by (rule set_iid_length)
      then show "return_spmf (FLp (\<rho>s, r, zq)) = return_spmf (pc_J (LA (\<rho>s, r)) (map T zq))" by (simp only: ptL)
    qed
    also have "\<dots> = map_spmf (\<lambda>t. pc_J (fst t) (snd t))
          (pair_spmf (map_spmf LA (pair_spmf (iid ?l rho_gen) pmu)) (map_spmf (map T) (iid ?l rmu)))"
      by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    finally have Lc: "map_spmf FLp (pair_spmf (iid ?l rho_gen) zmu)
        = map_spmf (\<lambda>t. pc_J (fst t) (snd t))
          (pair_spmf (map_spmf LA (pair_spmf (iid ?l rho_gen) pmu)) (map_spmf (map T) (iid ?l rmu)))" .

    text \<open>The simulated side.\<close>
    have "map_spmf FRp (pair_spmf zmu (pair_spmf (iid ?l pr.key_and_shares) ?X))
        = pmu \<bind> (\<lambda>r. iid ?l rmu \<bind> (\<lambda>zq. iid ?l pkas \<bind> (\<lambda>ks0. iid ?l rmu \<bind> (\<lambda>qs. ?X \<bind> (\<lambda>x.
            return_spmf (FRp ((r, zq), (map JK (zip ks0 qs), x))))))))"
      unfolding IK by (simp add: zmu_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = pmu \<bind> (\<lambda>r. iid ?l rmu \<bind> (\<lambda>zq. iid ?l pkas \<bind> (\<lambda>ks0. iid ?l rmu \<bind> (\<lambda>qs. ?X \<bind> (\<lambda>x.
            return_spmf (pc_J (RA (r, (ks0, x))) (map T' (zip zq qs))))))))"
    proof (intro bind_spmf_cong refl)
      fix r zq ks0 qs x
      assume "zq \<in> set_spmf (iid ?l rmu)" "ks0 \<in> set_spmf (iid ?l pkas)" "qs \<in> set_spmf (iid ?l rmu)"
      then have l: "length ks0 = length bs" "length qs = length bs" "length zq = length bs"
        by (auto dest: set_iid_length)
      show "return_spmf (FRp ((r, zq), (map JK (zip ks0 qs), x))) = return_spmf (pc_J (RA (r, (ks0, x))) (map T' (zip zq qs)))"
        by (simp only: ptR[OF l])
    qed
    also have "\<dots> = pmu \<bind> (\<lambda>r. iid ?l pkas \<bind> (\<lambda>ks0. iid ?l rmu \<bind> (\<lambda>zq. iid ?l rmu \<bind> (\<lambda>qs. ?X \<bind> (\<lambda>x.
            return_spmf (pc_J (RA (r, (ks0, x))) (map T' (zip zq qs))))))))"
      by (rule bc, rule bind_commute_spmf)
    also have "\<dots> = pmu \<bind> (\<lambda>r. iid ?l pkas \<bind> (\<lambda>ks0. ?X \<bind> (\<lambda>x. iid ?l rmu \<bind> (\<lambda>zq. iid ?l rmu \<bind> (\<lambda>qs.
            return_spmf (pc_J (RA (r, (ks0, x))) (map T' (zip zq qs))))))))"
      by (rule bc, rule bc, rule bind3_rot)
    also have "\<dots> = map_spmf (\<lambda>t. pc_J (fst t) (snd t))
          (pair_spmf (map_spmf RA (pair_spmf pmu (pair_spmf (iid ?l pkas) ?X))) (map_spmf (map T') (iid ?l (pair_spmf rmu rmu))))"
      unfolding ZZ by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    finally have Rc: "map_spmf FRp (pair_spmf zmu (pair_spmf (iid ?l pr.key_and_shares) ?X))
        = map_spmf (\<lambda>t. pc_J (fst t) (snd t))
          (pair_spmf (map_spmf RA (pair_spmf pmu (pair_spmf (iid ?l pkas) ?X))) (map_spmf (map T') (iid ?l (pair_spmf rmu rmu))))" .

    have fin: "map_spmf FLp (pair_spmf (iid ?l rho_gen) zmu)
        = map_spmf FRp (pair_spmf zmu (pair_spmf (iid ?l pr.key_and_shares) ?X))"
      unfolding Lc Rc by (simp only: M1 M2)
    show ?thesis using fin by (simp add: FLp_def FRp_def)
  qed
qed

section \<open>The theorem for the packed session\<close>

context packed_chunk
begin

text \<open>
  \<open>length slot_list div length bs\<close> packed sessions run, each with up to \<open>\<kappa> + 1\<close> attempts. Before
  any opening the adversary corrupts members (at most d) and aborts attempts, seeing at every
  step the seeds, every aborted attempt in full, and for every corrupted member its shares of
  the bit candidates, of the reduced rows, of the re-randomiser, of the stored blocks of every
  key and of every key's z. Then all sessions open the shares of the public vectors, and the
  adversary plays the release game on the single keys, where a member keeps per key its share
  of the stored blocks and of z. That game is the release game on independent ideal keys run
  by a simulator.
\<close>

theorem packed_chunk_real_is_ideal: "ch.real_game b \<sigma> \<A> = pr.release_game b (ch.sim \<sigma> \<A>)"
  by (rule ch.chunk_real_is_ideal)

text \<open>Its advantage is at most the number of keys times the IND-CCA advantage of the reduction:
  \<open>ch.real_adv \<sigma> \<A> \<le> length slot_list * cca_adv (release_reduction (ch.sim \<sigma> \<A>))\<close>, the
  statement of \<open>chunk_secure\<close> for this instance.\<close>

lemmas packed_chunk_secure = ch.chunk_secure

end

end
