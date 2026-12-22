theory Packed_Session
  imports Packed_Sharing
begin

text \<open>
  The packed key generation (\<open>packed.rs\<close> of pqtr-mpc) up to its opening, for one chunk: one
  session that yields l keys, one per slot point, and the fact about it that the simulation
  for adaptive corruptions needs, for a fixed corrupted set (\<open>packed_static\<close>). It is the packed
  counterpart of \<open>core_static\<close> in \<open>Core_Protocol\<close>, in the form with several keys per session.

  What is modelled, with the name of the Rust it follows:
  \<^item> \<open>bs\<close> are the l slot points, the parties sit at the points 1..n, all different
    (\<open>Packed::new\<close> asserts it). \<open>\<tau>\<close> is the privacy of the session's sharings, d the
    corruption bound, which is also the privacy of stored shares.
  \<^item> The bit candidates: a packed sharing X of degree \<open>\<tau> + l - 1\<close> of the rows (family \<open>FX\<close>).
    How slot values become key bits is a parameter of the locale (\<open>sgen\<close>, \<open>pubof\<close>, \<open>bitsof\<close>,
    \<open>bsh\<close>): \<open>pubof\<close> is what the squaring step makes public, \<open>bitsof sec u\<close> the bits of key u,
    and \<open>bsh y x\<close> the public affine map by which a member at the point x turns its shares of
    the rows into its shares of the bit rows (\<open>Round::TSend\<close>, the closure \<open>bit\<close>). Two facts
    are asked of it: the public data and the bits of the l keys are independent, the bits fair
    coins (\<open>ps_split\<close>); the bit rows are polynomials of degree \<open>\<tau> + 2 l - 2\<close> whose value at
    slot u is the bit vector of key u (\<open>ps_bits\<close>, \<open>ps_bit_slot\<close>).
  \<^item> The storage step (\<open>TSend\<close>, \<open>TReturn\<close>, \<open>Commit\<close>): the reduced rows are a fresh sharing S of
    degree \<open>\<tau> + l - 1\<close> of the slot values of the secret vectors, and per key the stored
    blocks are a fresh sharing of degree \<open>d + l_s - 1\<close> of the key's blocks at the first
    \<open>l_s\<close> slot points. That these are fresh sharings, whatever the king reads, is
    \<open>fresh_from_masked\<close> and \<open>king_reads_uniform\<close> of \<open>Packed_Sharing\<close>; the king's own view is
    not part of the view here.
  \<^item> The public vector (\<open>Commit\<close>): a member at the point x holds
    \<open>sum_u E_u(x) * A_u (S(x)) + Le (bit rows at x) + Z(x) * R(x)\<close>, with \<open>E_u\<close> the unit
    interpolants of the slots, Z their vanishing polynomial and R the re-randomiser (family
    \<open>FTM\<close>, \<open>\<tau> + l - 1\<close> uniform coefficients).
  \<^item> Before the opening a corrupted party gives up its shares of X, S, R and its stored blocks;
    what is public is \<open>pubof\<close>. The opening publishes every member's share of the public vector
    (the chain fallback \<open>ChainOpen\<close>; the king's post is a function of it). A member keeps its
    stored blocks.

  Not in this session model, and so not covered by \<open>packed_static\<close>: the randomness behind z
  (family \<open>FZ\<close>; \<open>kept_sharing_static\<close> is its statement, per key, and it is independent of
  everything here), the dealers, the commitments and coins, the check values, the kings' views.
\<close>

lemma pint_uniform:
  fixes qs :: "'f::{field,finite} list"
  assumes "distinct qs"
  shows "map_spmf (pint qs) (iid (length qs) (spmf_of_set UNIV))
       = iid (length qs) (spmf_of_set (UNIV :: ('m::finite \<Rightarrow> 'f) set))"
proof (rule uniform_lists_inj)
  show "inj_on (pint qs) {vs :: ('m \<Rightarrow> 'f) list. length vs = length qs}"
  proof (rule inj_onI)
    fix a b :: "('m \<Rightarrow> 'f) list"
    assume "a \<in> {vs. length vs = length qs}" "b \<in> {vs. length vs = length qs}"
    then have l: "length a = length qs" "length b = length qs" by simp_all
    assume e: "pint qs a = pint qs b"
    have "map (pev (pint qs a)) qs = map (pev (pint qs b)) qs" by (simp only: e)
    then show "a = b" by (simp only: pev_pint[OF assms l(1)] pev_pint[OF assms l(2)])
  qed
  show "length (pint qs vs) = length qs" if "length vs = length qs" for vs :: "('m \<Rightarrow> 'f) list"
    by (rule length_pint[OF assms that])
qed

text \<open>A masked position is a one-time pad, position by position.\<close>

lemma rerand_index:
  fixes as :: "'f::{field,finite} list" and z :: "nat \<Rightarrow> 'f" and t0 :: "nat \<Rightarrow> ('m::finite \<Rightarrow> 'f)"
  assumes d: "distinct as" and z: "\<And>i. i < length as \<Longrightarrow> z i \<noteq> 0"
  shows "map_spmf (\<lambda>rs. map (\<lambda>i. \<lambda>m. t0 i m + z i * pev rs (as ! i) m) [0..<length as]) (iid (length as) (spmf_of_set UNIV))
       = iid (length as) (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set))"
proof -
  let ?U = "spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
  let ?k = "length as"
  have tr: "map_spmf (\<lambda>v. \<lambda>m. t0 i m + z i * v m) ?U = map_spmf (\<lambda>v. v) ?U" if "i < ?k" for i
  proof -
    have nz: "z i \<noteq> 0" using z that by simp
    have "inj (\<lambda>v :: 'm \<Rightarrow> 'f. \<lambda>m. t0 i m + z i * v m)"
      by (rule injI) (use nz in \<open>simp add: fun_eq_iff\<close>)
    then have "map_spmf (\<lambda>v. \<lambda>m. t0 i m + z i * v m) ?U = ?U" by (rule uniform_translate)
    then show ?thesis by simp
  qed
  have u: "map_spmf (\<lambda>rs. map (pev rs) as) (iid ?k ?U) = iid ?k ?U"
    by (rule pev_uniform[OF d refl])
  have "map_spmf (\<lambda>rs. map (\<lambda>i. \<lambda>m. t0 i m + z i * pev rs (as ! i) m) [0..<?k]) (iid ?k ?U)
      = map_spmf (\<lambda>vs. map (\<lambda>i. \<lambda>m. t0 i m + z i * (vs ! i) m) [0..<?k])
          (map_spmf (\<lambda>rs. map (pev rs) as) (iid ?k ?U))"
    unfolding spmf.map_comp o_def by (rule map_spmf_cong[OF refl]) simp
  also have "\<dots> = map_spmf (\<lambda>vs. map (\<lambda>i. \<lambda>m. t0 i m + z i * (vs ! i) m) [0..<?k]) (iid ?k ?U)"
    by (simp only: u)
  also have "\<dots> = map_spmf (\<lambda>vs. map (\<lambda>i. vs ! i) [0..<?k]) (iid ?k ?U)"
    by (rule iid_map_pos[where f="\<lambda>i v. \<lambda>m. t0 i m + z i * v m" and g="\<lambda>i v. v"]) (rule tr)
  also have "\<dots> = map_spmf (\<lambda>vs. vs) (iid ?k ?U)"
  proof (rule map_spmf_cong[OF refl])
    fix vs assume "vs \<in> set_spmf (iid ?k ?U)"
    then have "length vs = ?k" by (rule set_iid_length)
    then show "map (\<lambda>i. vs ! i) [0..<?k] = vs" using map_nth[of vs] by simp
  qed
  finally show ?thesis by simp
qed

lemma pint_bind:
  fixes qs :: "'f::{field,finite} list" and F :: "('m::finite \<Rightarrow> 'f) list \<Rightarrow> 'z spmf"
  assumes "distinct qs" "length qs = k"
  shows "iid k (spmf_of_set UNIV) \<bind> F = iid k (spmf_of_set UNIV) \<bind> (\<lambda>v. F (pint qs v))"
proof -
  have "iid k (spmf_of_set UNIV) \<bind> F = map_spmf (pint qs) (iid k (spmf_of_set UNIV)) \<bind> F"
    using pint_uniform[OF assms(1), where ?'m='m] assms(2) by simp
  then show ?thesis by (simp add: bind_map_spmf o_def)
qed

text \<open>Nine independent draws, reordered.\<close>

lemma nine_shuffle:
  fixes A1 :: "'a1 spmf" and A2 :: "'a2 spmf" and A3 :: "'a3 spmf" and A4 :: "'a4 spmf" and A5 :: "'a5 spmf"
    and A6 :: "'a6 spmf" and A7 :: "'a7 spmf" and A8 :: "'a8 spmf" and A9 :: "'a9 spmf"
    and F :: "'a1 \<Rightarrow> 'a2 \<Rightarrow> 'a3 \<Rightarrow> 'a4 \<Rightarrow> 'a5 \<Rightarrow> 'a6 \<Rightarrow> 'a7 \<Rightarrow> 'a8 \<Rightarrow> 'a9 \<Rightarrow> 'z spmf"
  shows "A1 \<bind> (\<lambda>s. A2 \<bind> (\<lambda>a. A3 \<bind> (\<lambda>b. A4 \<bind> (\<lambda>v. A5 \<bind> (\<lambda>w. A6 \<bind> (\<lambda>\<rho>. A7 \<bind> (\<lambda>c. A8 \<bind> (\<lambda>z. A9 \<bind> (\<lambda>x. F s a b v w \<rho> c z x)))))))))
 = A6 \<bind> (\<lambda>\<rho>. A1 \<bind> (\<lambda>s. A7 \<bind> (\<lambda>c. A2 \<bind> (\<lambda>a. A3 \<bind> (\<lambda>b. A4 \<bind> (\<lambda>v. A9 \<bind> (\<lambda>x. A5 \<bind> (\<lambda>w. A8 \<bind> (\<lambda>z. F s a b v w \<rho> c z x)))))))))"
proof -
  note c = bind_spmf_cong[OF refl]
  have "A1 \<bind> (\<lambda>s. A2 \<bind> (\<lambda>a. A3 \<bind> (\<lambda>b. A4 \<bind> (\<lambda>v. A5 \<bind> (\<lambda>w. A6 \<bind> (\<lambda>\<rho>. A7 \<bind> (\<lambda>c. A8 \<bind> (\<lambda>z. A9 \<bind> (\<lambda>x. F s a b v w \<rho> c z x)))))))))
      = A1 \<bind> (\<lambda>s. A2 \<bind> (\<lambda>a. A3 \<bind> (\<lambda>b. A4 \<bind> (\<lambda>v. A6 \<bind> (\<lambda>\<rho>. A5 \<bind> (\<lambda>w. A7 \<bind> (\<lambda>c. A8 \<bind> (\<lambda>z. A9 \<bind> (\<lambda>x. F s a b v w \<rho> c z x)))))))))"
    by (rule c, rule c, rule c, rule c, rule bind_commute_spmf)
  also have "\<dots> = A1 \<bind> (\<lambda>s. A2 \<bind> (\<lambda>a. A3 \<bind> (\<lambda>b. A6 \<bind> (\<lambda>\<rho>. A4 \<bind> (\<lambda>v. A5 \<bind> (\<lambda>w. A7 \<bind> (\<lambda>c. A8 \<bind> (\<lambda>z. A9 \<bind> (\<lambda>x. F s a b v w \<rho> c z x)))))))))"
    by (rule c, rule c, rule c, rule bind_commute_spmf)
  also have "\<dots> = A1 \<bind> (\<lambda>s. A2 \<bind> (\<lambda>a. A6 \<bind> (\<lambda>\<rho>. A3 \<bind> (\<lambda>b. A4 \<bind> (\<lambda>v. A5 \<bind> (\<lambda>w. A7 \<bind> (\<lambda>c. A8 \<bind> (\<lambda>z. A9 \<bind> (\<lambda>x. F s a b v w \<rho> c z x)))))))))"
    by (rule c, rule c, rule bind_commute_spmf)
  also have "\<dots> = A1 \<bind> (\<lambda>s. A6 \<bind> (\<lambda>\<rho>. A2 \<bind> (\<lambda>a. A3 \<bind> (\<lambda>b. A4 \<bind> (\<lambda>v. A5 \<bind> (\<lambda>w. A7 \<bind> (\<lambda>c. A8 \<bind> (\<lambda>z. A9 \<bind> (\<lambda>x. F s a b v w \<rho> c z x)))))))))"
    by (rule c, rule bind_commute_spmf)
  also have "\<dots> = A6 \<bind> (\<lambda>\<rho>. A1 \<bind> (\<lambda>s. A2 \<bind> (\<lambda>a. A3 \<bind> (\<lambda>b. A4 \<bind> (\<lambda>v. A5 \<bind> (\<lambda>w. A7 \<bind> (\<lambda>c. A8 \<bind> (\<lambda>z. A9 \<bind> (\<lambda>x. F s a b v w \<rho> c z x)))))))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = A6 \<bind> (\<lambda>\<rho>. A1 \<bind> (\<lambda>s. A2 \<bind> (\<lambda>a. A3 \<bind> (\<lambda>b. A4 \<bind> (\<lambda>v. A7 \<bind> (\<lambda>c. A5 \<bind> (\<lambda>w. A8 \<bind> (\<lambda>z. A9 \<bind> (\<lambda>x. F s a b v w \<rho> c z x)))))))))"
    by (rule c, rule c, rule c, rule c, rule c, rule bind_commute_spmf)
  also have "\<dots> = A6 \<bind> (\<lambda>\<rho>. A1 \<bind> (\<lambda>s. A2 \<bind> (\<lambda>a. A3 \<bind> (\<lambda>b. A7 \<bind> (\<lambda>c. A4 \<bind> (\<lambda>v. A5 \<bind> (\<lambda>w. A8 \<bind> (\<lambda>z. A9 \<bind> (\<lambda>x. F s a b v w \<rho> c z x)))))))))"
    by (rule c, rule c, rule c, rule c, rule bind_commute_spmf)
  also have "\<dots> = A6 \<bind> (\<lambda>\<rho>. A1 \<bind> (\<lambda>s. A2 \<bind> (\<lambda>a. A7 \<bind> (\<lambda>c. A3 \<bind> (\<lambda>b. A4 \<bind> (\<lambda>v. A5 \<bind> (\<lambda>w. A8 \<bind> (\<lambda>z. A9 \<bind> (\<lambda>x. F s a b v w \<rho> c z x)))))))))"
    by (rule c, rule c, rule c, rule bind_commute_spmf)
  also have "\<dots> = A6 \<bind> (\<lambda>\<rho>. A1 \<bind> (\<lambda>s. A7 \<bind> (\<lambda>c. A2 \<bind> (\<lambda>a. A3 \<bind> (\<lambda>b. A4 \<bind> (\<lambda>v. A5 \<bind> (\<lambda>w. A8 \<bind> (\<lambda>z. A9 \<bind> (\<lambda>x. F s a b v w \<rho> c z x)))))))))"
    by (rule c, rule c, rule bind_commute_spmf)
  also have "\<dots> = A6 \<bind> (\<lambda>\<rho>. A1 \<bind> (\<lambda>s. A7 \<bind> (\<lambda>c. A2 \<bind> (\<lambda>a. A3 \<bind> (\<lambda>b. A4 \<bind> (\<lambda>v. A5 \<bind> (\<lambda>w. A9 \<bind> (\<lambda>x. A8 \<bind> (\<lambda>z. F s a b v w \<rho> c z x)))))))))"
    by (rule c, rule c, rule c, rule c, rule c, rule c, rule c, rule bind_commute_spmf)
  also have "\<dots> = A6 \<bind> (\<lambda>\<rho>. A1 \<bind> (\<lambda>s. A7 \<bind> (\<lambda>c. A2 \<bind> (\<lambda>a. A3 \<bind> (\<lambda>b. A4 \<bind> (\<lambda>v. A9 \<bind> (\<lambda>x. A5 \<bind> (\<lambda>w. A8 \<bind> (\<lambda>z. F s a b v w \<rho> c z x)))))))))"
    by (rule c, rule c, rule c, rule c, rule c, rule c, rule bind_commute_spmf)
  finally show ?thesis .
qed

section \<open>The session\<close>

locale packed_session = core_session rho_gen enc rho_of that_of A Ls Le bl encaps decaps kem_key_gen n d slot_list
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
    and slot_list :: "'slot list" +
  fixes \<tau> :: nat
    and bs :: "gf3329 list"
    and ls :: nat
    and blk :: "('m \<Rightarrow> gf3329) \<Rightarrow> ('tb::finite \<Rightarrow> gf3329) list"
    and sgen :: "'sec spmf"
    and xsl :: "'sec \<Rightarrow> ('row::finite \<Rightarrow> gf3329) list"
    and pubof :: "'sec \<Rightarrow> 'y"
    and bitsof :: "'sec \<Rightarrow> nat \<Rightarrow> bool list"
    and bsh :: "'y \<Rightarrow> gf3329 \<Rightarrow> ('row \<Rightarrow> gf3329) \<Rightarrow> ('b \<Rightarrow> gf3329)"
    and ygen :: "'y spmf"
  assumes ps_points: "distinct (bs @ gf_points n)"
    and ps_slots: "0 < length bs"
    and ps_ls: "ls \<le> length bs"
    and ps_tau: "d \<le> \<tau>" "\<tau> + length bs \<le> n"
    and ps_blk: "length (blk s) = ls"
    and ps_xsl: "sec \<in> set_spmf sgen \<Longrightarrow> length (xsl sec) = length bs"
    and ps_split: "map_spmf (\<lambda>s. (pubof s, map (bitsof s) [0..<length bs])) sgen
        = pair_spmf ygen (iid (length bs) (iid (length bl) coin_spmf))"
    and ps_bits: "\<lbrakk> sec \<in> set_spmf sgen; length cs = \<tau> + length bs; map (pev cs) bs = xsl sec \<rbrakk>
        \<Longrightarrow> pdeg (\<tau> + 2 * length bs - 1) (\<lambda>x. bsh (pubof sec) x (pev cs x))"
    and ps_bit_slot: "\<lbrakk> sec \<in> set_spmf sgen; u < length bs \<rbrakk>
        \<Longrightarrow> bsh (pubof sec) (bs ! u) (xsl sec ! u) = core_session.bvec bl (bitsof sec u)"
begin

definition TT :: nat where "TT = \<tau> + length bs - 1"
definition bss :: "gf3329 list" where "bss = take ls bs"
definition F0 :: "gf3329 list" where "F0 = map ((!) pts) [0..<\<tau>]"
definition F0d :: "gf3329 list" where "F0d = map ((!) pts) [0..<d]"

definition sslots :: "'sec \<Rightarrow> ('m \<Rightarrow> gf3329) list" where
  "sslots sec = map (\<lambda>u. Ls (bvec (bitsof sec u))) [0..<length bs]"

text \<open>The randomness of a session up to its checks, as the polynomials the parties hold shares
  of: the selection, the bit candidates X, the reduced rows S, the re-randomiser R, and per key
  the stored blocks.\<close>

definition pmu :: "('sec \<times> ('row \<Rightarrow> gf3329) list \<times> ('m \<Rightarrow> gf3329) list \<times> ('m \<Rightarrow> gf3329) list \<times> ('tb \<Rightarrow> gf3329) list list) spmf" where
  "pmu = bind_spmf sgen (\<lambda>sec.
     bind_spmf (map_spmf (fsh bs F0 (xsl sec)) (iid \<tau> (spmf_of_set UNIV))) (\<lambda>X.
     bind_spmf (map_spmf (fsh bs F0 (sslots sec)) (iid \<tau> (spmf_of_set UNIV))) (\<lambda>S.
     bind_spmf (iid TT (spmf_of_set UNIV)) (\<lambda>rc.
     bind_spmf (map_spmf (\<lambda>vss. map (\<lambda>u. fsh bss F0d (blk (sslots sec ! u)) (vss ! u)) [0..<length bs])
            (iid (length bs) (iid d (spmf_of_set UNIV)))) (\<lambda>St.
     return_spmf (sec, X, S, rc, St))))))"

text \<open>What a member at the point x holds of the public vector before and after the
  re-randomisation.\<close>

definition mess :: "'rho list \<Rightarrow> 'y \<Rightarrow> gf3329 \<Rightarrow> ('row \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329) \<Rightarrow> ('m \<Rightarrow> gf3329)" where
  "mess \<rho>s y x xv sv = (\<lambda>m. (\<Sum>u<length bs. poly (lagp bs u) x * A (\<rho>s ! u) sv m) + Le (bsh y x xv) m)"

definition tfn :: "'rho list \<Rightarrow> 'y \<Rightarrow> ('row \<Rightarrow> gf3329) list \<Rightarrow> ('m \<Rightarrow> gf3329) list \<Rightarrow> ('m \<Rightarrow> gf3329) list \<Rightarrow> gf3329 \<Rightarrow> ('m \<Rightarrow> gf3329)" where
  "tfn \<rho>s y X S rc x = (\<lambda>m. mess \<rho>s y x (pev X x) (pev S x) m + poly (zp bs) x * pev rc x m)"

definition pkview where
  "pkview C r = (case r of (sec, X, S, rc, St) \<Rightarrow>
     (pubof sec, \<lambda>j. if j \<in> C then Some (pev X (pts ! j), pev S (pts ! j), pev rc (pts ! j),
                                        map (\<lambda>u. pev (St ! u) (pts ! j)) [0..<length bs]) else None))"

definition pkres where
  "pkres C v = (fst v, \<lambda>j. if j \<in> C then snd v j else None)"

definition popn where
  "popn \<rho>s r = (case r of (sec, X, S, rc, St) \<Rightarrow> map (\<lambda>j. tfn \<rho>s (pubof sec) X S rc (pts ! j)) [0..<n])"

definition pkp where
  "pkp \<rho>s r u = (case r of (sec, X, S, rc, St) \<Rightarrow> key_of (\<rho>s ! u) (bitsof sec u))"

definition pssh where
  "pssh r u j = (case r of (sec, X, S, rc, St) \<Rightarrow> pev (St ! u) (pts ! j))"

text \<open>The ideal key generation of one key with its stored blocks.\<close>

definition pkas :: "('ek \<times> ('m \<Rightarrow> gf3329) \<times> ('tb \<Rightarrow> gf3329) list) spmf" where
  "pkas = do { \<rho> \<leftarrow> rho_gen; bits \<leftarrow> iid (length bl) coin_spmf;
               cs \<leftarrow> map_spmf (fsh bss F0d (blk (Ls (bvec bits)))) (iid d (spmf_of_set UNIV));
               return_spmf (enc \<rho> (LT \<rho> (bvec bits)), Ls (bvec bits), map (\<lambda>j. pev cs (pts ! j)) [0..<n]) }"

text \<open>The simulator's side. \<open>QQ C\<close> lists \<open>\<tau> + l - 1\<close> parties that contain C: with the l slots
  their values fix a row of the public vector. \<open>PD C\<close> lists d parties that contain C.\<close>

definition PP :: "nat set \<Rightarrow> nat list" where "PP C = padl n \<tau> C"
definition QQ :: "nat set \<Rightarrow> nat list" where "QQ C = padl n TT C"
definition PD :: "nat set \<Rightarrow> nat list" where "PD C = padl n d C"

definition psopn where
  "psopn C r eks x = (case r of (sec, X, S, rc, St) \<Rightarrow>
     map (\<lambda>j. pev (fsh bs (map ((!) pts) (QQ C)) (map that_of eks)
            (map (\<lambda>i. if QQ C ! i \<in> C then tfn (map rho_of eks) (pubof sec) X S rc (pts ! (QQ C ! i)) else x ! i) [0..<TT]))
          (pts ! j)) [0..<n])"

definition pctr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'tb \<Rightarrow> gf3329) \<Rightarrow> (nat \<Rightarrow> 'tb \<Rightarrow> gf3329) \<Rightarrow> nat \<Rightarrow> ('tb \<Rightarrow> gf3329) \<Rightarrow> ('tb \<Rightarrow> gf3329)" where
  "pctr C w g j v = ptr bss pts (PD C) C w g j v"

subsection \<open>Points\<close>

lemma pts_facts: "distinct pts" "length pts = n"
  using gf_points[OF mpc_n_le] by simp_all

lemma slots_parties:
  assumes "distinct js" "set js \<subseteq> {..<n}"
  shows "distinct (bs @ map ((!) pts) js)" "distinct (bss @ map ((!) pts) js)"
proof -
  have dm: "distinct (map ((!) pts) js)"
    using assms pts_facts by (auto simp add: distinct_map inj_on_def nth_eq_iff_index_eq subset_iff)
  have sub: "set (map ((!) pts) js) \<subseteq> set pts" using assms pts_facts by (auto simp add: subset_iff)
  show a: "distinct (bs @ map ((!) pts) js)" using ps_points dm sub by auto
  have "set bss \<subseteq> set bs" unfolding bss_def by (rule set_take_subset)
  moreover have "distinct bss" using ps_points by (simp add: bss_def)
  ultimately show "distinct (bss @ map ((!) pts) js)" using a by auto
qed

lemma TT_facts: "\<tau> \<le> TT" "TT < n" "length bs + TT = \<tau> + 2 * length bs - 1" "d \<le> TT" "\<tau> < n" "TT + 1 = \<tau> + length bs"
  using ps_slots ps_tau unfolding TT_def by linarith+

lemma F0_facts: "distinct (bs @ F0)" "length F0 = \<tau>" "distinct (bss @ F0d)" "length F0d = d"
proof -
  have "set [0..<\<tau>] \<subseteq> {..<n}" "set [0..<d] \<subseteq> {..<n}" using TT_facts(5) mpc_d_less_n by auto
  then show "distinct (bs @ F0)" "distinct (bss @ F0d)"
    unfolding F0_def F0d_def using slots_parties[of "[0..<\<tau>]"] slots_parties[of "[0..<d]"] by simp_all
  show "length F0 = \<tau>" "length F0d = d" by (simp_all add: F0_def F0d_def)
qed

lemma length_bss: "length bss = ls" using ps_ls by (simp add: bss_def)

lemma length_sslots: "length (sslots sec) = length bs" by (simp add: sslots_def)

lemma tfn_pdeg:
  assumes sec: "sec \<in> set_spmf sgen" and lX: "length X = \<tau> + length bs" and sX: "map (pev X) bs = xsl sec"
    and lS: "length S = \<tau> + length bs" and lr: "length rc = TT"
  shows "pdeg (length bs + TT) (tfn \<rho>s (pubof sec) X S rc)"
proof -
  let ?K = "length bs + TT"
  have K: "?K = \<tau> + 2 * length bs - 1" by (rule TT_facts(3))
  have t1: "pdeg ?K (\<lambda>x. \<lambda>m. poly (lagp bs u) x * A (\<rho>s ! u) (pev S x) m)" if u: "u < length bs" for u
  proof -
    have "pdeg (\<tau> + length bs) (\<lambda>x. A (\<rho>s ! u) (pev S x))"
      using pdeg_linear[OF lin(3) pdeg_pev[of S]] lS by simp
    then have p: "pdeg (\<tau> + length bs + (length bs - 1)) (\<lambda>x. \<lambda>m. poly (lagp bs u) x * A (\<rho>s ! u) (pev S x) m)"
      by (rule pdeg_pmult[OF degree_lagp[OF u]])
    have e: "\<tau> + length bs + (length bs - 1) = ?K" using ps_slots K by linarith
    show ?thesis using p unfolding e .
  qed
  have s1: "pdeg ?K (\<lambda>x. \<lambda>m. \<Sum>u<length bs. poly (lagp bs u) x * A (\<rho>s ! u) (pev S x) m)"
    by (rule pdeg_sum) (rule t1)
  have t2: "pdeg ?K (\<lambda>x. Le (bsh (pubof sec) x (pev X x)))"
    unfolding K by (rule pdeg_linear[OF lin(2) ps_bits[OF sec lX sX]])
  have "pdeg (TT + length bs) (\<lambda>x. \<lambda>m. poly (zp bs) x * pev rc x m)"
    by (rule pdeg_pmult[OF degree_zp]) (use pdeg_pev[of rc] lr in simp)
  then have t3: "pdeg ?K (\<lambda>x. \<lambda>m. poly (zp bs) x * pev rc x m)" by (simp add: add.commute)
  have "pdeg ?K (\<lambda>x. \<lambda>m. ((\<Sum>u<length bs. poly (lagp bs u) x * A (\<rho>s ! u) (pev S x) m) + Le (bsh (pubof sec) x (pev X x)) m)
           + poly (zp bs) x * pev rc x m)"
    by (rule pdeg_add[OF pdeg_add[OF s1 t2] t3])
  then show ?thesis by (simp add: tfn_def[abs_def] mess_def)
qed

lemma tfn_slot:
  assumes sec: "sec \<in> set_spmf sgen" and sX: "map (pev X) bs = xsl sec" and sS: "map (pev S) bs = sslots sec"
    and u: "u < length bs"
  shows "tfn \<rho>s (pubof sec) X S rc (bs ! u) = LT (\<rho>s ! u) (bvec (bitsof sec u))"
proof -
  have db: "distinct bs" using ps_points by simp
  have "map (pev X) bs ! u = xsl sec ! u" by (simp only: sX)
  then have x: "pev X (bs ! u) = xsl sec ! u" using u by simp
  have "map (pev S) bs ! u = sslots sec ! u" by (simp only: sS)
  then have s: "pev S (bs ! u) = Ls (bvec (bitsof sec u))" using u by (simp add: sslots_def)
  have z: "poly (zp bs) (bs ! u) = 0" using u by (simp add: zp_zero_iff)
  have sum: "(\<Sum>v<length bs. poly (lagp bs v) (bs ! u) * A (\<rho>s ! v) w m) = A (\<rho>s ! u) w m" for w m
  proof -
    have "(\<Sum>v<length bs. poly (lagp bs v) (bs ! u) * A (\<rho>s ! v) w m) = (\<Sum>v<length bs. if v = u then A (\<rho>s ! v) w m else 0)"
      by (rule sum.cong[OF refl]) (simp add: lagp_at[OF db _ u])
    also have "\<dots> = A (\<rho>s ! u) w m" using u by simp
    finally show ?thesis .
  qed
  show ?thesis
    by (rule ext) (simp add: tfn_def mess_def x s z sum ps_bit_slot[OF sec u] LT_def)
qed

subsection \<open>Both experiments as one function of independent samples\<close>

context
  fixes C :: "nat set"
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
begin

lemma PP_facts: "distinct (PP C)" "set (PP C) \<subseteq> {..<n}" "length (PP C) = \<tau>" "C \<subseteq> set (PP C)"
proof -
  have c: "card C \<le> \<tau>" using C(2) ps_tau(1) by linarith
  show "distinct (PP C)" "set (PP C) \<subseteq> {..<n}" "length (PP C) = \<tau>" "C \<subseteq> set (PP C)"
    unfolding PP_def by (rule padl[OF C(1) c TT_facts(5)])+
qed

lemma QQ_facts: "distinct (QQ C)" "set (QQ C) \<subseteq> {..<n}" "length (QQ C) = TT" "C \<subseteq> set (QQ C)"
proof -
  have c: "card C \<le> TT" using C(2) TT_facts(4) by linarith
  show "distinct (QQ C)" "set (QQ C) \<subseteq> {..<n}" "length (QQ C) = TT" "C \<subseteq> set (QQ C)"
    unfolding QQ_def by (rule padl[OF C(1) c TT_facts(2)])+
qed

lemma PD_facts: "distinct (PD C)" "set (PD C) \<subseteq> {..<n}" "length (PD C) = d" "C \<subseteq> set (PD C)"
  unfolding PD_def by (rule padl[OF C(1) C(2) mpc_d_less_n])+

abbreviation "pp \<equiv> map ((!) pts) (PP C)"
abbreviation "pq \<equiv> map ((!) pts) (QQ C)"
abbreviation "pd \<equiv> map ((!) pts) (PD C)"

lemma pos_in:
  assumes "distinct js" "C \<subseteq> set js" "j \<in> C"
  shows "posn js j < length js" "js ! posn js j = j"
proof -
  have "j \<in> set js" using assms by auto
  then obtain i where i: "i < length js" "js ! i = j" by (auto simp add: in_set_conv_nth)
  have "posn js j = i" using posn_nth[OF assms(1) i(1)] i(2) by simp
  then show "posn js j < length js" "js ! posn js j = j" using i by simp_all
qed

text \<open>What one key's stored blocks give: the shares of C, and every party's share.\<close>

definition FK :: "bool list \<Rightarrow> ('tb \<Rightarrow> gf3329) list \<Rightarrow> (nat \<Rightarrow> ('tb \<Rightarrow> gf3329) option) \<times> ('tb \<Rightarrow> gf3329) list" where
  "FK bits vs = (\<lambda>j. if j \<in> C then Some (pev (fsh bss pd (blk (Ls (bvec bits))) vs) (pts ! j)) else None,
                 map (\<lambda>k. pev (fsh bss pd (blk (Ls (bvec bits))) vs) (pts ! k)) [0..<n])"

definition LD :: "bool list list \<Rightarrow> ((nat \<Rightarrow> ('tb \<Rightarrow> gf3329) option) \<times> ('tb \<Rightarrow> gf3329) list) list spmf" where
  "LD bitsl = map_spmf (\<lambda>vss. map (\<lambda>u. FK (bitsl ! u) (vss ! u)) [0..<length bs])
                (iid (length bs) (iid d (spmf_of_set UNIV)))"

definition HH where
  "HH \<rho>s y bitsl xP sP v L =
    (\<rho>s,
     (y, \<lambda>j. if j \<in> C then Some (xP ! posn (PP C) j, sP ! posn (PP C) j, v ! posn (QQ C) j,
                                 map (\<lambda>u. the (fst (L ! u) j)) [0..<length bs]) else None),
     Some (map (\<lambda>j. pev (fsh bs pq (map (\<lambda>u. LT (\<rho>s ! u) (bvec (bitsl ! u))) [0..<length bs])
               (map (\<lambda>i. if QQ C ! i \<in> C
                         then (\<lambda>m. mess \<rho>s y (pts ! (QQ C ! i)) (xP ! posn (PP C) (QQ C ! i)) (sP ! posn (PP C) (QQ C ! i)) m
                                   + poly (zp bs) (pts ! (QQ C ! i)) * (v ! i) m)
                         else v ! i) [0..<TT])) (pts ! j)) [0..<n],
           map (\<lambda>u. (fst (key_of (\<rho>s ! u) (bitsl ! u)), snd (key_of (\<rho>s ! u) (bitsl ! u)), snd (L ! u))) [0..<length bs]))"

definition KK where
  "KK \<rho>s y bitsl = do {
     xP \<leftarrow> iid \<tau> (spmf_of_set UNIV); sP \<leftarrow> iid \<tau> (spmf_of_set UNIV); v \<leftarrow> iid TT (spmf_of_set UNIV);
     L \<leftarrow> LD bitsl;
     return_spmf (HH \<rho>s y bitsl xP sP v L) }"

definition CAN where
  "CAN = do { \<rho>s \<leftarrow> iid (length bs) rho_gen; y \<leftarrow> ygen; bitsl \<leftarrow> iid (length bs) (iid (length bl) coin_spmf);
              KK \<rho>s y bitsl }"

text \<open>The session's randomness in the coordinates of C.\<close>

lemma pmu_coords:
  "pmu = sgen \<bind> (\<lambda>sec. iid \<tau> (spmf_of_set UNIV) \<bind> (\<lambda>xP. iid \<tau> (spmf_of_set UNIV) \<bind> (\<lambda>sP.
           iid TT (spmf_of_set UNIV) \<bind> (\<lambda>rc. iid (length bs) (iid d (spmf_of_set UNIV)) \<bind> (\<lambda>stc.
             return_spmf (sec, fsh bs pp (xsl sec) xP, fsh bs pp (sslots sec) sP, rc,
                          map (\<lambda>u. fsh bss pd (blk (sslots sec ! u)) (stc ! u)) [0..<length bs]))))))"
proof -
  interpret f0: ppts bs F0 by unfold_locales (rule F0_facts(1))
  interpret fd: ppts bss F0d by unfold_locales (rule F0_facts(3))
  have dP: "distinct (bs @ pp)" by (rule slots_parties(1)[OF PP_facts(1,2)])
  have dD: "distinct (bss @ pd)" by (rule slots_parties(2)[OF PD_facts(1,2)])
  have rX: "map_spmf (fsh bs F0 sl) (iid \<tau> (spmf_of_set UNIV)) = map_spmf (fsh bs pp sl) (iid \<tau> (spmf_of_set UNIV))"
    if "length sl = length bs" for sl :: "('zz::finite \<Rightarrow> gf3329) list"
    using f0.fsh_recoord[OF dP _ that] PP_facts(3) F0_facts(2) by simp
  have rD: "map_spmf (fsh bss F0d sl) (iid d (spmf_of_set UNIV)) = map_spmf (fsh bss pd sl) (iid d (spmf_of_set UNIV))"
    if "length sl = ls" for sl :: "('tb \<Rightarrow> gf3329) list"
    using fd.fsh_recoord[OF dD, of sl] that PD_facts(3) F0_facts(4) length_bss by simp
  have rSt: "map_spmf (\<lambda>vss. map (\<lambda>u. fsh bss F0d (blk (sslots sec ! u)) (vss ! u)) [0..<length bs]) (iid (length bs) (iid d (spmf_of_set UNIV)))
           = map_spmf (\<lambda>vss. map (\<lambda>u. fsh bss pd (blk (sslots sec ! u)) (vss ! u)) [0..<length bs]) (iid (length bs) (iid d (spmf_of_set UNIV)))" for sec
    by (rule iid_map_pos) (rule rD, rule ps_blk)
  have "pmu = sgen \<bind> (\<lambda>sec. map_spmf (fsh bs pp (xsl sec)) (iid \<tau> (spmf_of_set UNIV)) \<bind> (\<lambda>X :: ('row \<Rightarrow> gf3329) list.
           map_spmf (fsh bs pp (sslots sec)) (iid \<tau> (spmf_of_set UNIV)) \<bind> (\<lambda>S :: ('m \<Rightarrow> gf3329) list.
           iid TT (spmf_of_set UNIV) \<bind> (\<lambda>rc :: ('m \<Rightarrow> gf3329) list.
           map_spmf (\<lambda>vss. map (\<lambda>u. fsh bss pd (blk (sslots sec ! u)) (vss ! u)) [0..<length bs]) (iid (length bs) (iid d (spmf_of_set UNIV))) \<bind> (\<lambda>St :: ('tb \<Rightarrow> gf3329) list list.
             return_spmf (sec, X, S, rc, St))))))"
    unfolding pmu_def
  proof (rule bind_spmf_cong[OF refl])
    fix sec assume sec: "sec \<in> set_spmf sgen"
    show "map_spmf (fsh bs F0 (xsl sec)) (iid \<tau> (spmf_of_set UNIV)) \<bind> (\<lambda>X :: ('row \<Rightarrow> gf3329) list.
           map_spmf (fsh bs F0 (sslots sec)) (iid \<tau> (spmf_of_set UNIV)) \<bind> (\<lambda>S :: ('m \<Rightarrow> gf3329) list.
           iid TT (spmf_of_set UNIV) \<bind> (\<lambda>rc :: ('m \<Rightarrow> gf3329) list.
           map_spmf (\<lambda>vss. map (\<lambda>u. fsh bss F0d (blk (sslots sec ! u)) (vss ! u)) [0..<length bs]) (iid (length bs) (iid d (spmf_of_set UNIV))) \<bind> (\<lambda>St :: ('tb \<Rightarrow> gf3329) list list.
             return_spmf (sec, X, S, rc, St)))))
        = map_spmf (fsh bs pp (xsl sec)) (iid \<tau> (spmf_of_set UNIV)) \<bind> (\<lambda>X :: ('row \<Rightarrow> gf3329) list.
           map_spmf (fsh bs pp (sslots sec)) (iid \<tau> (spmf_of_set UNIV)) \<bind> (\<lambda>S :: ('m \<Rightarrow> gf3329) list.
           iid TT (spmf_of_set UNIV) \<bind> (\<lambda>rc :: ('m \<Rightarrow> gf3329) list.
           map_spmf (\<lambda>vss. map (\<lambda>u. fsh bss pd (blk (sslots sec ! u)) (vss ! u)) [0..<length bs]) (iid (length bs) (iid d (spmf_of_set UNIV))) \<bind> (\<lambda>St :: ('tb \<Rightarrow> gf3329) list list.
             return_spmf (sec, X, S, rc, St)))))"
      by (simp only: rX[OF ps_xsl[OF sec]] rX[OF length_sslots] rSt)
  qed
  then show ?thesis by (simp add: bind_map_spmf o_def)
qed

text \<open>The session, point by point.\<close>

lemma atP:
  assumes "length sl = length bs" "length vs = \<tau>" "j \<in> C"
  shows "pev (fsh bs pp sl vs) (pts ! j) = (vs ! posn (PP C) j :: 'zz::finite \<Rightarrow> gf3329)"
proof -
  interpret ppts bs pp by unfold_locales (rule slots_parties(1)[OF PP_facts(1,2)])
  note p = pos_in[OF PP_facts(1) PP_facts(4) assms(3)]
  have "pev (fsh bs pp sl vs) (pp ! posn (PP C) j) = vs ! posn (PP C) j"
    by (rule fsh_val_nth) (use assms p PP_facts(3) in simp_all)
  then show ?thesis using p by simp
qed

definition gR where
  "gR \<rho>s sec X S rc = map (\<lambda>i. \<lambda>m. (if QQ C ! i \<in> C then 0 else mess \<rho>s (pubof sec) (pq ! i) (pev X (pq ! i)) (pev S (pq ! i)) m)
        + (if QQ C ! i \<in> C then 1 else poly (zp bs) (pq ! i)) * pev rc (pq ! i) m) [0..<TT]"

lemma gR_uniform:
  "map_spmf (gR \<rho>s sec X S) (iid TT (spmf_of_set UNIV)) = iid TT (spmf_of_set UNIV)"
proof -
  have dq: "distinct (bs @ pq)" by (rule slots_parties(1)[OF QQ_facts(1,2)])
  then have d: "distinct pq" by simp
  have l: "length pq = TT" by (simp add: QQ_facts(3))
  have nz: "(if QQ C ! i \<in> C then 1 else poly (zp bs) (pq ! i)) \<noteq> 0" if "i < length pq" for i
  proof -
    have "pq ! i \<in> set pq" using that by (rule nth_mem)
    then have "pq ! i \<notin> set bs" using dq by auto
    then show ?thesis by (simp add: zp_zero_iff)
  qed
  have "map_spmf (\<lambda>rc. map (\<lambda>i. \<lambda>m. (if QQ C ! i \<in> C then 0 else mess \<rho>s (pubof sec) (pq ! i) (pev X (pq ! i)) (pev S (pq ! i)) m)
          + (if QQ C ! i \<in> C then 1 else poly (zp bs) (pq ! i)) * pev rc (pq ! i) m) [0..<length pq])
        (iid (length pq) (spmf_of_set UNIV))
      = iid (length pq) (spmf_of_set (UNIV :: ('m \<Rightarrow> gf3329) set))"
    by (rule rerand_index[OF d]) (rule nz)
  then show ?thesis unfolding l gR_def[abs_def] by simp
qed

lemma real_point:
  fixes stc :: "('tb \<Rightarrow> gf3329) list list"
  assumes sec: "sec \<in> set_spmf sgen" and lx: "length xP = \<tau>" and lsP: "length sP = \<tau>" and lr: "length rc = TT"
  defines "X \<equiv> fsh bs pp (xsl sec) xP" and "S \<equiv> fsh bs pp (sslots sec) sP"
  defines "r \<equiv> (sec, X, S, rc, map (\<lambda>u. fsh bss pd (blk (sslots sec ! u)) (stc ! u)) [0..<length bs])"
  shows "(\<rho>s, pkview C r, Some (popn \<rho>s r, map (\<lambda>u. (fst (pkp \<rho>s r u), snd (pkp \<rho>s r u), map (pssh r u) [0..<n])) [0..<length bs]))
       = HH \<rho>s (pubof sec) (map (bitsof sec) [0..<length bs]) xP sP (gR \<rho>s sec X S rc)
            (map (\<lambda>u. FK (map (bitsof sec) [0..<length bs] ! u) (stc ! u)) [0..<length bs])"
proof -
  interpret p: ppts bs pp by unfold_locales (rule slots_parties(1)[OF PP_facts(1,2)])
  interpret q: ppts bs pq by unfold_locales (rule slots_parties(1)[OF QQ_facts(1,2)])
  let ?y = "pubof sec"
  have lxs: "length (xsl sec) = length bs" by (rule ps_xsl[OF sec])
  have lX: "length X = \<tau> + length bs" unfolding X_def using p.length_fsh[OF lxs, of xP] lx PP_facts(3) by simp
  have lS: "length S = \<tau> + length bs" unfolding S_def using p.length_fsh[OF length_sslots, of sP sec] lsP PP_facts(3) by simp
  have sX: "map (pev X) bs = xsl sec" unfolding X_def by (rule p.fsh_slots[OF lxs]) (simp add: lx PP_facts(3))
  have sS: "map (pev S) bs = sslots sec" unfolding S_def by (rule p.fsh_slots[OF length_sslots]) (simp add: lsP PP_facts(3))
  have xC: "pev X (pts ! j) = xP ! posn (PP C) j" if "j \<in> C" for j unfolding X_def by (rule atP[OF lxs lx that])
  have sC: "pev S (pts ! j) = sP ! posn (PP C) j" if "j \<in> C" for j unfolding S_def by (rule atP[OF length_sslots lsP that])
  have lg: "length (gR \<rho>s sec X S rc) = TT" by (simp add: gR_def)
  have qi: "pq ! i = pts ! (QQ C ! i)" if "i < TT" for i using that QQ_facts(3) by simp
  have gC: "gR \<rho>s sec X S rc ! i = pev rc (pq ! i)" if "i < TT" "QQ C ! i \<in> C" for i
    using that by (simp add: gR_def fun_eq_iff)
  have gN: "gR \<rho>s sec X S rc ! i = tfn \<rho>s ?y X S rc (pq ! i)" if "i < TT" "QQ C ! i \<notin> C" for i
    using that by (simp add: gR_def tfn_def fun_eq_iff)
  have rC: "pev rc (pts ! j) = gR \<rho>s sec X S rc ! posn (QQ C) j" if j: "j \<in> C" for j
  proof -
    note p = pos_in[OF QQ_facts(1) QQ_facts(4) j]
    have i: "posn (QQ C) j < TT" using p(1) QQ_facts(3) by simp
    show ?thesis using gC[OF i] p(2) j qi[OF i] by simp
  qed
  text \<open>the view\<close>
  have stv: "pev (fsh bss pd (blk (sslots sec ! u)) (stc ! u)) (pts ! j)
      = the (fst (FK (map (bitsof sec) [0..<length bs] ! u) (stc ! u)) j)" if "u < length bs" "j \<in> C" for u j
    using that by (simp add: FK_def sslots_def)
  have view: "pkview C r = (?y, \<lambda>j. if j \<in> C then Some (xP ! posn (PP C) j, sP ! posn (PP C) j, gR \<rho>s sec X S rc ! posn (QQ C) j,
        map (\<lambda>u. the (fst (map (\<lambda>u. FK (map (bitsof sec) [0..<length bs] ! u) (stc ! u)) [0..<length bs] ! u) j)) [0..<length bs]) else None)"
    unfolding pkview_def r_def by (simp add: fun_eq_iff xC sC rC stv cong: map_cong)
  text \<open>the opening\<close>
  have pd: "pdeg (length bs + length pq) (tfn \<rho>s ?y X S rc)"
    using tfn_pdeg[OF sec lX sX lS lr] QQ_facts(3) by simp
  have tsl: "map (tfn \<rho>s ?y X S rc) bs = map (\<lambda>u. LT (\<rho>s ! u) (bvec (map (bitsof sec) [0..<length bs] ! u))) [0..<length bs]"
    by (rule nth_equalityI) (simp_all add: tfn_slot[OF sec sX sS])
  have tvl: "map (tfn \<rho>s ?y X S rc) pq = map (\<lambda>i. if QQ C ! i \<in> C
       then (\<lambda>m. mess \<rho>s ?y (pts ! (QQ C ! i)) (xP ! posn (PP C) (QQ C ! i)) (sP ! posn (PP C) (QQ C ! i)) m
                 + poly (zp bs) (pts ! (QQ C ! i)) * (gR \<rho>s sec X S rc ! i) m)
       else gR \<rho>s sec X S rc ! i) [0..<TT]"
  proof (rule nth_equalityI)
    show "length (map (tfn \<rho>s ?y X S rc) pq) = length (map (\<lambda>i. if QQ C ! i \<in> C
       then (\<lambda>m. mess \<rho>s ?y (pts ! (QQ C ! i)) (xP ! posn (PP C) (QQ C ! i)) (sP ! posn (PP C) (QQ C ! i)) m
                 + poly (zp bs) (pts ! (QQ C ! i)) * (gR \<rho>s sec X S rc ! i) m)
       else gR \<rho>s sec X S rc ! i) [0..<TT])" by (simp add: QQ_facts(3))
    fix i assume "i < length (map (tfn \<rho>s ?y X S rc) pq)"
    then have i: "i < TT" by (simp add: QQ_facts(3))
    show "map (tfn \<rho>s ?y X S rc) pq ! i = map (\<lambda>i. if QQ C ! i \<in> C
       then (\<lambda>m. mess \<rho>s ?y (pts ! (QQ C ! i)) (xP ! posn (PP C) (QQ C ! i)) (sP ! posn (PP C) (QQ C ! i)) m
                 + poly (zp bs) (pts ! (QQ C ! i)) * (gR \<rho>s sec X S rc ! i) m)
       else gR \<rho>s sec X S rc ! i) [0..<TT] ! i"
    proof (cases "QQ C ! i \<in> C")
      case True
      have "tfn \<rho>s ?y X S rc (pts ! (QQ C ! i)) = (\<lambda>m. mess \<rho>s ?y (pts ! (QQ C ! i)) (xP ! posn (PP C) (QQ C ! i)) (sP ! posn (PP C) (QQ C ! i)) m
                 + poly (zp bs) (pts ! (QQ C ! i)) * (gR \<rho>s sec X S rc ! i) m)"
        using gC[OF i True] qi[OF i] by (simp add: tfn_def xC[OF True] sC[OF True])
      then show ?thesis using i True QQ_facts(3) by simp
    next
      case False
      then show ?thesis using i gN[OF i False] QQ_facts(3) by simp
    qed
  qed
  have opn: "popn \<rho>s r = map (\<lambda>j. pev (fsh bs pq (map (\<lambda>u. LT (\<rho>s ! u) (bvec (map (bitsof sec) [0..<length bs] ! u))) [0..<length bs])
       (map (\<lambda>i. if QQ C ! i \<in> C
          then (\<lambda>m. mess \<rho>s ?y (pts ! (QQ C ! i)) (xP ! posn (PP C) (QQ C ! i)) (sP ! posn (PP C) (QQ C ! i)) m
                 + poly (zp bs) (pts ! (QQ C ! i)) * (gR \<rho>s sec X S rc ! i) m)
          else gR \<rho>s sec X S rc ! i) [0..<TT])) (pts ! j)) [0..<n]"
  proof -
    have "tfn \<rho>s ?y X S rc x = pev (fsh bs pq (map (tfn \<rho>s ?y X S rc) bs) (map (tfn \<rho>s ?y X S rc) pq)) x" for x
      by (rule q.pdeg_fsh[OF pd])
    then show ?thesis unfolding popn_def r_def by (simp only: tsl tvl prod.case)
  qed
  text \<open>the keys and the kept shares\<close>
  have keys: "map (\<lambda>u. (fst (pkp \<rho>s r u), snd (pkp \<rho>s r u), map (pssh r u) [0..<n])) [0..<length bs]
      = map (\<lambda>u. (fst (key_of (\<rho>s ! u) (map (bitsof sec) [0..<length bs] ! u)), snd (key_of (\<rho>s ! u) (map (bitsof sec) [0..<length bs] ! u)),
           snd (map (\<lambda>u. FK (map (bitsof sec) [0..<length bs] ! u) (stc ! u)) [0..<length bs] ! u))) [0..<length bs]"
    by (rule map_cong[OF refl]) (simp add: pkp_def pssh_def r_def FK_def sslots_def)
  show ?thesis unfolding HH_def by (simp only: view opn keys)
qed

lemma real_can:
  "map_spmf (\<lambda>z. (fst z, pkview C (snd z), Some (popn (fst z) (snd z),
        map (\<lambda>u. (fst (pkp (fst z) (snd z) u), snd (pkp (fst z) (snd z) u), map (pssh (snd z) u) [0..<n])) [0..<length bs])))
     (pair_spmf (iid (length bs) rho_gen) pmu) = CAN"
proof -
  let ?R = "iid (length bs) rho_gen"
  let ?IX = "iid \<tau> (spmf_of_set (UNIV :: ('row \<Rightarrow> gf3329) set))"
  let ?IS = "iid \<tau> (spmf_of_set (UNIV :: ('m \<Rightarrow> gf3329) set))"
  let ?IR = "iid TT (spmf_of_set (UNIV :: ('m \<Rightarrow> gf3329) set))"
  let ?IST = "iid (length bs) (iid d (spmf_of_set (UNIV :: ('tb \<Rightarrow> gf3329) set)))"
  let ?bl = "\<lambda>sec. map (bitsof sec) [0..<length bs]"
  have "map_spmf (\<lambda>z. (fst z, pkview C (snd z), Some (popn (fst z) (snd z),
        map (\<lambda>u. (fst (pkp (fst z) (snd z) u), snd (pkp (fst z) (snd z) u), map (pssh (snd z) u) [0..<n])) [0..<length bs])))
     (pair_spmf ?R pmu)
    = ?R \<bind> (\<lambda>\<rho>s. sgen \<bind> (\<lambda>sec. ?IX \<bind> (\<lambda>xP. ?IS \<bind> (\<lambda>sP. ?IR \<bind> (\<lambda>rc. ?IST \<bind> (\<lambda>stc.
        return_spmf (let r = (sec, fsh bs pp (xsl sec) xP, fsh bs pp (sslots sec) sP, rc,
                          map (\<lambda>u. fsh bss pd (blk (sslots sec ! u)) (stc ! u)) [0..<length bs])
          in (\<rho>s, pkview C r, Some (popn \<rho>s r, map (\<lambda>u. (fst (pkp \<rho>s r u), snd (pkp \<rho>s r u), map (pssh r u) [0..<n])) [0..<length bs])))))))))"
    by (simp add: pmu_coords pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc Let_def)
  also have "\<dots> = ?R \<bind> (\<lambda>\<rho>s. sgen \<bind> (\<lambda>sec. ?IX \<bind> (\<lambda>xP. ?IS \<bind> (\<lambda>sP. ?IR \<bind> (\<lambda>rc. ?IST \<bind> (\<lambda>stc.
        return_spmf (HH \<rho>s (pubof sec) (?bl sec) xP sP (gR \<rho>s sec (fsh bs pp (xsl sec) xP) (fsh bs pp (sslots sec) sP) rc)
            (map (\<lambda>u. FK (?bl sec ! u) (stc ! u)) [0..<length bs]))))))))"
  proof (intro bind_spmf_cong refl)
    fix \<rho>s sec xP sP rc stc
    assume sec: "sec \<in> set_spmf sgen" and "xP \<in> set_spmf ?IX" "sP \<in> set_spmf ?IS" "rc \<in> set_spmf ?IR" and st: "stc \<in> set_spmf ?IST"
    then have l: "length xP = \<tau>" "length sP = \<tau>" "length rc = TT" by (auto dest: set_iid_length)
    show "return_spmf (let r = (sec, fsh bs pp (xsl sec) xP, fsh bs pp (sslots sec) sP, rc,
                          map (\<lambda>u. fsh bss pd (blk (sslots sec ! u)) (stc ! u)) [0..<length bs])
          in (\<rho>s, pkview C r, Some (popn \<rho>s r, map (\<lambda>u. (fst (pkp \<rho>s r u), snd (pkp \<rho>s r u), map (pssh r u) [0..<n])) [0..<length bs])))
        = return_spmf (HH \<rho>s (pubof sec) (?bl sec) xP sP (gR \<rho>s sec (fsh bs pp (xsl sec) xP) (fsh bs pp (sslots sec) sP) rc)
            (map (\<lambda>u. FK (?bl sec ! u) (stc ! u)) [0..<length bs]))"
      unfolding Let_def using real_point[OF sec l, where stc = stc and \<rho>s = \<rho>s] by simp
  qed
  also have "\<dots> = ?R \<bind> (\<lambda>\<rho>s. sgen \<bind> (\<lambda>sec. KK \<rho>s (pubof sec) (?bl sec)))"
  proof (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl])
    fix \<rho>s sec
    have inner: "?IR \<bind> (\<lambda>rc. ?IST \<bind> (\<lambda>stc. return_spmf (HH \<rho>s (pubof sec) (?bl sec) xP sP
              (gR \<rho>s sec (fsh bs pp (xsl sec) xP) (fsh bs pp (sslots sec) sP) rc) (map (\<lambda>u. FK (?bl sec ! u) (stc ! u)) [0..<length bs]))))
        = ?IR \<bind> (\<lambda>v. LD (?bl sec) \<bind> (\<lambda>L. return_spmf (HH \<rho>s (pubof sec) (?bl sec) xP sP v L)))" for xP sP
    proof -
      have "?IR \<bind> (\<lambda>rc. ?IST \<bind> (\<lambda>stc. return_spmf (HH \<rho>s (pubof sec) (?bl sec) xP sP
              (gR \<rho>s sec (fsh bs pp (xsl sec) xP) (fsh bs pp (sslots sec) sP) rc) (map (\<lambda>u. FK (?bl sec ! u) (stc ! u)) [0..<length bs]))))
          = map_spmf (gR \<rho>s sec (fsh bs pp (xsl sec) xP) (fsh bs pp (sslots sec) sP)) ?IR \<bind> (\<lambda>v. LD (?bl sec) \<bind> (\<lambda>L.
              return_spmf (HH \<rho>s (pubof sec) (?bl sec) xP sP v L)))"
        by (simp add: LD_def bind_map_spmf o_def)
      then show ?thesis by (simp only: gR_uniform)
    qed
    show "?IX \<bind> (\<lambda>xP. ?IS \<bind> (\<lambda>sP. ?IR \<bind> (\<lambda>rc. ?IST \<bind> (\<lambda>stc.
        return_spmf (HH \<rho>s (pubof sec) (?bl sec) xP sP (gR \<rho>s sec (fsh bs pp (xsl sec) xP) (fsh bs pp (sslots sec) sP) rc)
            (map (\<lambda>u. FK (?bl sec ! u) (stc ! u)) [0..<length bs]))))))
        = KK \<rho>s (pubof sec) (?bl sec)"
      unfolding KK_def by (simp only: inner)
  qed
  also have "\<dots> = ?R \<bind> (\<lambda>\<rho>s. map_spmf (\<lambda>s. (pubof s, ?bl s)) sgen \<bind> (\<lambda>yb. KK \<rho>s (fst yb) (snd yb)))"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = CAN"
    unfolding ps_split CAN_def by (simp add: pair_spmf_alt_def bind_spmf_assoc)
  finally show ?thesis .
qed

subsection \<open>The simulation, in the same coordinates\<close>

lemma recoord_d:
  fixes sl :: "('tb \<Rightarrow> gf3329) list"
  assumes "length sl = ls"
  shows "map_spmf (fsh bss F0d sl) (iid d (spmf_of_set UNIV)) = map_spmf (fsh bss pd sl) (iid d (spmf_of_set UNIV))"
proof -
  interpret fd: ppts bss F0d by unfold_locales (rule F0_facts(3))
  have dD: "distinct (bss @ pd)" by (rule slots_parties(2)[OF PD_facts(1,2)])
  show ?thesis using fd.fsh_recoord[OF dD, of sl] assms PD_facts(3) F0_facts(4) length_bss by simp
qed

definition KAC :: "'rho \<Rightarrow> bool list \<Rightarrow> ('tb \<Rightarrow> gf3329) list \<Rightarrow> 'ek \<times> ('m \<Rightarrow> gf3329) \<times> ('tb \<Rightarrow> gf3329) list" where
  "KAC \<rho> bits zs = (enc \<rho> (LT \<rho> (bvec bits)), Ls (bvec bits), snd (FK bits zs))"

lemma pkas_coords:
  "pkas = map_spmf (\<lambda>t. KAC (fst t) (fst (snd t)) (snd (snd t)))
            (pair_spmf rho_gen (pair_spmf (iid (length bl) coin_spmf) (iid d (spmf_of_set UNIV))))"
proof -
  have "pkas = rho_gen \<bind> (\<lambda>\<rho>. iid (length bl) coin_spmf \<bind> (\<lambda>bits.
      map_spmf (fsh bss pd (blk (Ls (bvec bits)))) (iid d (spmf_of_set UNIV)) \<bind> (\<lambda>cs.
        return_spmf (enc \<rho> (LT \<rho> (bvec bits)), Ls (bvec bits), map (\<lambda>j. pev cs (pts ! j)) [0..<n]))))"
    unfolding pkas_def by (simp only: recoord_d[OF ps_blk])
  then show ?thesis
    by (simp add: bind_map_spmf o_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc KAC_def FK_def)
qed

lemma pkas_iid:
  "iid (length bs) pkas = iid (length bs) rho_gen \<bind> (\<lambda>\<rho>s. iid (length bs) (iid (length bl) coin_spmf) \<bind> (\<lambda>bitsl.
      iid (length bs) (iid d (spmf_of_set UNIV)) \<bind> (\<lambda>zss.
        return_spmf (map (\<lambda>u. KAC (\<rho>s ! u) (bitsl ! u) (zss ! u)) [0..<length bs]))))"
proof -
  let ?KT = "\<lambda>t. KAC (fst t) (fst (snd t)) (snd (snd t))"
  let ?R = "iid (length bs) rho_gen"
  let ?B = "iid (length bs) (iid (length bl) coin_spmf)"
  let ?IST = "iid (length bs) (iid d (spmf_of_set (UNIV :: ('tb \<Rightarrow> gf3329) set)))"
  have "iid (length bs) pkas = map_spmf (map ?KT)
      (iid (length bs) (pair_spmf rho_gen (pair_spmf (iid (length bl) coin_spmf) (iid d (spmf_of_set UNIV)))))"
    by (simp only: pkas_coords iid_map)
  also have "\<dots> = map_spmf (map ?KT) (map_spmf (\<lambda>(as, xs). zip as xs) (pair_spmf ?R
      (map_spmf (\<lambda>(cs, vs). zip cs vs) (pair_spmf ?B ?IST))))"
    by (simp only: iid_unzip)
  also have "\<dots> = ?R \<bind> (\<lambda>\<rho>s. ?B \<bind> (\<lambda>bitsl. ?IST \<bind> (\<lambda>zss. return_spmf (map ?KT (zip \<rho>s (zip bitsl zss))))))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  also have "\<dots> = ?R \<bind> (\<lambda>\<rho>s. ?B \<bind> (\<lambda>bitsl. ?IST \<bind> (\<lambda>zss.
        return_spmf (map (\<lambda>u. KAC (\<rho>s ! u) (bitsl ! u) (zss ! u)) [0..<length bs]))))"
  proof (intro bind_spmf_cong refl)
    fix \<rho>s bitsl zss assume "\<rho>s \<in> set_spmf ?R" "bitsl \<in> set_spmf ?B" "zss \<in> set_spmf ?IST"
    then have l: "length \<rho>s = length bs" "length bitsl = length bs" "length zss = length bs"
      by (auto dest: set_iid_length)
    show "return_spmf (map ?KT (zip \<rho>s (zip bitsl zss)))
        = return_spmf (map (\<lambda>u. KAC (\<rho>s ! u) (bitsl ! u) (zss ! u)) [0..<length bs])"
      using map_zip3_nth[OF l, of ?KT] by simp
  qed
  finally show ?thesis .
qed

text \<open>The run's stored blocks as C sees them, and a fresh sharing of the ideal key's blocks moved
  onto them.\<close>

definition GK :: "('m \<Rightarrow> gf3329) \<Rightarrow> bool list \<Rightarrow> ('tb \<Rightarrow> gf3329) list \<Rightarrow> ('tb \<Rightarrow> gf3329) list
    \<Rightarrow> (nat \<Rightarrow> ('tb \<Rightarrow> gf3329) option) \<times> ('tb \<Rightarrow> gf3329) list" where
  "GK s' bits ws zs = (\<lambda>j. if j \<in> C then Some (pev (fsh bss pd (blk s') ws) (pts ! j)) else None,
      map (\<lambda>k. ptr bss pts (PD C) C (\<lambda>i. pev (fsh bss pd (blk s') ws) (pts ! i))
                 (\<lambda>i. pev (fsh bss pd (blk (Ls (bvec bits))) zs) (pts ! i)) k
                 (pev (fsh bss pd (blk (Ls (bvec bits))) zs) (pts ! k))) [0..<n])"

lemma GK_FK:
  "map_spmf (\<lambda>p. GK s' bits (fst p) (snd p)) (pair_spmf (iid d (spmf_of_set UNIV)) (iid d (spmf_of_set UNIV)))
   = map_spmf (FK bits) (iid d (spmf_of_set UNIV))"
proof -
  have a: "length (blk s) = length bss" for s by (simp add: ps_blk length_bss)
  have dD: "distinct (bss @ pd)" by (rule slots_parties(2)[OF PD_facts(1,2)])
  show ?thesis
    using packed_kept_static[OF dD PD_facts(1) PD_facts(4) a[of "Ls (bvec bits)"] a[of s'], where n=n]
    by (simp add: GK_def[abs_def] FK_def[abs_def] PD_facts(3) split_def)
qed

lemma ideal_point:
  fixes wss zss :: "('tb \<Rightarrow> gf3329) list list" and bitsl :: "bool list list" and x :: "('m \<Rightarrow> gf3329) list"
  assumes sec: "sec \<in> set_spmf sgen" and lx: "length xP = \<tau>" and lsP: "length sP = \<tau>" and lv: "length v = TT"
    and l\<rho>: "length \<rho>s = length bs"
  defines "X \<equiv> fsh bs pp (xsl sec) xP" and "S \<equiv> fsh bs pp (sslots sec) sP"
  defines "r \<equiv> (sec, X, S, pint pq v, map (\<lambda>u. fsh bss pd (blk (sslots sec ! u)) (wss ! u)) [0..<length bs])"
  defines "ks \<equiv> map (\<lambda>u. KAC (\<rho>s ! u) (bitsl ! u) (zss ! u)) [0..<length bs]"
  defines "mx \<equiv> map (\<lambda>i. if QQ C ! i \<in> C then v ! i else x ! i) [0..<TT]"
  shows "(map rho_of (map fst ks), pkview C r,
          Some (psopn C r (map fst ks) x,
                map (\<lambda>u. (fst (ks ! u), fst (snd (ks ! u)),
                     map (\<lambda>j. pctr C (pssh r u) (\<lambda>i. snd (snd (ks ! u)) ! i) j (snd (snd (ks ! u)) ! j)) [0..<n])) [0..<length bs]))
       = HH \<rho>s (pubof sec) bitsl xP sP mx
            (map (\<lambda>u. GK (sslots sec ! u) (bitsl ! u) (wss ! u) (zss ! u)) [0..<length bs])"
proof -
  let ?y = "pubof sec"
  have dq: "distinct pq" using slots_parties(1)[OF QQ_facts(1,2)] by simp
  have lq: "length pq = TT" by (simp add: QQ_facts(3))
  have lxs: "length (xsl sec) = length bs" by (rule ps_xsl[OF sec])
  have xC: "pev X (pts ! j) = xP ! posn (PP C) j" if "j \<in> C" for j unfolding X_def by (rule atP[OF lxs lx that])
  have sC: "pev S (pts ! j) = sP ! posn (PP C) j" if "j \<in> C" for j unfolding S_def by (rule atP[OF length_sslots lsP that])
  have qi: "pq ! i = pts ! (QQ C ! i)" if "i < TT" for i using that QQ_facts(3) by simp
  have rq: "pev (pint pq v) (pts ! (QQ C ! i)) = v ! i" if i: "i < TT" for i
  proof -
    have "map (pev (pint pq v)) pq ! i = v ! i" using pev_pint[OF dq, of v] lv lq by simp
    then show ?thesis using i lq qi[OF i] by simp
  qed
  have mxC: "mx ! i = v ! i" if "i < TT" "QQ C ! i \<in> C" for i using that by (simp add: mx_def)
  have mxN: "mx ! i = x ! i" if "i < TT" "QQ C ! i \<notin> C" for i using that by (simp add: mx_def)
  have rC: "pev (pint pq v) (pts ! j) = mx ! posn (QQ C) j" if j: "j \<in> C" for j
  proof -
    note p = pos_in[OF QQ_facts(1) QQ_facts(4) j]
    have i: "posn (QQ C) j < TT" using p(1) QQ_facts(3) by simp
    show ?thesis using rq[OF i] mxC[OF i] p(2) j by simp
  qed
  have eks: "map fst ks = map (\<lambda>u. enc (\<rho>s ! u) (LT (\<rho>s ! u) (bvec (bitsl ! u)))) [0..<length bs]"
    by (simp add: ks_def KAC_def)
  have pub: "map rho_of (map fst ks) = \<rho>s"
    unfolding eks by (rule nth_equalityI) (simp_all add: l\<rho> enc_rho)
  have that: "map that_of (map fst ks) = map (\<lambda>u. LT (\<rho>s ! u) (bvec (bitsl ! u))) [0..<length bs]"
    unfolding eks by (simp add: enc_that)
  text \<open>the view\<close>
  have stv: "pev (fsh bss pd (blk (sslots sec ! u)) (wss ! u)) (pts ! j)
      = the (fst (GK (sslots sec ! u) (bitsl ! u) (wss ! u) (zss ! u)) j)" if "j \<in> C" for u j
    using that by (simp add: GK_def)
  have view: "pkview C r = (?y, \<lambda>j. if j \<in> C then Some (xP ! posn (PP C) j, sP ! posn (PP C) j, mx ! posn (QQ C) j,
        map (\<lambda>u. the (fst (map (\<lambda>u. GK (sslots sec ! u) (bitsl ! u) (wss ! u) (zss ! u)) [0..<length bs] ! u) j)) [0..<length bs]) else None)"
    unfolding pkview_def r_def by (simp add: fun_eq_iff xC sC rC stv cong: map_cong)
  text \<open>the opening\<close>
  have vals: "map (\<lambda>i. if QQ C ! i \<in> C then tfn \<rho>s ?y X S (pint pq v) (pts ! (QQ C ! i)) else x ! i) [0..<TT]
      = map (\<lambda>i. if QQ C ! i \<in> C
                 then (\<lambda>m. mess \<rho>s ?y (pts ! (QQ C ! i)) (xP ! posn (PP C) (QQ C ! i)) (sP ! posn (PP C) (QQ C ! i)) m
                           + poly (zp bs) (pts ! (QQ C ! i)) * (mx ! i) m)
                 else mx ! i) [0..<TT]"
  proof (rule map_cong[OF refl])
    fix i assume "i \<in> set [0..<TT]"
    then have i: "i < TT" by simp
    show "(if QQ C ! i \<in> C then tfn \<rho>s ?y X S (pint pq v) (pts ! (QQ C ! i)) else x ! i)
        = (if QQ C ! i \<in> C
                 then (\<lambda>m. mess \<rho>s ?y (pts ! (QQ C ! i)) (xP ! posn (PP C) (QQ C ! i)) (sP ! posn (PP C) (QQ C ! i)) m
                           + poly (zp bs) (pts ! (QQ C ! i)) * (mx ! i) m)
                 else mx ! i)"
    proof (cases "QQ C ! i \<in> C")
      case True
      then show ?thesis by (simp add: tfn_def xC[OF True] sC[OF True] rq[OF i] mxC[OF i True])
    next
      case False
      then show ?thesis by (simp add: mxN[OF i False])
    qed
  qed
  have opn: "psopn C r (map fst ks) x = map (\<lambda>j. pev (fsh bs pq (map (\<lambda>u. LT (\<rho>s ! u) (bvec (bitsl ! u))) [0..<length bs])
       (map (\<lambda>i. if QQ C ! i \<in> C
                 then (\<lambda>m. mess \<rho>s ?y (pts ! (QQ C ! i)) (xP ! posn (PP C) (QQ C ! i)) (sP ! posn (PP C) (QQ C ! i)) m
                           + poly (zp bs) (pts ! (QQ C ! i)) * (mx ! i) m)
                 else mx ! i) [0..<TT])) (pts ! j)) [0..<n]"
    unfolding psopn_def r_def prod.case that pub by (simp only: vals)
  text \<open>the keys and the kept shares\<close>
  have kept: "map (\<lambda>j. pctr C (pssh r u) (\<lambda>i. snd (snd (ks ! u)) ! i) j (snd (snd (ks ! u)) ! j)) [0..<n]
      = snd (GK (sslots sec ! u) (bitsl ! u) (wss ! u) (zss ! u))" if u: "u < length bs" for u
  proof -
    let ?cz = "fsh bss pd (blk (Ls (bvec (bitsl ! u)))) (zss ! u)"
    let ?cw = "fsh bss pd (blk (sslots sec ! u)) (wss ! u)"
    have sh: "snd (snd (ks ! u)) = map (\<lambda>k. pev ?cz (pts ! k)) [0..<n]" using u by (simp add: ks_def KAC_def FK_def)
    have w: "pssh r u = (\<lambda>i. pev ?cw (pts ! i))" using u by (simp add: pssh_def[abs_def] r_def)
    have loc: "ptr bss pts (PD C) C (\<lambda>i. pev ?cw (pts ! i)) (\<lambda>i. map (\<lambda>k. pev ?cz (pts ! k)) [0..<n] ! i)
             = ptr bss pts (PD C) C (\<lambda>i. pev ?cw (pts ! i)) (\<lambda>i. pev ?cz (pts ! i))"
      by (rule ptr_local) (use C(1) in auto)
    show ?thesis unfolding sh w pctr_def loc GK_def by (simp cong: map_cong)
  qed
  have keys: "map (\<lambda>u. (fst (ks ! u), fst (snd (ks ! u)),
                     map (\<lambda>j. pctr C (pssh r u) (\<lambda>i. snd (snd (ks ! u)) ! i) j (snd (snd (ks ! u)) ! j)) [0..<n])) [0..<length bs]
      = map (\<lambda>u. (fst (key_of (\<rho>s ! u) (bitsl ! u)), snd (key_of (\<rho>s ! u) (bitsl ! u)),
           snd (map (\<lambda>u. GK (sslots sec ! u) (bitsl ! u) (wss ! u) (zss ! u)) [0..<length bs] ! u))) [0..<length bs]"
    by (rule map_cong[OF refl]) (simp add: kept, simp add: ks_def KAC_def key_of_def)
  show ?thesis unfolding HH_def by (simp only: pub view opn keys)
qed

lemma pmu_coords2:
  "pmu = sgen \<bind> (\<lambda>sec. iid \<tau> (spmf_of_set UNIV) \<bind> (\<lambda>xP. iid \<tau> (spmf_of_set UNIV) \<bind> (\<lambda>sP.
           iid TT (spmf_of_set UNIV) \<bind> (\<lambda>v. iid (length bs) (iid d (spmf_of_set UNIV)) \<bind> (\<lambda>stc.
             return_spmf (sec, fsh bs pp (xsl sec) xP, fsh bs pp (sslots sec) sP, pint pq v,
                          map (\<lambda>u. fsh bss pd (blk (sslots sec ! u)) (stc ! u)) [0..<length bs]))))))"
proof -
  have dq: "distinct pq" using slots_parties(1)[OF QQ_facts(1,2)] by simp
  have lq: "length pq = TT" by (simp add: QQ_facts(3))
  show ?thesis unfolding pmu_coords
    by (rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule bind_spmf_cong[OF refl], rule pint_bind[OF dq lq])
qed

lemma ideal_can:
  "map_spmf (\<lambda>w. (map rho_of (map fst (fst (snd w))), pkview C (fst w),
        Some (psopn C (fst w) (map fst (fst (snd w))) (snd (snd w)),
              map (\<lambda>u. (fst (fst (snd w) ! u), fst (snd (fst (snd w) ! u)),
                 map (\<lambda>j. pctr C (pssh (fst w) u) (\<lambda>i. snd (snd (fst (snd w) ! u)) ! i) j (snd (snd (fst (snd w) ! u)) ! j)) [0..<n])) [0..<length bs])))
     (pair_spmf pmu (pair_spmf (iid (length bs) pkas) (iid TT (spmf_of_set UNIV)))) = CAN"
proof -
  let ?R = "iid (length bs) rho_gen"
  let ?B = "iid (length bs) (iid (length bl) coin_spmf)"
  let ?IX = "iid \<tau> (spmf_of_set (UNIV :: ('row \<Rightarrow> gf3329) set))"
  let ?IS = "iid \<tau> (spmf_of_set (UNIV :: ('m \<Rightarrow> gf3329) set))"
  let ?IR = "iid TT (spmf_of_set (UNIV :: ('m \<Rightarrow> gf3329) set))"
  let ?I = "iid d (spmf_of_set (UNIV :: ('tb \<Rightarrow> gf3329) set))"
  let ?IST = "iid (length bs) ?I"
  let ?mx = "\<lambda>v x. map (\<lambda>i. if QQ C ! i \<in> C then v ! i else x ! i) [0..<TT]"
  let ?LG = "\<lambda>sec bitsl wss zss. map (\<lambda>u. GK (sslots sec ! u) (bitsl ! u) (wss ! u) (zss ! u)) [0..<length bs]"
  note c = bind_spmf_cong[OF refl]
  have lB: "lossless_spmf ?B" by (simp add: lossless_iid)
  have "map_spmf (\<lambda>w. (map rho_of (map fst (fst (snd w))), pkview C (fst w),
        Some (psopn C (fst w) (map fst (fst (snd w))) (snd (snd w)),
              map (\<lambda>u. (fst (fst (snd w) ! u), fst (snd (fst (snd w) ! u)),
                 map (\<lambda>j. pctr C (pssh (fst w) u) (\<lambda>i. snd (snd (fst (snd w) ! u)) ! i) j (snd (snd (fst (snd w) ! u)) ! j)) [0..<n])) [0..<length bs])))
     (pair_spmf pmu (pair_spmf (iid (length bs) pkas) ?IR))
    = sgen \<bind> (\<lambda>sec. ?IX \<bind> (\<lambda>xP. ?IS \<bind> (\<lambda>sP. ?IR \<bind> (\<lambda>v. ?IST \<bind> (\<lambda>wss. ?R \<bind> (\<lambda>\<rho>s. ?B \<bind> (\<lambda>bitsl. ?IST \<bind> (\<lambda>zss. ?IR \<bind> (\<lambda>x.
        return_spmf (let r = (sec, fsh bs pp (xsl sec) xP, fsh bs pp (sslots sec) sP, pint pq v,
                               map (\<lambda>u. fsh bss pd (blk (sslots sec ! u)) (wss ! u)) [0..<length bs]);
                         ks = map (\<lambda>u. KAC (\<rho>s ! u) (bitsl ! u) (zss ! u)) [0..<length bs]
          in (map rho_of (map fst ks), pkview C r,
              Some (psopn C r (map fst ks) x,
                map (\<lambda>u. (fst (ks ! u), fst (snd (ks ! u)),
                     map (\<lambda>j. pctr C (pssh r u) (\<lambda>i. snd (snd (ks ! u)) ! i) j (snd (snd (ks ! u)) ! j)) [0..<n])) [0..<length bs]))))))))))))"
    by (simp add: pmu_coords2 pkas_iid pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc Let_def)
  also have "\<dots> = sgen \<bind> (\<lambda>sec. ?IX \<bind> (\<lambda>xP. ?IS \<bind> (\<lambda>sP. ?IR \<bind> (\<lambda>v. ?IST \<bind> (\<lambda>wss. ?R \<bind> (\<lambda>\<rho>s. ?B \<bind> (\<lambda>bitsl. ?IST \<bind> (\<lambda>zss. ?IR \<bind> (\<lambda>x.
        return_spmf (HH \<rho>s (pubof sec) bitsl xP sP (?mx v x) (?LG sec bitsl wss zss)))))))))))"
  proof (intro bind_spmf_cong refl)
    fix sec xP sP v wss \<rho>s bitsl zss x
    assume sec: "sec \<in> set_spmf sgen" and "xP \<in> set_spmf ?IX" "sP \<in> set_spmf ?IS" "v \<in> set_spmf ?IR" "\<rho>s \<in> set_spmf ?R"
    then have l: "length xP = \<tau>" "length sP = \<tau>" "length v = TT" "length \<rho>s = length bs" by (auto dest: set_iid_length)
    show "return_spmf (let r = (sec, fsh bs pp (xsl sec) xP, fsh bs pp (sslots sec) sP, pint pq v,
                               map (\<lambda>u. fsh bss pd (blk (sslots sec ! u)) (wss ! u)) [0..<length bs]);
                         ks = map (\<lambda>u. KAC (\<rho>s ! u) (bitsl ! u) (zss ! u)) [0..<length bs]
          in (map rho_of (map fst ks), pkview C r,
              Some (psopn C r (map fst ks) x,
                map (\<lambda>u. (fst (ks ! u), fst (snd (ks ! u)),
                     map (\<lambda>j. pctr C (pssh r u) (\<lambda>i. snd (snd (ks ! u)) ! i) j (snd (snd (ks ! u)) ! j)) [0..<n])) [0..<length bs])))
        = return_spmf (HH \<rho>s (pubof sec) bitsl xP sP (?mx v x) (?LG sec bitsl wss zss))"
      unfolding Let_def using ideal_point[OF sec l, where bitsl = bitsl and zss = zss and wss = wss and x = x] by simp
  qed
  also have "\<dots> = ?R \<bind> (\<lambda>\<rho>s. sgen \<bind> (\<lambda>sec. ?B \<bind> (\<lambda>bitsl. ?IX \<bind> (\<lambda>xP. ?IS \<bind> (\<lambda>sP. ?IR \<bind> (\<lambda>v. ?IR \<bind> (\<lambda>x. ?IST \<bind> (\<lambda>wss. ?IST \<bind> (\<lambda>zss.
        return_spmf (HH \<rho>s (pubof sec) bitsl xP sP (?mx v x) (?LG sec bitsl wss zss)))))))))))"
    by (rule nine_shuffle)
  also have "\<dots> = ?R \<bind> (\<lambda>\<rho>s. sgen \<bind> (\<lambda>sec. ?B \<bind> (\<lambda>bitsl. KK \<rho>s (pubof sec) bitsl)))"
  proof (rule c, rule c, rule c)
    fix \<rho>s sec bitsl
    have mixU: "map_spmf (\<lambda>(v, x). ?mx v x) (pair_spmf ?IR ?IR) = ?IR"
      by (rule mix_uniform) simp
    have LGU: "map_spmf (\<lambda>(wss, zss). ?LG sec bitsl wss zss) (pair_spmf ?IST ?IST) = LD bitsl"
    proof -
      have "map_spmf (\<lambda>(wss, zss). ?LG sec bitsl wss zss) (pair_spmf ?IST ?IST)
          = map_spmf (\<lambda>ps. ?LG sec bitsl (map fst ps) (map snd ps)) (iid (length bs) (pair_spmf ?I ?I))"
        by (simp only: iid_pair[symmetric]) (simp add: spmf.map_comp o_def split_def)
      also have "\<dots> = map_spmf (\<lambda>ps. map (\<lambda>u. GK (sslots sec ! u) (bitsl ! u) (fst (ps ! u)) (snd (ps ! u))) [0..<length bs])
                         (iid (length bs) (pair_spmf ?I ?I))"
      proof (rule map_spmf_cong[OF refl])
        fix ps assume "ps \<in> set_spmf (iid (length bs) (pair_spmf ?I ?I))"
        then have "length ps = length bs" by (rule set_iid_length)
        then show "?LG sec bitsl (map fst ps) (map snd ps)
            = map (\<lambda>u. GK (sslots sec ! u) (bitsl ! u) (fst (ps ! u)) (snd (ps ! u))) [0..<length bs]" by simp
      qed
      also have "\<dots> = map_spmf (\<lambda>vss. map (\<lambda>u. FK (bitsl ! u) (vss ! u)) [0..<length bs]) ?IST"
        by (rule iid_map_pos) (rule GK_FK)
      finally show ?thesis by (simp only: LD_def)
    qed
    have comb: "?IR \<bind> (\<lambda>v. ?IR \<bind> (\<lambda>x. ?IST \<bind> (\<lambda>wss. ?IST \<bind> (\<lambda>zss.
          return_spmf (HH \<rho>s (pubof sec) bitsl xP sP (?mx v x) (?LG sec bitsl wss zss))))))
        = ?IR \<bind> (\<lambda>vm. LD bitsl \<bind> (\<lambda>L. return_spmf (HH \<rho>s (pubof sec) bitsl xP sP vm L)))" for xP sP
    proof -
      have "?IR \<bind> (\<lambda>v. ?IR \<bind> (\<lambda>x. ?IST \<bind> (\<lambda>wss. ?IST \<bind> (\<lambda>zss.
          return_spmf (HH \<rho>s (pubof sec) bitsl xP sP (?mx v x) (?LG sec bitsl wss zss))))))
        = map_spmf (\<lambda>(v, x). ?mx v x) (pair_spmf ?IR ?IR) \<bind> (\<lambda>vm.
            map_spmf (\<lambda>(wss, zss). ?LG sec bitsl wss zss) (pair_spmf ?IST ?IST) \<bind> (\<lambda>L.
              return_spmf (HH \<rho>s (pubof sec) bitsl xP sP vm L)))"
        by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def cong: if_cong)
      then show ?thesis by (simp only: mixU LGU)
    qed
    show "?IX \<bind> (\<lambda>xP. ?IS \<bind> (\<lambda>sP. ?IR \<bind> (\<lambda>v. ?IR \<bind> (\<lambda>x. ?IST \<bind> (\<lambda>wss. ?IST \<bind> (\<lambda>zss.
        return_spmf (HH \<rho>s (pubof sec) bitsl xP sP (?mx v x) (?LG sec bitsl wss zss))))))))
        = KK \<rho>s (pubof sec) bitsl"
      unfolding KK_def by (simp only: comb)
  qed
  also have "\<dots> = ?R \<bind> (\<lambda>\<rho>s. map_spmf pubof sgen \<bind> (\<lambda>y. ?B \<bind> (\<lambda>bitsl. KK \<rho>s y bitsl)))"
    by (simp add: bind_map_spmf o_def)
  also have "map_spmf pubof sgen = ygen"
  proof -
    have "map_spmf fst (map_spmf (\<lambda>s. (pubof s, map (bitsof s) [0..<length bs])) sgen) = map_spmf fst (pair_spmf ygen ?B)"
      by (simp only: ps_split)
    then show ?thesis using lB by (simp add: spmf.map_comp o_def lossless_weight_spmfD)
  qed
  finally show ?thesis by (simp add: CAN_def)
qed

end

text \<open>
  The fact the simulation needs. For every set C of at most d parties: the seeds, the view of C
  before the opening, the opening, the l keys and every party's stored blocks of each key are
  jointly distributed as: the seeds of l independent ideal keys, the view of C in an
  independent run of the session, an opening computed from that run's view of C, the ideal public
  keys and fresh uniform values, the ideal keys, and for each key the ideal sharing of its blocks
  moved onto the blocks C holds in the run.
\<close>

theorem packed_static:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
  shows "map_spmf (\<lambda>z. (fst z, pkview C (snd z), Some (popn (fst z) (snd z),
            map (\<lambda>u. (fst (pkp (fst z) (snd z) u), snd (pkp (fst z) (snd z) u), map (pssh (snd z) u) [0..<n])) [0..<length bs])))
           (pair_spmf (iid (length bs) rho_gen) pmu)
       = map_spmf (\<lambda>w. (map rho_of (map fst (fst (snd w))), pkview C (fst w),
            Some (psopn C (fst w) (map fst (fst (snd w))) (snd (snd w)),
              map (\<lambda>u. (fst (fst (snd w) ! u), fst (snd (fst (snd w) ! u)),
                 map (\<lambda>j. pctr C (pssh (fst w) u) (\<lambda>i. snd (snd (fst (snd w) ! u)) ! i) j (snd (snd (fst (snd w) ! u)) ! j)) [0..<n])) [0..<length bs])))
           (pair_spmf pmu (pair_spmf (iid (length bs) pkas) (iid TT (spmf_of_set UNIV))))"
  unfolding real_can[OF C] ideal_can[OF C] ..

lemma pkview_res: "C \<subseteq> C' \<Longrightarrow> pkview C r = pkres C (pkview C' r)"
  by (cases r) (auto simp add: pkview_def pkres_def fun_eq_iff)

lemma pctr_local: "(\<And>j. j \<in> C \<Longrightarrow> g j = g' j) \<Longrightarrow> pctr C w g = pctr C w g'"
  unfolding pctr_def[abs_def] by (simp add: ptr_local[of C g g'])

end

end
