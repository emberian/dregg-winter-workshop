theory TSKE_Verify
  imports TSKE_DKG
begin

text \<open>
  Release-share verification (L12 route F as built in pqtr-tske: dkg.rs phases 5 to 8,
  release.rs \<open>verify_share\<close>) and the evidence types of bft.rs.

  At generation a validator commits to a leaf H(slot, seat, share, mask). Then a challenge
  \<open>\<rho>\<close> is drawn, and the dealers' fingerprint polynomials fix, for every seat, the value
  \<open>\<psi> = <\<rho>, share> + mask\<close> of the true share and mask. A released share \<open>\<sigma>\<close> is accepted when
  the leaf of \<open>\<sigma>\<close> with the mask \<open>\<psi> - <\<rho>, \<sigma>>\<close> is the committed one.

  The code commits to all slots of a pool under one Merkle root; here the commitment is the
  leaf hash itself. Binding of that Merkle tree (pqtr-core) is \<open>merkle_binding\<close> in the
  construction A session, not composed here.
\<close>

section \<open>A nonzero linear form of a uniform challenge is uniform\<close>

lemma transitive_invariant_uniform:
  fixes p :: "'g::finite spmf" and act :: "'c \<Rightarrow> 'g \<Rightarrow> 'g"
  assumes ll: "lossless_spmf p"
    and inj: "\<And>c. inj (act c)"
    and trans: "\<And>x y. \<exists>c. act c x = y"
    and inv: "\<And>c. map_spmf (act c) p = p"
  shows "p = spmf_of_set UNIV"
proof (rule spmf_eqI)
  fix x
  have eq: "spmf p y = spmf p x" for y
  proof -
    obtain c where c: "act c x = y" using trans by blast
    have "spmf (map_spmf (act c) p) (act c x) = spmf p x" by (rule spmf_map_inj') (rule inj)
    then show ?thesis by (simp add: inv c)
  qed
  have "real CARD('g) * spmf p x = (\<Sum>y\<in>(UNIV :: 'g set). spmf p x)" by simp
  also have "\<dots> = (\<Sum>y\<in>(UNIV :: 'g set). spmf p y)" by (rule sum.cong[OF refl]) (rule eq[symmetric])
  also have "\<dots> = measure (measure_spmf p) UNIV"
    unfolding spmf_conv_measure_spmf
    by (rule measure_spmf.finite_measure_eq_sum_singleton[symmetric]) simp_all
  also have "\<dots> = 1" using ll by (simp add: lossless_spmf_def weight_spmf_def)
  finally have c: "real CARD('g) * spmf p x = 1" .
  then show "spmf p x = spmf (spmf_of_set UNIV) x" by (simp add: spmf_of_set field_simps)
qed

lemma linear_form_uniform:
  fixes \<delta> :: "'m::finite \<Rightarrow> 'f::{field,finite}"
  assumes nz: "\<delta> m0 \<noteq> 0"
  shows "map_spmf (\<lambda>\<rho> :: 'k::finite \<Rightarrow> 'm \<Rightarrow> 'f. (\<lambda>a. dot (\<rho> a) \<delta>)) (spmf_of_set UNIV) = spmf_of_set UNIV"
    (is "map_spmf ?G _ = _")
proof (rule transitive_invariant_uniform[where act="\<lambda>c g. (\<lambda>a. g a + c a)"])
  show "lossless_spmf (map_spmf ?G (spmf_of_set UNIV))" by simp
  show "inj (\<lambda>g :: 'k \<Rightarrow> 'f. (\<lambda>a. g a + c a))" for c :: "'k \<Rightarrow> 'f"
    by (rule injI) (simp add: fun_eq_iff)
  show "\<exists>c :: 'k \<Rightarrow> 'f. (\<lambda>a. x a + c a) = y" for x y :: "'k \<Rightarrow> 'f"
    by (rule exI[of _ "\<lambda>a. y a - x a"]) simp
  fix c :: "'k \<Rightarrow> 'f"
  define T where "T = (\<lambda>\<rho> :: 'k \<Rightarrow> 'm \<Rightarrow> 'f. (\<lambda>a. (\<rho> a)(m0 := \<rho> a m0 + c a / \<delta> m0)))"
  define T' where "T' = (\<lambda>\<rho> :: 'k \<Rightarrow> 'm \<Rightarrow> 'f. (\<lambda>a. (\<rho> a)(m0 := \<rho> a m0 - c a / \<delta> m0)))"
  have TT: "T' (T \<rho>) = \<rho>" for \<rho> by (auto simp add: T_def T'_def fun_eq_iff)
  have injT: "inj T" by (rule inj_on_inverseI[where g=T']) (simp add: TT)
  have "surj T" using injT by (simp add: finite_UNIV_inj_surj)
  then have mT: "map_spmf T (spmf_of_set UNIV) = spmf_of_set UNIV"
    using injT by (simp add: map_spmf_of_set_inj_on)
  have sh: "?G (T \<rho>) = (\<lambda>a. ?G \<rho> a + c a)" for \<rho>
    using nz by (simp add: T_def dot_upd)
  have "map_spmf (\<lambda>g. (\<lambda>a. g a + c a)) (map_spmf ?G (spmf_of_set UNIV))
      = map_spmf ?G (map_spmf T (spmf_of_set UNIV))"
    by (simp add: spmf.map_comp o_def sh)
  then show "map_spmf (\<lambda>g. (\<lambda>a. g a + c a)) (map_spmf ?G (spmf_of_set UNIV)) = map_spmf ?G (spmf_of_set UNIV)"
    by (simp only: mT)
qed

section \<open>The fingerprint\<close>

definition fpr :: "('k \<Rightarrow> 'm::finite \<Rightarrow> 'f::comm_ring_1) \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f)" where
  "fpr \<rho> \<sigma> \<mu> = (\<lambda>a. dot (\<rho> a) \<sigma> + \<mu> a)"

text \<open>A pair (share, mask) fixed before the challenge whose share is not the true one has the
  true fingerprint with probability exactly one over the number of fingerprint values
  (\<open>q^8\<close> in the code: eight rows over the field).\<close>

theorem fingerprint_coincidence:
  fixes \<sigma> \<sigma>' :: "'m::finite \<Rightarrow> 'f::{field,finite}" and \<mu> \<mu>' :: "'k::finite \<Rightarrow> 'f"
  assumes ne: "\<sigma>' \<noteq> \<sigma>"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'm \<Rightarrow> 'f) set))) {\<rho>. fpr \<rho> \<sigma>' \<mu>' = fpr \<rho> \<sigma> \<mu>}
       = 1 / real CARD('k \<Rightarrow> 'f)"
proof -
  obtain m0 where m0: "\<sigma>' m0 \<noteq> \<sigma> m0" using ne by (auto simp add: fun_eq_iff)
  define \<delta> where "\<delta> = (\<lambda>m. \<sigma>' m - \<sigma> m)"
  have nz: "\<delta> m0 \<noteq> 0" using m0 by (simp add: \<delta>_def)
  have d: "dot w \<delta> = dot w \<sigma>' - dot w \<sigma>" for w unfolding \<delta>_def by (rule dot_diff)
  have p: "(u + x = v + y) \<longleftrightarrow> (u - v = y - x)" for u v x y :: 'f by (auto simp add: algebra_simps)
  have ev: "{\<rho> :: 'k \<Rightarrow> 'm \<Rightarrow> 'f. fpr \<rho> \<sigma>' \<mu>' = fpr \<rho> \<sigma> \<mu>} = (\<lambda>\<rho>. (\<lambda>a. dot (\<rho> a) \<delta>)) -` {\<lambda>a. \<mu> a - \<mu>' a}"
    by (auto simp add: fpr_def fun_eq_iff d p)
  have "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'm \<Rightarrow> 'f) set))) ((\<lambda>\<rho>. (\<lambda>a. dot (\<rho> a) \<delta>)) -` {\<lambda>a. \<mu> a - \<mu>' a})
      = spmf (map_spmf (\<lambda>\<rho> :: 'k \<Rightarrow> 'm \<Rightarrow> 'f. (\<lambda>a. dot (\<rho> a) \<delta>)) (spmf_of_set UNIV)) (\<lambda>a. \<mu> a - \<mu>' a)"
    by (simp add: spmf_conv_measure_spmf measure_map_spmf)
  also have "\<dots> = spmf (spmf_of_set UNIV) (\<lambda>a. \<mu> a - \<mu>' a)" by (simp only: linear_form_uniform[OF nz])
  also have "\<dots> = 1 / real CARD('k \<Rightarrow> 'f)" by (simp add: spmf_of_set)
  finally show ?thesis by (simp only: ev)
qed

lemma card_fingerprints: "CARD('k::finite \<Rightarrow> 'f::finite) = CARD('f) ^ CARD('k)"
  by (simp add: card_fun)

section \<open>What is hashed and signed\<close>

text \<open>A slot is a height and an outcome; \<open>None\<close> is the slot released whatever is decided at
  that height. The code hashes leaves, releases and blocks under distinct prefixes, so one
  function on a tagged preimage is an injective reading of the byte strings.\<close>

datatype ('o, 'd) block = Block (b_height: nat) (b_parent: 'd) (b_outcome: 'o) (b_carried: "'d list")

datatype ('o, 'sh, 'd) release =
  Release (r_slot: "nat \<times> 'o option") (r_seat: nat) (r_block: 'd) (r_cert: 'd) (r_share: 'sh)

datatype ('o, 'sh, 'mk, 'd) pre =
    PLeaf "nat \<times> 'o option" nat 'sh 'mk
  | PRelease "('o, 'sh, 'd) release"
  | PBlock "('o, 'd) block"

definition realises :: "('o, 'd) block \<Rightarrow> nat \<times> 'o option \<Rightarrow> bool" where
  "realises B sl \<longleftrightarrow> fst sl = b_height B \<and> (snd sl = None \<or> snd sl = Some (b_outcome B))"

text \<open>The digests a preimage contains.\<close>

primrec refs :: "('o, 'sh, 'mk, 'd) pre \<Rightarrow> 'd set" where
  "refs (PLeaf sl j \<sigma> \<mu>) = {}"
| "refs (PRelease r) = {r_block r, r_cert r}"
| "refs (PBlock B) = insert (b_parent B) (set (b_carried B))"

section \<open>Verification of a released share\<close>

locale route_f =
  fixes H :: "('o, 'm::finite \<Rightarrow> 'f::{field,finite}, 'k::finite \<Rightarrow> 'f, 'd) pre \<Rightarrow> 'd"
begin

definition mask_of :: "('k \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f)" where
  "mask_of \<rho> \<psi> \<sigma> = (\<lambda>a. \<psi> a - dot (\<rho> a) \<sigma>)"

definition share_ok :: "'d \<Rightarrow> ('k \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> ('k \<Rightarrow> 'f) \<Rightarrow> nat \<times> 'o option \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> bool" where
  "share_ok c \<rho> \<psi> sl j \<sigma> \<longleftrightarrow> H (PLeaf sl j \<sigma> (mask_of \<rho> \<psi> \<sigma>)) = c"

definition collides :: "('o, 'm \<Rightarrow> 'f, 'k \<Rightarrow> 'f, 'd) pre \<Rightarrow> ('o, 'm \<Rightarrow> 'f, 'k \<Rightarrow> 'f, 'd) pre \<Rightarrow> bool" where
  "collides x y \<longleftrightarrow> x \<noteq> y \<and> H x = H y"

lemma mask_of_fpr: "mask_of \<rho> (fpr \<rho> \<sigma> \<mu>) \<sigma> = \<mu>"
  by (simp add: mask_of_def fpr_def)

text \<open>The true share of a validator that committed to it is accepted.\<close>

lemma share_ok_complete: "share_ok (H (PLeaf sl j \<sigma> \<mu>)) \<rho> (fpr \<rho> \<sigma> \<mu>) sl j \<sigma>"
  by (simp add: share_ok_def mask_of_fpr)

text \<open>An accepted share is the committed one with the committed mask, or the two leaves
  collide.\<close>

lemma share_ok_binding:
  assumes "share_ok (H (PLeaf sl j \<sigma>c \<mu>c)) \<rho> \<psi> sl j \<sigma>'"
  shows "(\<sigma>' = \<sigma>c \<and> mask_of \<rho> \<psi> \<sigma>' = \<mu>c) \<or> collides (PLeaf sl j \<sigma>' (mask_of \<rho> \<psi> \<sigma>')) (PLeaf sl j \<sigma>c \<mu>c)"
  using assms by (auto simp add: share_ok_def collides_def)

text \<open>
  A wrong share is detected. The validator's commitment is the leaf of some pair (\<open>\<sigma>c\<close>, \<open>\<mu>c\<close>),
  chosen before the challenge and otherwise arbitrary. The true share and mask are \<open>\<sigma>\<close>, \<open>\<mu>\<close>.
  Over the challenge, the probability that some share other than \<open>\<sigma>\<close> (chosen after seeing the
  challenge) is accepted, without that share's leaf colliding with the committed leaf, is at
  most one over the number of fingerprint values.
\<close>

theorem wrong_share_detected:
  fixes \<sigma> \<sigma>c :: "'m \<Rightarrow> 'f" and \<mu> \<mu>c :: "'k \<Rightarrow> 'f"
  shows "measure (measure_spmf (spmf_of_set (UNIV :: ('k \<Rightarrow> 'm \<Rightarrow> 'f) set)))
      {\<rho>. \<exists>\<sigma>'. \<sigma>' \<noteq> \<sigma> \<and> share_ok (H (PLeaf sl j \<sigma>c \<mu>c)) \<rho> (fpr \<rho> \<sigma> \<mu>) sl j \<sigma>'
            \<and> \<not> collides (PLeaf sl j \<sigma>' (mask_of \<rho> (fpr \<rho> \<sigma> \<mu>) \<sigma>')) (PLeaf sl j \<sigma>c \<mu>c)}
     \<le> 1 / real CARD('k \<Rightarrow> 'f)"
    (is "measure ?M ?E \<le> _")
proof (cases "\<sigma>c = \<sigma>")
  case True
  have "?E = {}" using True by (auto simp add: share_ok_def collides_def)
  then show ?thesis by simp
next
  case False
  have sub: "?E \<subseteq> {\<rho>. fpr \<rho> \<sigma>c \<mu>c = fpr \<rho> \<sigma> \<mu>}"
  proof
    fix \<rho> assume "\<rho> \<in> ?E"
    then obtain \<sigma>' where a: "share_ok (H (PLeaf sl j \<sigma>c \<mu>c)) \<rho> (fpr \<rho> \<sigma> \<mu>) sl j \<sigma>'"
      "\<not> collides (PLeaf sl j \<sigma>' (mask_of \<rho> (fpr \<rho> \<sigma> \<mu>) \<sigma>')) (PLeaf sl j \<sigma>c \<mu>c)" by blast
    then have s: "\<sigma>' = \<sigma>c" and mm: "\<mu>c = mask_of \<rho> (fpr \<rho> \<sigma> \<mu>) \<sigma>c"
      by (auto simp add: share_ok_def collides_def)
    have "fpr \<rho> \<sigma>c \<mu>c = fpr \<rho> \<sigma> \<mu>" by (subst mm) (simp add: mask_of_def fpr_def)
    then show "\<rho> \<in> {\<rho>. fpr \<rho> \<sigma>c \<mu>c = fpr \<rho> \<sigma> \<mu>}" by simp
  qed
  have "measure ?M ?E \<le> measure ?M {\<rho>. fpr \<rho> \<sigma>c \<mu>c = fpr \<rho> \<sigma> \<mu>}"
    by (rule measure_spmf.finite_measure_mono[OF sub]) simp
  then show ?thesis using fingerprint_coincidence[OF False, of \<mu>c \<mu>] by simp
qed

end

section \<open>Evidence\<close>

text \<open>
  bft.rs \<open>Evidence::verify\<close>, for the three kinds that concern release:
    \<^item> \<open>BadRelease\<close>: a signed release whose share fails verification;
    \<^item> \<open>LosingRelease\<close>: a signed release for a slot of the height of a decided block, that names
      another block than the decided one or whose outcome the decided block does not realise;
    \<^item> \<open>EarlyRelease\<close>: a signed release whose digest is carried by a decided block at or below
      the slot's height.
  A certificate is abstract: \<open>cert_ok\<close> stands for a quorum of valid precommit signatures for
  (\<open>cert_height\<close>, \<open>cert_block\<close>). \<open>sig_ok j d sg\<close>: sg verifies as seat j's signature on digest d.
  \<open>commit\<close>, \<open>rho\<close> and \<open>psi\<close> are the public data of a pool after generation. Chain and pool
  identifiers are left out: one chain, one pool.
\<close>

datatype ('o, 'sh, 'd, 'sg, 'ct) evidence =
    BadRelease "('o, 'sh, 'd) release" 'sg
  | LosingRelease "('o, 'sh, 'd) release" 'sg "('o, 'd) block" 'ct
  | EarlyRelease "('o, 'sh, 'd) release" 'sg "('o, 'd) block" 'ct

locale tske_evidence = route_f H
  for H :: "('o, 'm::finite \<Rightarrow> 'f::{field,finite}, 'k::finite \<Rightarrow> 'f, 'd) pre \<Rightarrow> 'd" +
  fixes sig_ok :: "nat \<Rightarrow> 'd \<Rightarrow> 'sg \<Rightarrow> bool"
    and cert_ok :: "'ct \<Rightarrow> bool"
    and cert_height :: "'ct \<Rightarrow> nat"
    and cert_block :: "'ct \<Rightarrow> 'd"
    and commit :: "nat \<Rightarrow> nat \<times> 'o option \<Rightarrow> 'd"
    and rho :: "nat \<times> 'o option \<Rightarrow> 'k \<Rightarrow> 'm \<Rightarrow> 'f"
    and psi :: "nat \<times> 'o option \<Rightarrow> nat \<Rightarrow> 'k \<Rightarrow> 'f"
begin

definition decides :: "'ct \<Rightarrow> ('o, 'd) block \<Rightarrow> bool" where
  "decides c B \<longleftrightarrow> cert_ok c \<and> cert_height c = b_height B \<and> cert_block c = H (PBlock B)"

definition signed_release :: "('o, 'm \<Rightarrow> 'f, 'd) release \<Rightarrow> 'sg \<Rightarrow> bool" where
  "signed_release r sg \<longleftrightarrow> sig_ok (r_seat r) (H (PRelease r)) sg"

definition release_valid :: "('o, 'm \<Rightarrow> 'f, 'd) release \<Rightarrow> bool" where
  "release_valid r \<longleftrightarrow> share_ok (commit (r_seat r) (r_slot r)) (rho (r_slot r))
     (psi (r_slot r) (r_seat r)) (r_slot r) (r_seat r) (r_share r)"

text \<open>The seat an item of evidence convicts, if it verifies.\<close>

primrec names :: "('o, 'm \<Rightarrow> 'f, 'd, 'sg, 'ct) evidence \<Rightarrow> nat option" where
  "names (BadRelease r sg) = (if signed_release r sg \<and> \<not> release_valid r then Some (r_seat r) else None)"
| "names (LosingRelease r sg B c) =
     (if signed_release r sg \<and> decides c B \<and> b_height B = fst (r_slot r)
         \<and> (r_block r \<noteq> cert_block c \<or> \<not> (snd (r_slot r) = None \<or> snd (r_slot r) = Some (b_outcome B)))
      then Some (r_seat r) else None)"
| "names (EarlyRelease r sg B c) =
     (if signed_release r sg \<and> decides c B \<and> b_height B \<le> fst (r_slot r) \<and> H (PRelease r) \<in> set (b_carried B)
      then Some (r_seat r) else None)"

text \<open>Two distinct preimages in X with one hash; and a cycle of hash references inside X.\<close>

definition collision_in :: "('o, 'm \<Rightarrow> 'f, 'k \<Rightarrow> 'f, 'd) pre set \<Rightarrow> bool" where
  "collision_in X \<longleftrightarrow> (\<exists>x\<in>X. \<exists>y\<in>X. collides x y)"

definition ref_rel :: "('o, 'm \<Rightarrow> 'f, 'k \<Rightarrow> 'f, 'd) pre set
    \<Rightarrow> (('o, 'm \<Rightarrow> 'f, 'k \<Rightarrow> 'f, 'd) pre \<times> ('o, 'm \<Rightarrow> 'f, 'k \<Rightarrow> 'f, 'd) pre) set" where
  "ref_rel X = {(x, y). x \<in> X \<and> y \<in> X \<and> H y \<in> refs x}"

definition cycle_in :: "('o, 'm \<Rightarrow> 'f, 'k \<Rightarrow> 'f, 'd) pre set \<Rightarrow> bool" where
  "cycle_in X \<longleftrightarrow> (\<exists>x. (x, x) \<in> (ref_rel X)\<^sup>+)"

lemma collision_in_mono: "collision_in X \<Longrightarrow> X \<subseteq> Y \<Longrightarrow> collision_in Y"
  unfolding collision_in_def by blast

end

section \<open>An honest validator is never convicted\<close>

text \<open>
  What an honest validator j does, as far as evidence can see it.
    \<^item> \<open>msgs\<close>: everything j has signed, as preimages. A release among them is for j's own seat,
      carries j's true share of the slot, and names a block that j has decided and that realises
      the slot (bft.rs \<open>Node::decide\<close>: shares leave only there).
    \<^item> j's share commitment is the leaf of its true share and mask, and the public fingerprint
      value at j's seat is that of its true share and mask. j checks its point of every dealer's
      fingerprint polynomial in phase 7 and has a dealer rebuilt otherwise, so this holds when
      generation ends.
    \<^item> \<open>decs\<close>: the blocks j has decided. j holds a certificate for each (\<open>cert_of\<close>), and a decided
      block above height 0 has its parent among them.

  Each theorem says: if verified evidence names j, then one of the following, each exhibited
  from the evidence and j's own records, has happened.
    \<^item> \<open>forgery\<close>: the evidence holds a valid signature of j on a digest j never signed.
    \<^item> \<open>collision_in\<close>: two distinct preimages among the evidence and j's records have one hash.
    \<^item> \<open>fork\<close>: the evidence's certificate and one of j's certificates are both valid, for one
      height and different blocks.
    \<^item> \<open>cycle_in\<close>: a cycle of hash references (a block that carries the digest of a release that
      names that block or a descendant of it).
\<close>

locale honest_validator =
  tske_evidence H sig_ok cert_ok cert_height cert_block commit rho psi
  for H :: "('o, 'm::finite \<Rightarrow> 'f::{field,finite}, 'k::finite \<Rightarrow> 'f, 'd) pre \<Rightarrow> 'd"
    and sig_ok :: "nat \<Rightarrow> 'd \<Rightarrow> 'sg \<Rightarrow> bool"
    and cert_ok :: "'ct \<Rightarrow> bool"
    and cert_height :: "'ct \<Rightarrow> nat"
    and cert_block :: "'ct \<Rightarrow> 'd"
    and commit :: "nat \<Rightarrow> nat \<times> 'o option \<Rightarrow> 'd"
    and rho :: "nat \<times> 'o option \<Rightarrow> 'k \<Rightarrow> 'm \<Rightarrow> 'f"
    and psi :: "nat \<times> 'o option \<Rightarrow> nat \<Rightarrow> 'k \<Rightarrow> 'f" +
  fixes j :: nat
    and msgs :: "('o, 'm \<Rightarrow> 'f, 'k \<Rightarrow> 'f, 'd) pre set"
    and decs :: "('o, 'd) block set"
    and cert_of :: "('o, 'd) block \<Rightarrow> 'ct"
    and sh :: "nat \<times> 'o option \<Rightarrow> ('m \<Rightarrow> 'f)"
    and mk :: "nat \<times> 'o option \<Rightarrow> ('k \<Rightarrow> 'f)"
  assumes rel_rule: "PRelease r \<in> msgs \<Longrightarrow>
      r_seat r = j \<and> r_share r = sh (r_slot r) \<and> (\<exists>B\<in>decs. r_block r = H (PBlock B) \<and> realises B (r_slot r))"
    and gen_commit: "commit j sl = H (PLeaf sl j (sh sl) (mk sl))"
    and gen_psi: "psi sl j = fpr (rho sl) (sh sl) (mk sl)"
    and dec_cert: "B \<in> decs \<Longrightarrow> decides (cert_of B) B"
    and dec_parent: "B \<in> decs \<Longrightarrow> 0 < b_height B \<Longrightarrow>
      \<exists>B'\<in>decs. Suc (b_height B') = b_height B \<and> b_parent B = H (PBlock B')"
begin

definition forgery :: "('o, 'm \<Rightarrow> 'f, 'd) release \<Rightarrow> 'sg \<Rightarrow> bool" where
  "forgery r sg \<longleftrightarrow> sig_ok j (H (PRelease r)) sg \<and> H (PRelease r) \<notin> H ` msgs"

definition fork :: "'ct \<Rightarrow> bool" where
  "fork c \<longleftrightarrow> (\<exists>B\<in>decs. cert_ok c \<and> cert_ok (cert_of B) \<and> cert_height c = cert_height (cert_of B)
     \<and> cert_block c \<noteq> cert_block (cert_of B))"

definition known :: "('o, 'm \<Rightarrow> 'f, 'd) release \<Rightarrow> ('o, 'd) block \<Rightarrow> ('o, 'm \<Rightarrow> 'f, 'k \<Rightarrow> 'f, 'd) pre set" where
  "known r B = insert (PRelease r) (insert (PBlock B) (msgs \<union> PBlock ` decs))"

lemma signed_cases:
  assumes "signed_release r sg" "r_seat r = j"
  shows "forgery r sg \<or> collision_in (insert (PRelease r) msgs) \<or> PRelease r \<in> msgs"
proof (cases "H (PRelease r) \<in> H ` msgs")
  case False
  then show ?thesis using assms by (simp add: forgery_def signed_release_def)
next
  case True
  then obtain x where x: "x \<in> msgs" "H x = H (PRelease r)" by auto
  show ?thesis
  proof (cases "x = PRelease r")
    case True then show ?thesis using x by simp
  next
    case False
    then have "collides x (PRelease r)" using x by (simp add: collides_def)
    then have "collision_in (insert (PRelease r) msgs)" using x(1) unfolding collision_in_def by blast
    then show ?thesis by simp
  qed
qed

theorem bad_release_never_names_honest:
  assumes "names (BadRelease r sg) = Some j"
  shows "forgery r sg \<or> collision_in (insert (PRelease r) msgs)"
proof -
  from assms have s: "signed_release r sg" and nv: "\<not> release_valid r" and seat: "r_seat r = j"
    by (auto split: if_split_asm)
  have "release_valid r" if "PRelease r \<in> msgs"
  proof -
    from rel_rule[OF that] have "r_share r = sh (r_slot r)" by simp
    then show ?thesis unfolding release_valid_def seat gen_commit gen_psi by (simp add: share_ok_complete)
  qed
  then show ?thesis using signed_cases[OF s seat] nv by blast
qed

theorem losing_release_never_names_honest:
  assumes "names (LosingRelease r sg B c) = Some j"
  shows "forgery r sg \<or> collision_in (known r B) \<or> fork c"
proof -
  from assms have s: "signed_release r sg" and dc: "decides c B" and ht: "b_height B = fst (r_slot r)"
    and bad: "r_block r \<noteq> cert_block c \<or> \<not> (snd (r_slot r) = None \<or> snd (r_slot r) = Some (b_outcome B))"
    and seat: "r_seat r = j"
    by (auto split: if_split_asm)
  have "collision_in (known r B) \<or> fork c" if m: "PRelease r \<in> msgs"
  proof -
    from rel_rule[OF m] obtain Bj where Bj: "Bj \<in> decs" "r_block r = H (PBlock Bj)" "realises Bj (r_slot r)"
      by blast
    have dj: "decides (cert_of Bj) Bj" by (rule dec_cert[OF Bj(1)])
    show ?thesis
    proof (cases "cert_block c = cert_block (cert_of Bj)")
      case False
      then have "fork c" using dc dj Bj(1,3) ht unfolding fork_def decides_def realises_def by auto
      then show ?thesis ..
    next
      case True
      then have hh: "H (PBlock B) = H (PBlock Bj)" using dc dj by (simp add: decides_def)
      have "B \<noteq> Bj" using bad Bj(2,3) dc by (auto simp add: decides_def realises_def)
      then have "collides (PBlock B) (PBlock Bj)" using hh by (simp add: collides_def)
      then have "collision_in (known r B)" using Bj(1) unfolding collision_in_def known_def by blast
      then show ?thesis ..
    qed
  qed
  moreover have "collision_in (insert (PRelease r) msgs) \<Longrightarrow> collision_in (known r B)"
    by (rule collision_in_mono) (auto simp add: known_def)
  ultimately show ?thesis using signed_cases[OF s seat] by blast
qed

lemma ancestor:
  assumes sub: "PBlock ` decs \<subseteq> X"
  shows "Bj \<in> decs \<Longrightarrow> b_height Bj = k + n \<Longrightarrow> \<exists>A\<in>decs. b_height A = k \<and> (PBlock Bj, PBlock A) \<in> (ref_rel X)\<^sup>*"
proof (induction n arbitrary: Bj)
  case 0
  then show ?case by auto
next
  case (Suc n)
  from Suc.prems have "0 < b_height Bj" by simp
  from dec_parent[OF Suc.prems(1) this] obtain B' where B': "B' \<in> decs" "Suc (b_height B') = b_height Bj"
    "b_parent Bj = H (PBlock B')" by blast
  have h': "b_height B' = k + n" using B'(2) Suc.prems(2) by simp
  from Suc.IH[OF B'(1) h'] obtain A where A: "A \<in> decs" "b_height A = k" "(PBlock B', PBlock A) \<in> (ref_rel X)\<^sup>*"
    by blast
  have "(PBlock Bj, PBlock B') \<in> ref_rel X" using Suc.prems(1) B'(1,3) sub by (auto simp add: ref_rel_def)
  then have "(PBlock Bj, PBlock A) \<in> (ref_rel X)\<^sup>*" using A(3) by (rule converse_rtrancl_into_rtrancl)
  then show ?case using A(1,2) by blast
qed

theorem early_release_never_names_honest:
  assumes "names (EarlyRelease r sg B c) = Some j"
  shows "forgery r sg \<or> collision_in (known r B) \<or> fork c \<or> cycle_in (known r B)"
proof -
  from assms have s: "signed_release r sg" and dc: "decides c B" and le: "b_height B \<le> fst (r_slot r)"
    and car: "H (PRelease r) \<in> set (b_carried B)" and seat: "r_seat r = j"
    by (auto split: if_split_asm)
  have "collision_in (known r B) \<or> fork c \<or> cycle_in (known r B)" if m: "PRelease r \<in> msgs"
  proof -
    from rel_rule[OF m] obtain Bj where Bj: "Bj \<in> decs" "r_block r = H (PBlock Bj)" "realises Bj (r_slot r)"
      by blast
    have hj: "b_height Bj = b_height B + (b_height Bj - b_height B)" using le Bj(3) by (simp add: realises_def)
    have sub: "PBlock ` decs \<subseteq> known r B" by (auto simp add: known_def)
    from ancestor[OF sub Bj(1) hj] obtain A where A: "A \<in> decs" "b_height A = b_height B"
      "(PBlock Bj, PBlock A) \<in> (ref_rel (known r B))\<^sup>*" by blast
    have dA: "decides (cert_of A) A" by (rule dec_cert[OF A(1)])
    show ?thesis
    proof (cases "cert_block c = cert_block (cert_of A)")
      case False
      then have "fork c" using dc dA A(1,2) unfolding fork_def decides_def by auto
      then show ?thesis by simp
    next
      case True
      then have hh: "H (PBlock B) = H (PBlock A)" using dc dA by (simp add: decides_def)
      show ?thesis
      proof (cases "B = A")
        case False
        then have "collides (PBlock B) (PBlock A)" using hh by (simp add: collides_def)
        then have "collision_in (known r B)" using A(1) unfolding collision_in_def known_def by blast
        then show ?thesis by simp
      next
        case True
        have 1: "(PBlock B, PRelease r) \<in> ref_rel (known r B)" using car by (auto simp add: ref_rel_def known_def)
        have 2: "(PRelease r, PBlock Bj) \<in> ref_rel (known r B)" using Bj(1,2) by (auto simp add: ref_rel_def known_def)
        have "(PBlock Bj, PBlock B) \<in> (ref_rel (known r B))\<^sup>*" using A(3) True by simp
        then have "(PBlock Bj, PRelease r) \<in> (ref_rel (known r B))\<^sup>+" using 1 by (rule rtrancl_into_trancl1)
        then have "(PBlock Bj, PBlock Bj) \<in> (ref_rel (known r B))\<^sup>+" using 2 by (rule trancl_into_trancl)
        then have "cycle_in (known r B)" unfolding cycle_in_def by blast
        then show ?thesis by simp
      qed
    qed
  qed
  moreover have "collision_in (insert (PRelease r) msgs) \<Longrightarrow> collision_in (known r B)"
    by (rule collision_in_mono) (auto simp add: known_def)
  ultimately show ?thesis using signed_cases[OF s seat] by blast
qed

end

section \<open>The honest-validator assumptions are satisfiable\<close>

text \<open>A validator that has decided one block at height 0 and released its share of that
  height's slot. The hash is constant here: the assumptions say what the validator does, not
  that the hash is good.\<close>

interpretation example: honest_validator "\<lambda>_. 0 :: nat" "\<lambda>_ _ (_ :: unit). True" "\<lambda>_ :: unit. True" "\<lambda>_. 0" "\<lambda>_. 0"
  "\<lambda>_ _. 0" "\<lambda>_ _ _. 0 :: gf3329" "\<lambda>_ _ _. 0" 0
  "{PRelease (Release (0, None :: unit option) 0 0 0 (\<lambda>_ :: unit. 0)) :: (unit, unit \<Rightarrow> gf3329, unit \<Rightarrow> gf3329, nat) pre}"
  "{Block 0 0 () []}" "\<lambda>_. ()" "\<lambda>_ _. 0" "\<lambda>_ _. 0"
  by unfold_locales (auto simp add: tske_evidence.decides_def realises_def fpr_def dot_zero)

end
