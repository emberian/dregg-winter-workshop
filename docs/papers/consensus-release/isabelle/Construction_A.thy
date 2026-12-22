theory Construction_A
  imports Formula_Sharing
begin

text \<open>
  Construction A as built in pqtr-sched (src/envelope.rs), deterministic part.

  A policy is a formula over atoms and one ML-KEM public key per atom. The header binds the
  policy and the sender context; h is its digest. From the message key K and h the sender
  derives the coefficients of every gate, the encapsulation coins of every leaf and the body
  key. Leaf l carries the encapsulation to its atom's key and the share masked under the
  encapsulated key. An opener admits releases (seeds that regenerate the policy's key for
  their atom) until the formula holds, decapsulates the leaves of a plan, interpolates up to
  K, recomputes every wrap from K and compares, and only then opens the body.

  The message key is the shared secret itself: a vector \<open>'m \<Rightarrow> 'f\<close> (16 limbs of GF(2^16)).
  The wraps of a ciphertext are modelled as a function on leaf paths; only its values on the
  leaves of the formula are read.
\<close>

datatype ('err, 'msg) outcome = Opened 'msg | Wrong_Header | Inconsistent | Body_Error 'err

locale construction_a =
  FS: formula_sharing pt N +
  K: kem seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
  +
  fixes header :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and coeffs :: "('m::finite \<Rightarrow> 'f) \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m \<Rightarrow> 'f) list"
    and coins :: "('m \<Rightarrow> 'f) \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> 'coin"
    and body_key :: "('m \<Rightarrow> 'f) \<Rightarrow> 'd \<Rightarrow> 'bk"
    and mask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'w"
    and unmask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> 'w \<Rightarrow> ('m \<Rightarrow> 'f)"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and aead_dec :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> 'body \<Rightarrow> 'err + 'msg"
  assumes unmask_mask: "unmask k h l (mask k h l x) = x"
begin

text \<open>The canonical wrap of leaf l for message key K (Access::wraps_for).\<close>

definition canon_wrap :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'd \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> nat list \<Rightarrow> 'kc \<times> 'w" where
  "canon_wrap pol h K l = (case encaps_det (snd pol (atom_at (fst pol) l)) (coins K h l) of
     (c, k) \<Rightarrow> (c, mask k h l (FS.dist (fst pol) K (coeffs K h) l)))"

definition seal :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'msg
    \<Rightarrow> 'hdr \<times> (nat list \<Rightarrow> 'kc \<times> 'w) \<times> 'body" where
  "seal pol ctx K m = (let hdr = header pol ctx; h = digest hdr; w = canon_wrap pol h K in
     (hdr, w, aead_enc (body_key K h) (hdr, map w (leaf_paths (fst pol))) m))"

text \<open>The share an opener reads at leaf l with the admitted seeds ks (Access::unwrap).\<close>

definition unwrap :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'd \<Rightarrow> ('a \<rightharpoonup> 'seed) \<Rightarrow> (nat list \<Rightarrow> 'kc \<times> 'w)
    \<Rightarrow> nat list \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "unwrap pol h ks w l = (case ks (atom_at (fst pol) l) of
     Some \<sigma> \<Rightarrow> unmask (decaps (K.kem_sk \<sigma>) (fst (w l))) h l (snd (w l)) | None \<Rightarrow> 0)"

definition opened_key :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'd \<Rightarrow> ('a \<rightharpoonup> 'seed) \<Rightarrow> (nat list \<Rightarrow> 'kc \<times> 'w)
    \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "opened_key pol h ks w = FS.recon (dom ks) (fst pol) (unwrap pol h ks w)"

text \<open>Access::open followed by the body (Access::decrypt), for an opener whose admitted seeds
  ks satisfy the formula.\<close>

definition open_ct :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> ('a \<rightharpoonup> 'seed)
    \<Rightarrow> 'hdr \<times> (nat list \<Rightarrow> 'kc \<times> 'w) \<times> 'body \<Rightarrow> ('err, 'msg) outcome" where
  "open_ct pol ctx ks ct = (case ct of (hdr, w, body) \<Rightarrow>
     if hdr \<noteq> header pol ctx then Wrong_Header
     else let h = digest hdr; ls = leaf_paths (fst pol); K = opened_key pol h ks w in
       if map (canon_wrap pol h K) ls \<noteq> map w ls then Inconsistent
       else case aead_dec (body_key K h) (hdr, map w ls) body of
              Inl e \<Rightarrow> Body_Error e | Inr m \<Rightarrow> Opened m)"

text \<open>Admission (Access::admit, last and strongest check): a release counts for an atom only
  if its seed regenerates exactly the policy's key for that atom. The Merkle and key-hash
  checks that precede it in the code only reject more.\<close>

definition valid_keys :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> ('a \<rightharpoonup> 'seed) \<Rightarrow> bool" where
  "valid_keys pol ks \<longleftrightarrow> (\<forall>a \<sigma>. ks a = Some \<sigma> \<longrightarrow> K.kem_pk \<sigma> = snd pol a)"

definition authorized :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> ('a \<rightharpoonup> 'seed) \<Rightarrow> bool" where
  "authorized pol ks \<longleftrightarrow> valid_keys pol ks \<and> sat (dom ks) (fst pol)"

primrec admit :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> ('a \<times> 'seed) list \<Rightarrow> ('a \<rightharpoonup> 'seed) \<Rightarrow> ('a \<rightharpoonup> 'seed)" where
  "admit pol [] ks = ks"
| "admit pol (r # rs) ks = (if sat (dom ks) (fst pol) then ks
     else admit pol rs (if ks (fst r) = None \<and> K.kem_pk (snd r) = snd pol (fst r) then ks(fst r \<mapsto> snd r) else ks))"

lemma admit_valid: "valid_keys pol ks \<Longrightarrow> valid_keys pol (admit pol rs ks)"
proof (induction rs arbitrary: ks)
  case Nil
  then show ?case by simp
next
  case (Cons r rs)
  let ?ks' = "if ks (fst r) = None \<and> K.kem_pk (snd r) = snd pol (fst r) then ks(fst r \<mapsto> snd r) else ks"
  have "valid_keys pol ?ks'" using Cons.prems by (auto simp add: valid_keys_def)
  then have "valid_keys pol (admit pol rs ?ks')" by (rule Cons.IH)
  then show ?case using Cons.prems by simp
qed

lemma admit_empty_valid: "valid_keys pol (admit pol rs Map.empty)"
  by (rule admit_valid) (simp add: valid_keys_def)

section \<open>Agreement (consistent decryption)\<close>

text \<open>Leaf l fails for an opener: the opener holds a seed for the leaf's atom, and that seed's
  key pair does not decapsulate the encapsulation made with the coins derived from K.\<close>

definition leaf_fails :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'd \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('a \<rightharpoonup> 'seed) \<Rightarrow> nat list \<Rightarrow> bool" where
  "leaf_fails pol h K ks l \<longleftrightarrow> (case ks (atom_at (fst pol) l) of
     Some \<sigma> \<Rightarrow> K.fails \<sigma> (coins K h l) | None \<Rightarrow> False)"

text \<open>If the wraps are the canonical ones for K, every authorized opener whose leaves do not
  fail reconstructs K.\<close>

lemma opened_key_canonical:
  assumes wf: "FS.wf (fst pol)" and auth: "authorized pol ks"
    and canon: "map (canon_wrap pol h K) (leaf_paths (fst pol)) = map w (leaf_paths (fst pol))"
    and nofail: "\<And>l. l \<in> set (leaf_paths (fst pol)) \<Longrightarrow> \<not> leaf_fails pol h K ks l"
  shows "opened_key pol h ks w = K"
  unfolding opened_key_def
proof (rule FS.recon_dist[where \<rho> = "coeffs K h"])
  show "FS.wf (fst pol)" by (rule wf)
  show "sat (dom ks) (fst pol)" using auth by (simp add: authorized_def)
  fix p assume p: "p \<in> set (leaf_paths (fst pol))" and "atom_at (fst pol) p \<in> dom ks"
  then obtain \<sigma> where \<sigma>: "ks (atom_at (fst pol) p) = Some \<sigma>" by auto
  have pk: "K.kem_pk \<sigma> = snd pol (atom_at (fst pol) p)"
    using auth \<sigma> by (simp add: authorized_def valid_keys_def)
  obtain c k where ck: "encaps_det (K.kem_pk \<sigma>) (coins K h p) = (c, k)" by (cases "encaps_det (K.kem_pk \<sigma>) (coins K h p)")
  have "\<not> K.fails \<sigma> (coins K h p)" using nofail[OF p] \<sigma> by (simp add: leaf_fails_def)
  then have dec: "decaps (K.kem_sk \<sigma>) c = k" using ck by (simp add: K.fails_def)
  have "w p = canon_wrap pol h K p" using canon p by simp
  then have "w p = (c, mask k h p (FS.dist (fst pol) K (coeffs K h) p))"
    using ck pk by (simp add: canon_wrap_def)
  then show "unwrap pol h ks w p = FS.dist (fst pol) K (coeffs K h) p"
    using \<sigma> dec by (simp add: unwrap_def unmask_mask)
qed

text \<open>The deterministic core. Two authorized openers of one policy and context get the same
  outcome on every ciphertext (whoever made it), unless a leaf fails for one of them on the
  coins derived from the key the other one reconstructed.\<close>

theorem agreement_core:
  fixes pol ctx
  defines "h \<equiv> digest (header pol ctx)" and "ls \<equiv> leaf_paths (fst pol)"
  assumes wf: "FS.wf (fst pol)" and a1: "authorized pol ks1" and a2: "authorized pol ks2"
    and nf12: "\<And>l. l \<in> set ls \<Longrightarrow> \<not> leaf_fails pol h (opened_key pol h ks1 (fst (snd ct))) ks2 l"
    and nf21: "\<And>l. l \<in> set ls \<Longrightarrow> \<not> leaf_fails pol h (opened_key pol h ks2 (fst (snd ct))) ks1 l"
  shows "open_ct pol ctx ks1 ct = open_ct pol ctx ks2 ct"
proof -
  obtain hdr w body where ct: "ct = (hdr, w, body)" by (cases ct)
  show ?thesis
  proof (cases "hdr = header pol ctx")
    case False
    then show ?thesis by (simp add: open_ct_def ct)
  next
    case True
    define K1 where "K1 = opened_key pol h ks1 w"
    define K2 where "K2 = opened_key pol h ks2 w"
    have "K1 = K2"
      if "map (canon_wrap pol h K1) ls = map w ls \<or> map (canon_wrap pol h K2) ls = map w ls"
      using that
    proof
      assume c: "map (canon_wrap pol h K1) ls = map w ls"
      have "opened_key pol h ks2 w = K1"
        by (rule opened_key_canonical[OF wf a2]) (use c nf12 in \<open>simp_all add: ls_def ct K1_def\<close>)
      then show ?thesis by (simp add: K2_def)
    next
      assume c: "map (canon_wrap pol h K2) ls = map w ls"
      have "opened_key pol h ks1 w = K2"
        by (rule opened_key_canonical[OF wf a1]) (use c nf21 in \<open>simp_all add: ls_def ct K2_def\<close>)
      then show ?thesis by (simp add: K1_def)
    qed
    then show ?thesis
      using True by (auto simp add: open_ct_def ct Let_def h_def[symmetric] ls_def[symmetric] K1_def[symmetric] K2_def[symmetric])
  qed
qed

text \<open>Honest sealing opens: every authorized opener without a failing leaf gets the result of
  the body decryption under the body key of K.\<close>

theorem seal_opens:
  assumes wf: "FS.wf (fst pol)" and auth: "authorized pol ks"
    and nofail: "\<And>l. l \<in> set (leaf_paths (fst pol)) \<Longrightarrow> \<not> leaf_fails pol (digest (header pol ctx)) K ks l"
    and body: "\<And>bk aad m. aead_dec bk aad (aead_enc bk aad m) = Inr m"
  shows "open_ct pol ctx ks (seal pol ctx K m) = Opened m"
proof -
  let ?h = "digest (header pol ctx)"
  have "opened_key pol ?h ks (canon_wrap pol ?h K) = K"
    by (rule opened_key_canonical[OF wf auth refl nofail])
  then show ?thesis by (simp add: open_ct_def seal_def Let_def body)
qed

subsection \<open>The game\<close>

text \<open>
  Finding a failing ciphertext with derived coins: output a seed, a message key, a digest and
  a leaf such that the seed's own key pair fails on the encapsulation made with
  \<open>coins K h l\<close>. With the coin derivation a random oracle and a KEM whose decapsulation fails
  with probability at most \<open>\<delta>\<close> over uniform coins for every key pair, q queries find one with
  probability at most about \<open>q \<delta>\<close>; that step is not formalized here.
\<close>

definition ffc_game :: "('seed \<times> ('m \<Rightarrow> 'f) \<times> 'd \<times> nat list) spmf \<Rightarrow> bool spmf" where
  "ffc_game \<B> = map_spmf (\<lambda>(\<sigma>, K, h, l). K.fails \<sigma> (coins K h l)) \<B>"

definition ffc_adv :: "('seed \<times> ('m \<Rightarrow> 'f) \<times> 'd \<times> nat list) spmf \<Rightarrow> real" where
  "ffc_adv \<B> = spmf (ffc_game \<B>) True"

definition failure_witness :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'd \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('a \<rightharpoonup> 'seed)
    \<Rightarrow> ('seed \<times> ('m \<Rightarrow> 'f) \<times> 'd \<times> nat list) option" where
  "failure_witness pol h K ks = (case find (leaf_fails pol h K ks) (leaf_paths (fst pol)) of
     None \<Rightarrow> None | Some l \<Rightarrow> Some (the (ks (atom_at (fst pol) l)), K, h, l))"

lemma failure_witness_None:
  "failure_witness pol h K ks = None \<Longrightarrow> l \<in> set (leaf_paths (fst pol)) \<Longrightarrow> \<not> leaf_fails pol h K ks l"
  by (auto simp add: failure_witness_def find_None_iff split: option.split_asm)

lemma failure_witness_Some:
  assumes "failure_witness pol h K ks = Some x"
  shows "(case x of (\<sigma>, K, h, l) \<Rightarrow> K.fails \<sigma> (coins K h l))"
proof -
  from assms obtain l where l: "find (leaf_fails pol h K ks) (leaf_paths (fst pol)) = Some l"
    and x: "x = (the (ks (atom_at (fst pol) l)), K, h, l)"
    by (auto simp add: failure_witness_def split: option.split_asm)
  from l have "leaf_fails pol h K ks l" by (auto simp add: find_Some_iff)
  then show ?thesis unfolding x by (auto simp add: leaf_fails_def split: option.split_asm)
qed

text \<open>An opener is a policy, a context and a list of candidate releases. \<open>decrypt\<close> is
  Access::decrypt for an opener whose admitted releases satisfy the formula.\<close>

definition admitted :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> ('a \<times> 'seed) list \<Rightarrow> ('a \<rightharpoonup> 'seed)" where
  "admitted pol rel = admit pol rel Map.empty"

definition sufficient :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> ('a \<times> 'seed) list \<Rightarrow> bool" where
  "sufficient pol rel \<longleftrightarrow> FS.wf (fst pol) \<and> sat (dom (admitted pol rel)) (fst pol)"

definition decrypt :: "'a formula \<times> ('a \<Rightarrow> 'pk) \<Rightarrow> 'ctx \<Rightarrow> ('a \<times> 'seed) list
    \<Rightarrow> 'hdr \<times> (nat list \<Rightarrow> 'kc \<times> 'w) \<times> 'body \<Rightarrow> ('err, 'msg) outcome" where
  "decrypt pol ctx rel ct = open_ct pol ctx (admitted pol rel) ct"

type_synonym ('a', 'pk', 'ctx', 'seed') opener = "('a' formula \<times> ('a' \<Rightarrow> 'pk')) \<times> 'ctx' \<times> ('a' \<times> 'seed') list"

text \<open>The adversary is the sender and every member: it outputs a ciphertext and two openers
  (policies with keys of its choice, contexts, release lists). It wins if both openers hold
  sufficient admitted releases, both accept the header, and their outcomes differ
  (two plaintexts, a plaintext and an error, or two different errors).\<close>

definition agreement_win :: "('a, 'pk, 'ctx, 'seed) opener \<times> ('a, 'pk, 'ctx, 'seed) opener
    \<times> ('hdr \<times> (nat list \<Rightarrow> 'kc \<times> 'w) \<times> 'body) \<Rightarrow> bool" where
  "agreement_win = (\<lambda>((pol1, ctx1, rel1), (pol2, ctx2, rel2), ct).
     sufficient pol1 rel1 \<and> sufficient pol2 rel2
     \<and> decrypt pol1 ctx1 rel1 ct \<noteq> Wrong_Header \<and> decrypt pol2 ctx2 rel2 ct \<noteq> Wrong_Header
     \<and> decrypt pol1 ctx1 rel1 ct \<noteq> decrypt pol2 ctx2 rel2 ct)"

definition agreement_game :: "(('a, 'pk, 'ctx, 'seed) opener \<times> ('a, 'pk, 'ctx, 'seed) opener
    \<times> ('hdr \<times> (nat list \<Rightarrow> 'kc \<times> 'w) \<times> 'body)) spmf \<Rightarrow> bool spmf" where
  "agreement_game \<A> = map_spmf agreement_win \<A>"

text \<open>Reduction 1: the two (policy, context) pairs, as a collision of the header.\<close>

definition header_reduction :: "(('a, 'pk, 'ctx, 'seed) opener \<times> ('a, 'pk, 'ctx, 'seed) opener
    \<times> ('hdr \<times> (nat list \<Rightarrow> 'kc \<times> 'w) \<times> 'body)) spmf
    \<Rightarrow> ((('a formula \<times> ('a \<Rightarrow> 'pk)) \<times> 'ctx) \<times> (('a formula \<times> ('a \<Rightarrow> 'pk)) \<times> 'ctx)) spmf" where
  "header_reduction \<A> = map_spmf (\<lambda>((pol1, ctx1, rel1), (pol2, ctx2, rel2), ct). ((pol1, ctx1), (pol2, ctx2))) \<A>"

text \<open>Reduction 2: a leaf that fails for one opener on the key the other reconstructed.\<close>

definition agreement_witness :: "('a, 'pk, 'ctx, 'seed) opener \<times> ('a, 'pk, 'ctx, 'seed) opener
    \<times> ('hdr \<times> (nat list \<Rightarrow> 'kc \<times> 'w) \<times> 'body) \<Rightarrow> ('seed \<times> ('m \<Rightarrow> 'f) \<times> 'd \<times> nat list) option" where
  "agreement_witness = (\<lambda>((pol1, ctx1, rel1), (pol2, ctx2, rel2), ct).
     let h = digest (header pol1 ctx1); w = fst (snd ct);
         ks1 = admitted pol1 rel1; ks2 = admitted pol1 rel2 in
     case failure_witness pol1 h (opened_key pol1 h ks1 w) ks2 of
       Some x \<Rightarrow> Some x
     | None \<Rightarrow> failure_witness pol1 h (opened_key pol1 h ks2 w) ks1)"

definition failure_reduction :: "(('a, 'pk, 'ctx, 'seed) opener \<times> ('a, 'pk, 'ctx, 'seed) opener
    \<times> ('hdr \<times> (nat list \<Rightarrow> 'kc \<times> 'w) \<times> 'body)) spmf \<Rightarrow> ('seed \<times> ('m \<Rightarrow> 'f) \<times> 'd \<times> nat list) spmf" where
  "failure_reduction \<A> = \<A> \<bind> (\<lambda>x. return_pmf (agreement_witness x))"

lemma agreement_win_cases:
  assumes "agreement_win x"
  shows "(case x of ((pol1, ctx1, rel1), (pol2, ctx2, rel2), ct) \<Rightarrow>
            (pol1, ctx1) \<noteq> (pol2, ctx2) \<and> header pol1 ctx1 = header pol2 ctx2)
       \<or> (\<exists>y. agreement_witness x = Some y \<and> (case y of (\<sigma>, K, h, l) \<Rightarrow> K.fails \<sigma> (coins K h l)))"
proof -
  obtain pol1 ctx1 rel1 pol2 ctx2 rel2 hdr w body
    where x: "x = ((pol1, ctx1, rel1), (pol2, ctx2, rel2), (hdr, w, body))"
    by (cases x) auto
  let ?ct = "(hdr, w, body)"
  from assms have s1: "sufficient pol1 rel1" and s2: "sufficient pol2 rel2"
    and h1: "decrypt pol1 ctx1 rel1 ?ct \<noteq> Wrong_Header" and h2: "decrypt pol2 ctx2 rel2 ?ct \<noteq> Wrong_Header"
    and ne: "decrypt pol1 ctx1 rel1 ?ct \<noteq> decrypt pol2 ctx2 rel2 ?ct"
    by (simp_all add: agreement_win_def x)
  from h1 have hd1: "hdr = header pol1 ctx1" by (auto simp add: decrypt_def open_ct_def split: if_split_asm)
  from h2 have hd2: "hdr = header pol2 ctx2" by (auto simp add: decrypt_def open_ct_def split: if_split_asm)
  show ?thesis
  proof (cases "(pol1, ctx1) = (pol2, ctx2)")
    case False
    then show ?thesis using hd1 hd2 by (simp add: x)
  next
    case True
    then have eq: "pol2 = pol1" "ctx2 = ctx1" by simp_all
    let ?h = "digest (header pol1 ctx1)"
    let ?ks1 = "admitted pol1 rel1" and ?ks2 = "admitted pol1 rel2"
    have wf: "FS.wf (fst pol1)" using s1 by (simp add: sufficient_def)
    have a1: "authorized pol1 ?ks1" using s1 by (simp add: authorized_def sufficient_def admitted_def admit_empty_valid)
    have a2: "authorized pol1 ?ks2" using s2 by (simp add: authorized_def sufficient_def admitted_def admit_empty_valid eq)
    have "agreement_witness x \<noteq> None"
    proof
      assume none: "agreement_witness x = None"
      then have n1: "failure_witness pol1 ?h (opened_key pol1 ?h ?ks1 w) ?ks2 = None"
        and n2: "failure_witness pol1 ?h (opened_key pol1 ?h ?ks2 w) ?ks1 = None"
        by (auto simp add: agreement_witness_def x Let_def split: option.split_asm)
      have "open_ct pol1 ctx1 ?ks1 ?ct = open_ct pol1 ctx1 ?ks2 ?ct"
        by (rule agreement_core[OF wf a1 a2]) (use n1 n2 in \<open>auto dest: failure_witness_None\<close>)
      then show False using ne by (simp add: decrypt_def eq)
    qed
    then obtain y where y: "agreement_witness x = Some y" by auto
    then have "(case y of (\<sigma>, K, h, l) \<Rightarrow> K.fails \<sigma> (coins K h l))"
      by (auto simp add: agreement_witness_def x Let_def split: option.split_asm dest: failure_witness_Some)
    then show ?thesis using y by blast
  qed
qed

text \<open>Agreement. A sender who also controls every member and every release makes two
  sufficient openers disagree with probability at most: a collision of the header (two
  different policy-and-context pairs with one header), plus a decapsulation failure on
  derived coins. For two openers of the same policy and context only the second term is
  needed, by @{thm [source] agreement_core}.\<close>

theorem agreement:
  "spmf (agreement_game \<A>) True
     \<le> cr_adv (\<lambda>(pol, ctx). header pol ctx) (header_reduction \<A>) + ffc_adv (failure_reduction \<A>)"
proof -
  let ?Q = "\<lambda>x. case x of ((pol1, ctx1, rel1), (pol2, ctx2, rel2), ct) \<Rightarrow>
            (pol1, ctx1) \<noteq> (pol2, ctx2) \<and> header pol1 ctx1 = header pol2 ctx2"
  let ?R = "\<lambda>x. \<exists>y. agreement_witness x = Some y \<and> (case y of (\<sigma>, K, h, l) \<Rightarrow> K.fails \<sigma> (coins K h l))"
  have "spmf (map_spmf agreement_win \<A>) True
      \<le> spmf (map_spmf ?Q \<A>) True + (\<Sum>i<Suc 0. spmf (map_spmf ?R \<A>) True)"
  proof (rule spmf_map_pred_union)
    fix x assume "x \<in> set_spmf \<A>" "agreement_win x"
    from agreement_win_cases[OF this(2)] show "?Q x \<or> (\<exists>i<Suc 0. ?R x)" by simp
  qed
  then have 1: "spmf (map_spmf agreement_win \<A>) True \<le> spmf (map_spmf ?Q \<A>) True + spmf (map_spmf ?R \<A>) True"
    by simp
  have 2: "map_spmf ?Q \<A> = cr_game (\<lambda>(pol, ctx). header pol ctx) (header_reduction \<A>)"
    by (simp add: cr_game_def header_reduction_def spmf.map_comp o_def split_def)
  have 3: "spmf (map_spmf ?R \<A>) True \<le> spmf (ffc_game (failure_reduction \<A>)) True"
    unfolding ffc_game_def failure_reduction_def by (rule spmf_map_pred_le_bind_option) blast
  show ?thesis
    unfolding agreement_game_def cr_adv_def ffc_adv_def 2[symmetric] using 1 3 by linarith
qed

end

end
