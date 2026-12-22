theory Evidence
  imports Primitives
begin

text \<open>
  Evidence soundness for pqtr-sched (src/schedule.rs, pqtr-core/src/merkle.rs): an honest
  member cannot be framed.

  Keccak-256 is one function H on the four kinds of preimage the code hashes: a seed, a public
  key, a slot leaf (member, tag, seed hash, key hash) and a tree node (left, right). The code
  separates them by prefix and length, so the datatype below is an injective reading of the
  byte strings. Nothing is assumed about H; every theorem either is unconditional or exhibits
  a collision inside an explicit list of preimages computed from the evidence and from the
  honest member's own tree.
\<close>

datatype ('mem, 'tag, 'seed, 'pk, 'd) pre = PSeed 'seed | PKey 'pk | PLeaf 'mem 'tag 'd 'd | PNode 'd 'd

datatype ('mem, 'tag, 'd) leaf_opening =
  Opening (o_mem: 'mem) (o_tag: 'tag) (o_seed_hash: 'd) (o_key_hash: 'd) (o_index: nat) (o_sibs: "'d list")

datatype ('mem, 'tag, 'seed, 'd) release =
  Release (r_mem: 'mem) (r_tag: 'tag) (r_seed: 'seed) (r_key_hash: 'd) (r_index: nat) (r_sibs: "'d list")

datatype ('mem, 'tag, 'seed, 'd) evidence =
  Equivocation "('mem, 'tag, 'seed, 'd) release" "('mem, 'tag, 'seed, 'd) release"
| Duplicate_Slot "('mem, 'tag, 'd) leaf_opening" "('mem, 'tag, 'd) leaf_opening"
| Fraud_Proof "('mem, 'tag, 'seed, 'd) release"

locale evidence =
  K: kem seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen
  for seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
  +
  fixes H :: "('mem, 'tag, 'seed, 'pk, 'd) pre \<Rightarrow> 'd"
    and conflicts :: "'tag \<Rightarrow> 'tag \<Rightarrow> bool"
  assumes conflicts_ne: "conflicts t t' \<Longrightarrow> t \<noteq> t'"
begin

section \<open>The Merkle tree of pqtr-core\<close>

text \<open>One level up: pair neighbours, an unpaired last node is paired with itself.\<close>

definition node_pre :: "'d list \<Rightarrow> nat \<Rightarrow> ('mem, 'tag, 'seed, 'pk, 'd) pre" where
  "node_pre xs j = PNode (xs ! (2 * j)) (if 2 * j + 1 < length xs then xs ! (2 * j + 1) else xs ! (2 * j))"

definition level :: "'d list \<Rightarrow> 'd list" where
  "level xs = map (\<lambda>j. H (node_pre xs j)) [0..<(length xs + 1) div 2]"

lemma length_level [simp]: "length (level xs) = (length xs + 1) div 2"
  by (simp add: level_def)

function mroot :: "'d list \<Rightarrow> 'd" where
  "mroot xs = (if length xs \<le> 1 then hd xs else mroot (level xs))"
  by pat_completeness auto
termination by (relation "Wellfounded.measure length") auto

declare mroot.simps [simp del]

text \<open>Every node preimage hashed when building the tree.\<close>

function tree_pres :: "'d list \<Rightarrow> ('mem, 'tag, 'seed, 'pk, 'd) pre list" where
  "tree_pres xs = (if length xs \<le> 1 then [] else map (node_pre xs) [0..<(length xs + 1) div 2] @ tree_pres (level xs))"
  by pat_completeness auto
termination by (relation "Wellfounded.measure length") auto

declare tree_pres.simps [simp del]

text \<open>Path::verify. w is the width of the current level, i the index in it.\<close>

primrec go :: "nat \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> 'd list \<Rightarrow> 'd option" where
  "go w i h [] = Some h"
| "go w i h (s # ss) = (if even i \<and> w \<le> i + 1 \<and> s \<noteq> h then None
     else go ((w + 1) div 2) (i div 2) (H (if even i then PNode h s else PNode s h)) ss)"

primrec path_pres :: "nat \<Rightarrow> 'd \<Rightarrow> 'd list \<Rightarrow> ('mem, 'tag, 'seed, 'pk, 'd) pre list" where
  "path_pres i h [] = []"
| "path_pres i h (s # ss) = (if even i then PNode h s else PNode s h)
     # path_pres (i div 2) (H (if even i then PNode h s else PNode s h)) ss"

fun depth :: "nat \<Rightarrow> nat" where
  "depth w = (if w \<le> 1 then 0 else Suc (depth ((w + 1) div 2)))"

declare depth.simps [simp del]

definition verify_path :: "'d \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'd \<Rightarrow> 'd list \<Rightarrow> bool" where
  "verify_path rt cnt i h sibs \<longleftrightarrow> i < cnt \<and> length sibs = depth cnt \<and> go cnt i h sibs = Some rt"

text \<open>A collision between a preimage in one list and a preimage in another.\<close>

definition colliding :: "('mem, 'tag, 'seed, 'pk, 'd) pre list \<Rightarrow> ('mem, 'tag, 'seed, 'pk, 'd) pre list \<Rightarrow> bool" where
  "colliding xs ys \<longleftrightarrow> (\<exists>x\<in>set xs. \<exists>y\<in>set ys. x \<noteq> y \<and> H x = H y)"

lemma collidingI: "x \<in> set xs \<Longrightarrow> y \<in> set ys \<Longrightarrow> x \<noteq> y \<Longrightarrow> H x = H y \<Longrightarrow> colliding xs ys"
  unfolding colliding_def by (intro bexI[of _ x] bexI[of _ y] conjI)

lemma colliding_mono: "colliding xs ys \<Longrightarrow> set xs \<subseteq> set xs' \<Longrightarrow> set ys \<subseteq> set ys' \<Longrightarrow> colliding xs' ys'"
  unfolding colliding_def by blast

text \<open>Binding: a path that verifies against the root of xs opens the leaf at its index, or
  a node hashed on the path collides with a node of the tree.\<close>

lemma merkle_binding:
  assumes "length xs = w" "i < w" "length sibs = depth w" "go w i h sibs = Some (mroot xs)"
  shows "h = xs ! i \<or> colliding (path_pres i h sibs) (tree_pres xs)"
  using assms
proof (induction sibs arbitrary: w i h xs)
  case Nil
  from Nil.prems(3) have "w \<le> 1" by (cases "w \<le> 1") (simp_all add: depth.simps[of w])
  with Nil.prems(1,2) have "length xs = 1" "i = 0" by auto
  then have "mroot xs = xs ! i" by (cases xs) (simp_all add: mroot.simps)
  then show ?case using Nil.prems(4) by simp
next
  case (Cons s ss)
  let ?p = "if even i then PNode h s else PNode s h"
  let ?j = "i div 2"
  from Cons.prems(3) have w2: "\<not> w \<le> 1" and dss: "length ss = depth ((w + 1) div 2)"
    by (auto simp add: depth.simps[of w] split: if_split_asm)
  from Cons.prems(4) have go': "go ((w + 1) div 2) ?j (H ?p) ss = Some (mroot xs)"
    by (auto split: if_split_asm)
  have mr: "mroot xs = mroot (level xs)" using w2 Cons.prems(1) by (subst mroot.simps) simp
  have ll: "length (level xs) = (w + 1) div 2" using Cons.prems(1) by simp
  have jl: "?j < (w + 1) div 2" using Cons.prems(2) by linarith
  have tp: "tree_pres xs = map (node_pre xs) [0..<(w + 1) div 2] @ tree_pres (level xs)"
    using w2 Cons.prems(1) by (subst tree_pres.simps) simp
  have "go ((w + 1) div 2) ?j (H ?p) ss = Some (mroot (level xs))" using go' mr by simp
  from Cons.IH[OF ll jl dss this]
  have "H ?p = level xs ! ?j \<or> colliding (path_pres ?j (H ?p) ss) (tree_pres (level xs))" .
  then show ?case
  proof
    assume "colliding (path_pres ?j (H ?p) ss) (tree_pres (level xs))"
    then have "colliding (path_pres i h (s # ss)) (tree_pres xs)"
      by (rule colliding_mono) (auto simp add: tp)
    then show ?thesis ..
  next
    assume e: "H ?p = level xs ! ?j"
    have lv: "level xs ! ?j = H (node_pre xs ?j)" using jl Cons.prems(1) by (simp add: level_def)
    have qin: "node_pre xs ?j \<in> set (tree_pres xs)" using jl by (simp add: tp)
    show ?thesis
    proof (cases "?p = node_pre xs ?j")
      case True
      show ?thesis
      proof (cases "even i")
        case evd: True
        then have "2 * ?j = i" by simp
        with True evd have "h = xs ! i" by (simp add: node_pre_def)
        then show ?thesis ..
      next
        case od: False
        then have i2: "2 * ?j + 1 = i" by presburger
        then have "2 * ?j + 1 < length xs" using Cons.prems(1,2) by simp
        with True od i2 have "h = xs ! i" by (simp add: node_pre_def)
        then show ?thesis ..
      qed
    next
      case False
      have pin: "?p \<in> set (path_pres i h (s # ss))" by simp
      have hp: "H ?p = H (node_pre xs ?j)" using e lv by simp
      have "colliding (path_pres i h (s # ss)) (tree_pres xs)"
        by (rule collidingI[OF pin qin False hp])
      then show ?thesis ..
    qed
  qed
qed

section \<open>An honest member's schedule\<close>

text \<open>The member me commits to the tags ts (one slot each, no tag twice) with seeds sd i.
  Leaf i is H(me, tag i, H(seed i), H(key of seed i)). The registry record is
  (member, count, root).\<close>

definition leaf_pre :: "'mem \<Rightarrow> 'tag \<Rightarrow> 'seed \<Rightarrow> ('mem, 'tag, 'seed, 'pk, 'd) pre" where
  "leaf_pre me t \<sigma> = PLeaf me t (H (PSeed \<sigma>)) (H (PKey (K.kem_pk \<sigma>)))"

definition leaves :: "'mem \<Rightarrow> 'tag list \<Rightarrow> (nat \<Rightarrow> 'seed) \<Rightarrow> 'd list" where
  "leaves me ts sd = map (\<lambda>i. H (leaf_pre me (ts ! i) (sd i))) [0..<length ts]"

definition commitment :: "'mem \<Rightarrow> 'tag list \<Rightarrow> (nat \<Rightarrow> 'seed) \<Rightarrow> 'mem \<times> nat \<times> 'd" where
  "commitment me ts sd = (me, length ts, mroot (leaves me ts sd))"

text \<open>Everything the honest member hashed.\<close>

definition honest_pres :: "'mem \<Rightarrow> 'tag list \<Rightarrow> (nat \<Rightarrow> 'seed) \<Rightarrow> ('mem, 'tag, 'seed, 'pk, 'd) pre list" where
  "honest_pres me ts sd =
     concat (map (\<lambda>i. [PSeed (sd i), PKey (K.kem_pk (sd i)), leaf_pre me (ts ! i) (sd i)]) [0..<length ts])
     @ tree_pres (leaves me ts sd)"

lemma honest_pres_mem:
  assumes "i < length ts"
  shows "PSeed (sd i) \<in> set (honest_pres me ts sd)" "PKey (K.kem_pk (sd i)) \<in> set (honest_pres me ts sd)"
    "leaf_pre me (ts ! i) (sd i) \<in> set (honest_pres me ts sd)"
  using assms by (auto simp add: honest_pres_def intro!: bexI[of _ i])

section \<open>Verification of openings and evidence\<close>

definition opening_of :: "('mem, 'tag, 'seed, 'd) release \<Rightarrow> ('mem, 'tag, 'd) leaf_opening" where
  "opening_of r = Opening (r_mem r) (r_tag r) (H (PSeed (r_seed r))) (r_key_hash r) (r_index r) (r_sibs r)"

definition opening_leaf :: "('mem, 'tag, 'd) leaf_opening \<Rightarrow> ('mem, 'tag, 'seed, 'pk, 'd) pre" where
  "opening_leaf ox = PLeaf (o_mem ox) (o_tag ox) (o_seed_hash ox) (o_key_hash ox)"

text \<open>LeafOpening::verify against the registry record (member, count, root). The chain and
  epoch comparison of the code only rejects more and is left out.\<close>

definition verify_opening :: "'mem \<times> nat \<times> 'd \<Rightarrow> ('mem, 'tag, 'd) leaf_opening \<Rightarrow> bool" where
  "verify_opening c ox \<longleftrightarrow> (case c of (me, cnt, rt) \<Rightarrow>
     o_mem ox = me \<and> verify_path rt cnt (o_index ox) (H (opening_leaf ox)) (o_sibs ox))"

text \<open>Equivocation::verify, DuplicateSlot::verify, FraudProof::verify.\<close>

fun valid_evidence :: "'mem \<times> nat \<times> 'd \<Rightarrow> ('mem, 'tag, 'seed, 'd) evidence \<Rightarrow> bool" where
  "valid_evidence c (Equivocation a b) \<longleftrightarrow>
     verify_opening c (opening_of a) \<and> verify_opening c (opening_of b) \<and> conflicts (r_tag a) (r_tag b)"
| "valid_evidence c (Duplicate_Slot a b) \<longleftrightarrow>
     verify_opening c a \<and> verify_opening c b \<and> o_tag a = o_tag b \<and> o_index a \<noteq> o_index b"
| "valid_evidence c (Fraud_Proof r) \<longleftrightarrow>
     verify_opening c (opening_of r) \<and> H (PKey (K.kem_pk (r_seed r))) \<noteq> r_key_hash r"

text \<open>The preimages a verifier hashes while checking.\<close>

definition opening_pres :: "('mem, 'tag, 'd) leaf_opening \<Rightarrow> ('mem, 'tag, 'seed, 'pk, 'd) pre list" where
  "opening_pres ox = opening_leaf ox # path_pres (o_index ox) (H (opening_leaf ox)) (o_sibs ox)"

definition release_pres :: "('mem, 'tag, 'seed, 'd) release \<Rightarrow> ('mem, 'tag, 'seed, 'pk, 'd) pre list" where
  "release_pres r = PSeed (r_seed r) # PKey (K.kem_pk (r_seed r)) # opening_pres (opening_of r)"

fun evidence_pres :: "('mem, 'tag, 'seed, 'd) evidence \<Rightarrow> ('mem, 'tag, 'seed, 'pk, 'd) pre list" where
  "evidence_pres (Equivocation a b) = release_pres a @ release_pres b"
| "evidence_pres (Duplicate_Slot a b) = opening_pres a @ opening_pres b"
| "evidence_pres (Fraud_Proof r) = release_pres r"

text \<open>An opening that verifies against an honest record is the honest leaf at its index, or
  yields a collision.\<close>

lemma honest_opening:
  assumes "verify_opening (commitment me ts sd) ox"
  shows "colliding (opening_pres ox) (honest_pres me ts sd)
       \<or> (o_index ox < length ts \<and> o_tag ox = ts ! o_index ox
          \<and> o_seed_hash ox = H (PSeed (sd (o_index ox)))
          \<and> o_key_hash ox = H (PKey (K.kem_pk (sd (o_index ox)))))"
proof -
  let ?i = "o_index ox"
  from assms have mem: "o_mem ox = me" and i: "?i < length ts"
    and len: "length (o_sibs ox) = depth (length ts)"
    and g: "go (length ts) ?i (H (opening_leaf ox)) (o_sibs ox) = Some (mroot (leaves me ts sd))"
    by (simp_all add: verify_opening_def commitment_def verify_path_def)
  have "length (leaves me ts sd) = length ts" by (simp add: leaves_def)
  from merkle_binding[OF this i len g]
  have "H (opening_leaf ox) = leaves me ts sd ! ?i
      \<or> colliding (path_pres ?i (H (opening_leaf ox)) (o_sibs ox)) (tree_pres (leaves me ts sd))" .
  then show ?thesis
  proof
    assume "colliding (path_pres ?i (H (opening_leaf ox)) (o_sibs ox)) (tree_pres (leaves me ts sd))"
    then have "colliding (opening_pres ox) (honest_pres me ts sd)"
      by (rule colliding_mono) (auto simp add: opening_pres_def honest_pres_def)
    then show ?thesis ..
  next
    assume "H (opening_leaf ox) = leaves me ts sd ! ?i"
    then have e: "H (opening_leaf ox) = H (leaf_pre me (ts ! ?i) (sd ?i))" using i by (simp add: leaves_def)
    show ?thesis
    proof (cases "opening_leaf ox = leaf_pre me (ts ! ?i) (sd ?i)")
      case True
      then show ?thesis using i by (simp add: opening_leaf_def leaf_pre_def)
    next
      case False
      have oin: "opening_leaf ox \<in> set (opening_pres ox)" by (simp add: opening_pres_def)
      have "colliding (opening_pres ox) (honest_pres me ts sd)"
        by (rule collidingI[OF oin honest_pres_mem(3)[where sd=sd and me=me, OF i] False e])
      then show ?thesis ..
    qed
  qed
qed

text \<open>A release that verifies against an honest record carries the honest seed of its slot,
  or yields a collision.\<close>

lemma honest_release:
  assumes "verify_opening (commitment me ts sd) (opening_of r)"
  shows "colliding (release_pres r) (honest_pres me ts sd)
       \<or> (r_index r < length ts \<and> r_tag r = ts ! r_index r \<and> r_seed r = sd (r_index r)
          \<and> r_key_hash r = H (PKey (K.kem_pk (sd (r_index r)))))"
proof -
  let ?i = "r_index r"
  from honest_opening[OF assms]
  show ?thesis
  proof
    assume "colliding (opening_pres (opening_of r)) (honest_pres me ts sd)"
    then have "colliding (release_pres r) (honest_pres me ts sd)"
      by (rule colliding_mono) (auto simp add: release_pres_def)
    then show ?thesis ..
  next
    assume "o_index (opening_of r) < length ts \<and> o_tag (opening_of r) = ts ! o_index (opening_of r)
          \<and> o_seed_hash (opening_of r) = H (PSeed (sd (o_index (opening_of r))))
          \<and> o_key_hash (opening_of r) = H (PKey (K.kem_pk (sd (o_index (opening_of r)))))"
    then have i: "?i < length ts" and t: "r_tag r = ts ! ?i"
      and s: "H (PSeed (r_seed r)) = H (PSeed (sd ?i))" and kh: "r_key_hash r = H (PKey (K.kem_pk (sd ?i)))"
      by (simp_all add: opening_of_def)
    show ?thesis
    proof (cases "r_seed r = sd ?i")
      case True
      then show ?thesis using i t kh by simp
    next
      case False
      have sin: "PSeed (r_seed r) \<in> set (release_pres r)" by (simp add: release_pres_def)
      have sne: "PSeed (r_seed r) \<noteq> PSeed (sd ?i)" using False by simp
      have "colliding (release_pres r) (honest_pres me ts sd)"
        by (rule collidingI[OF sin honest_pres_mem(1)[where sd=sd and me=me, OF i] sne s])
      then show ?thesis ..
    qed
  qed
qed

text \<open>Evidence soundness, deterministic part. Against an honest record, valid evidence yields
  a collision between a preimage the verifier hashed and one the member hashed, unless it is an
  equivocation that carries the honest seeds of two conflicting slots. There is no valid
  DuplicateSlot and no valid FraudProof against an honest member without a collision.\<close>

theorem evidence_sound:
  assumes d: "distinct ts" and v: "valid_evidence (commitment me ts sd) evd"
  shows "colliding (evidence_pres evd) (honest_pres me ts sd)
       \<or> (\<exists>a b i j. evd = Equivocation a b \<and> i < length ts \<and> j < length ts \<and> conflicts (ts ! i) (ts ! j)
            \<and> r_tag a = ts ! i \<and> r_tag b = ts ! j \<and> r_seed a = sd i \<and> r_seed b = sd j)"
proof (cases evd)
  case (Equivocation a b)
  from v Equivocation have va: "verify_opening (commitment me ts sd) (opening_of a)"
    and vb: "verify_opening (commitment me ts sd) (opening_of b)" and c: "conflicts (r_tag a) (r_tag b)"
    by simp_all
  show ?thesis
  proof (cases "colliding (release_pres a) (honest_pres me ts sd) \<or> colliding (release_pres b) (honest_pres me ts sd)")
    case True
    then have "colliding (evidence_pres evd) (honest_pres me ts sd)"
      unfolding Equivocation by (auto elim!: colliding_mono)
    then show ?thesis ..
  next
    case False
    with honest_release[OF va] honest_release[OF vb]
    have "r_index a < length ts \<and> r_tag a = ts ! r_index a \<and> r_seed a = sd (r_index a)"
      "r_index b < length ts \<and> r_tag b = ts ! r_index b \<and> r_seed b = sd (r_index b)" by auto
    then show ?thesis using c Equivocation by (intro disjI2 exI[of _ a] exI[of _ b] exI[of _ "r_index a"] exI[of _ "r_index b"]) simp
  qed
next
  case (Duplicate_Slot a b)
  from v Duplicate_Slot have va: "verify_opening (commitment me ts sd) a"
    and vb: "verify_opening (commitment me ts sd) b" and t: "o_tag a = o_tag b" and ne: "o_index a \<noteq> o_index b"
    by simp_all
  have "colliding (opening_pres a) (honest_pres me ts sd) \<or> colliding (opening_pres b) (honest_pres me ts sd)"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    with honest_opening[OF va] honest_opening[OF vb]
    have "o_index a < length ts" "o_tag a = ts ! o_index a" "o_index b < length ts" "o_tag b = ts ! o_index b"
      by auto
    with t d have "o_index a = o_index b" by (simp add: nth_eq_iff_index_eq)
    with ne show False by simp
  qed
  then have "colliding (evidence_pres evd) (honest_pres me ts sd)"
    unfolding Duplicate_Slot by (auto elim!: colliding_mono)
  then show ?thesis ..
next
  case (Fraud_Proof r)
  from v Fraud_Proof have vr: "verify_opening (commitment me ts sd) (opening_of r)"
    and f: "H (PKey (K.kem_pk (r_seed r))) \<noteq> r_key_hash r" by simp_all
  from honest_release[OF vr] f have "colliding (release_pres r) (honest_pres me ts sd)" by auto
  then show ?thesis unfolding Fraud_Proof by simp
qed

end

section \<open>The framing game\<close>

text \<open>
  One honest member with n committed tags. Its seeds are independent and fresh (in the code they
  are outputs of the member's GGM tree; that step is a PRF assumption on the tree and is not
  part of this theorem). The adversary sees everything the member publishes: for every slot
  the public key and the seed hash (hence every leaf, the root and every path). It then names
  the set R of slots the member releases, which must respect the release rule: no two
  conflicting tags (an honest operator releases one outcome per lane). It receives those
  seeds and outputs evidence. It wins if the evidence verifies against the member's record.
\<close>

locale framing = evidence seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen H conflicts
  for seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and H :: "('mem, 'tag, 'seed, 'pk, 'd) pre \<Rightarrow> 'd"
    and conflicts :: "'tag \<Rightarrow> 'tag \<Rightarrow> bool"
  +
  fixes me :: 'mem and ts :: "'tag list"
  assumes distinct_ts: "distinct ts"
    and lossless_seed_gen: "lossless_spmf seed_gen"
begin

abbreviation n :: nat where "n \<equiv> length ts"

definition pubs :: "(nat \<Rightarrow> 'seed) \<Rightarrow> ('d \<times> 'pk) list" where
  "pubs sd = map (\<lambda>i. (H (PSeed (sd i)), K.kem_pk (sd i))) [0..<n]"

definition rels :: "(nat \<Rightarrow> 'seed) \<Rightarrow> nat set \<Rightarrow> 'seed option list" where
  "rels sd R = map (\<lambda>i. if i \<in> R then Some (sd i) else None) [0..<n]"

definition release_rule :: "nat set \<Rightarrow> bool" where
  "release_rule R \<longleftrightarrow> (\<forall>i\<in>R. \<forall>j\<in>R. i < n \<and> j < n \<longrightarrow> \<not> conflicts (ts ! i) (ts ! j))"

definition frame_exp :: "(('d \<times> 'pk) list \<Rightarrow> (nat set \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'seed option list \<Rightarrow> ('mem, 'tag, 'seed, 'd) evidence spmf)
    \<Rightarrow> ((nat \<Rightarrow> 'seed) \<times> nat set \<times> ('mem, 'tag, 'seed, 'd) evidence) spmf" where
  "frame_exp \<A>1 \<A>2 =
     bind_spmf (sampf (\<lambda>_. seed_gen) [0..<n]) (\<lambda>sd.
     bind_spmf (\<A>1 (pubs sd)) (\<lambda>(R, st).
     bind_spmf (\<A>2 st (rels sd R)) (\<lambda>evd. return_spmf (sd, R, evd))))"

definition frame_win :: "(nat \<Rightarrow> 'seed) \<times> nat set \<times> ('mem, 'tag, 'seed, 'd) evidence \<Rightarrow> bool" where
  "frame_win = (\<lambda>(sd, R, evd). release_rule R \<and> valid_evidence (commitment me ts sd) evd)"

definition frame_game :: "(('d \<times> 'pk) list \<Rightarrow> (nat set \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'seed option list \<Rightarrow> ('mem, 'tag, 'seed, 'd) evidence spmf) \<Rightarrow> bool spmf" where
  "frame_game \<A>1 \<A>2 = map_spmf frame_win (frame_exp \<A>1 \<A>2)"

text \<open>Reduction to collision resistance: run the game, search the two explicit preimage lists
  for a colliding pair.\<close>

definition find_collision :: "('mem, 'tag, 'seed, 'pk, 'd) pre list \<Rightarrow> ('mem, 'tag, 'seed, 'pk, 'd) pre list
    \<Rightarrow> (('mem, 'tag, 'seed, 'pk, 'd) pre \<times> ('mem, 'tag, 'seed, 'pk, 'd) pre) option" where
  "find_collision xs ys = find (\<lambda>(x, y). x \<noteq> y \<and> H x = H y) (List.product xs ys)"

lemma find_collision_Some:
  assumes "colliding xs ys"
  shows "\<exists>z. find_collision xs ys = Some z \<and> (case z of (x, y) \<Rightarrow> x \<noteq> y \<and> H x = H y)"
proof -
  from assms obtain x y where "x \<in> set xs" "y \<in> set ys" "x \<noteq> y" "H x = H y"
    unfolding colliding_def by blast
  then have "\<exists>z\<in>set (List.product xs ys). (case z of (x, y) \<Rightarrow> x \<noteq> y \<and> H x = H y)"
    by (intro bexI[of _ "(x, y)"]) auto
  then have "find_collision xs ys \<noteq> None" by (auto simp add: find_collision_def find_None_iff)
  then obtain z where z: "find_collision xs ys = Some z" by auto
  then have "(case z of (x, y) \<Rightarrow> x \<noteq> y \<and> H x = H y)" by (auto simp add: find_collision_def find_Some_iff)
  with z show ?thesis by blast
qed

definition cr_red :: "(('d \<times> 'pk) list \<Rightarrow> (nat set \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'seed option list \<Rightarrow> ('mem, 'tag, 'seed, 'd) evidence spmf)
    \<Rightarrow> (('mem, 'tag, 'seed, 'pk, 'd) pre \<times> ('mem, 'tag, 'seed, 'pk, 'd) pre) spmf" where
  "cr_red \<A>1 \<A>2 = bind_spmf (frame_exp \<A>1 \<A>2)
     (\<lambda>z. return_pmf (case z of (sd, R, evd) \<Rightarrow> find_collision (evidence_pres evd) (honest_pres me ts sd)))"

text \<open>One-wayness of a slot commitment: from the seed hash and the public key of a fresh seed,
  find that seed.\<close>

definition ow_game :: "('d \<times> 'pk \<Rightarrow> 'seed spmf) \<Rightarrow> bool spmf" where
  "ow_game \<B> = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (\<B> (H (PSeed \<sigma>), K.kem_pk \<sigma>)) (\<lambda>\<sigma>'. return_spmf (\<sigma>' = \<sigma>)))"

definition ow_adv :: "('d \<times> 'pk \<Rightarrow> 'seed spmf) \<Rightarrow> real" where
  "ow_adv \<B> = spmf (ow_game \<B>) True"

text \<open>Reduction to one-wayness for slot i: plant the challenge at slot i, fail if the adversary
  asks for that slot's seed, and return the seed the equivocation carries for tag i.\<close>

definition target_seed :: "nat \<Rightarrow> ('mem, 'tag, 'seed, 'd) evidence \<Rightarrow> 'seed option" where
  "target_seed i evd = (case evd of
     Equivocation a b \<Rightarrow> if r_tag a = ts ! i then Some (r_seed a) else if r_tag b = ts ! i then Some (r_seed b) else None
   | _ \<Rightarrow> None)"

definition ow_red :: "nat \<Rightarrow> (('d \<times> 'pk) list \<Rightarrow> (nat set \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'seed option list \<Rightarrow> ('mem, 'tag, 'seed, 'd) evidence spmf)
    \<Rightarrow> 'd \<times> 'pk \<Rightarrow> 'seed spmf" where
  "ow_red i \<A>1 \<A>2 y =
     bind_spmf (sampf (\<lambda>_. seed_gen) [0..<n]) (\<lambda>sd.
     bind_spmf (\<A>1 ((pubs sd)[i := y])) (\<lambda>x.
       if i \<in> fst x then return_pmf None
       else bind_spmf (\<A>2 (snd x) (rels sd (fst x))) (\<lambda>evd. return_pmf (target_seed i evd))))"

lemma pubs_upd: "i < n \<Longrightarrow> pubs (sd(i := \<sigma>)) = (pubs sd)[i := (H (PSeed \<sigma>), K.kem_pk \<sigma>)]"
  by (auto simp add: pubs_def intro!: nth_equalityI)

lemma ow_step:
  assumes i: "i < n"
  shows "spmf (map_spmf (\<lambda>(sd, R, evd). i \<notin> R \<and> target_seed i evd = Some (sd i)) (frame_exp \<A>1 \<A>2)) True
       \<le> ow_adv (ow_red i \<A>1 \<A>2)"
proof -
  have ii: "i \<in> set [0..<n]" using i by simp
  have e1: "frame_exp \<A>1 \<A>2 = bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. seed_gen) [0..<n]) (\<lambda>sd.
      bind_spmf (\<A>1 (pubs (sd(i := \<sigma>)))) (\<lambda>(R, st).
      bind_spmf (\<A>2 st (rels (sd(i := \<sigma>)) R)) (\<lambda>evd. return_spmf (sd(i := \<sigma>), R, evd)))))"
    unfolding frame_exp_def by (rule sampf_update_bind[where f="\<lambda>_. seed_gen" and j=i, OF lossless_seed_gen ii])
  have pw: "spmf (bind_spmf (\<A>2 st (rels (sd(i := \<sigma>)) R)) (\<lambda>evd. return_spmf (i \<notin> R \<and> target_seed i evd = Some \<sigma>))) True
      \<le> spmf (bind_spmf (if i \<in> R then return_pmf None else bind_spmf (\<A>2 st (rels sd R)) (\<lambda>evd. return_pmf (target_seed i evd)))
                (\<lambda>\<sigma>'. return_spmf (\<sigma>' = \<sigma>))) True" for \<sigma> sd R st
  proof (cases "i \<in> R")
    case True
    have "spmf (bind_spmf (\<A>2 st (rels (sd(i := \<sigma>)) R)) (\<lambda>evd. return_spmf (i \<notin> R \<and> target_seed i evd = Some \<sigma>))) True \<le> 0"
      by (rule spmf_bind_le_const) (simp_all add: True)
    then show ?thesis using True by simp
  next
    case False
    have r: "rels (sd(i := \<sigma>)) R = rels sd R" using False by (auto simp add: rels_def)
    have "spmf (bind_spmf (\<A>2 st (rels sd R)) (\<lambda>evd. return_spmf (target_seed i evd = Some \<sigma>))) True
        \<le> spmf (bind_spmf (\<A>2 st (rels sd R)) (\<lambda>evd. bind_spmf (return_pmf (target_seed i evd)) (\<lambda>\<sigma>'. return_spmf (\<sigma>' = \<sigma>)))) True"
    proof (rule spmf_bind_mono)
      fix evd
      show "spmf (return_spmf (target_seed i evd = Some \<sigma>)) True
          \<le> spmf (bind_spmf (return_pmf (target_seed i evd)) (\<lambda>\<sigma>'. return_spmf (\<sigma>' = \<sigma>))) True"
        by (cases "target_seed i evd") simp_all
    qed
    then show ?thesis using False by (simp add: r bind_spmf_assoc)
  qed
  have "spmf (map_spmf (\<lambda>(sd, R, evd). i \<notin> R \<and> target_seed i evd = Some (sd i)) (frame_exp \<A>1 \<A>2)) True
      = spmf (bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. seed_gen) [0..<n]) (\<lambda>sd.
          bind_spmf (\<A>1 ((pubs sd)[i := (H (PSeed \<sigma>), K.kem_pk \<sigma>)])) (\<lambda>x.
          bind_spmf (\<A>2 (snd x) (rels (sd(i := \<sigma>)) (fst x))) (\<lambda>evd. return_spmf (i \<notin> fst x \<and> target_seed i evd = Some \<sigma>)))))) True"
    unfolding e1 by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc split_def pubs_upd[OF i])
  also have "\<dots> \<le> spmf (bind_spmf seed_gen (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. seed_gen) [0..<n]) (\<lambda>sd.
          bind_spmf (\<A>1 ((pubs sd)[i := (H (PSeed \<sigma>), K.kem_pk \<sigma>)])) (\<lambda>x.
          bind_spmf (if i \<in> fst x then return_pmf None else bind_spmf (\<A>2 (snd x) (rels sd (fst x))) (\<lambda>evd. return_pmf (target_seed i evd)))
            (\<lambda>\<sigma>'. return_spmf (\<sigma>' = \<sigma>)))))) True"
    by (intro spmf_bind_mono pw)
  also have "\<dots> = ow_adv (ow_red i \<A>1 \<A>2)"
    by (simp add: ow_adv_def ow_game_def ow_red_def bind_spmf_assoc)
  finally show ?thesis .
qed

text \<open>Evidence soundness. Framing an honest member that follows the release rule succeeds with
  probability at most: a collision of H (found among preimages the verifier and the member
  hashed), plus, for each slot, inverting that slot's commitment (seed hash and public key).
  The second term is only needed for Equivocation; DuplicateSlot and FraudProof against an
  honest member always yield a collision (@{thm [source] evidence_sound}).\<close>

theorem framing_bound:
  "spmf (frame_game \<A>1 \<A>2) True \<le> cr_adv H (cr_red \<A>1 \<A>2) + (\<Sum>i<n. ow_adv (ow_red i \<A>1 \<A>2))"
proof -
  let ?p = "frame_exp \<A>1 \<A>2"
  let ?Q = "\<lambda>z. case z of (sd, R, evd) \<Rightarrow> colliding (evidence_pres evd) (honest_pres me ts sd)"
  let ?R = "\<lambda>i z. case z of (sd, R, evd) \<Rightarrow> i \<notin> R \<and> target_seed i evd = Some (sd i)"
  have 1: "spmf (map_spmf frame_win ?p) True \<le> spmf (map_spmf ?Q ?p) True + (\<Sum>i<n. spmf (map_spmf (?R i) ?p) True)"
  proof (rule spmf_map_pred_union)
    fix z assume "z \<in> set_spmf ?p" and w: "frame_win z"
    obtain sd R evd where z: "z = (sd, R, evd)" by (cases z)
    from w have rr: "release_rule R" and v: "valid_evidence (commitment me ts sd) evd" by (simp_all add: frame_win_def z)
    from evidence_sound[OF distinct_ts v]
    show "?Q z \<or> (\<exists>i<n. ?R i z)"
    proof
      assume "colliding (evidence_pres evd) (honest_pres me ts sd)"
      then show ?thesis by (simp add: z)
    next
      assume "\<exists>a b i j. evd = Equivocation a b \<and> i < n \<and> j < n \<and> conflicts (ts ! i) (ts ! j)
            \<and> r_tag a = ts ! i \<and> r_tag b = ts ! j \<and> r_seed a = sd i \<and> r_seed b = sd j"
      then obtain a b i j where evd: "evd = Equivocation a b" and ij: "i < n" "j < n" and c: "conflicts (ts ! i) (ts ! j)"
        and ta: "r_tag a = ts ! i" and tb: "r_tag b = ts ! j" and sa: "r_seed a = sd i" and sb: "r_seed b = sd j"
        by blast
      from rr ij c have "i \<notin> R \<or> j \<notin> R" unfolding release_rule_def by blast
      then show ?thesis
      proof
        assume "i \<notin> R"
        then have "?R i z" by (simp add: z evd target_seed_def ta sa)
        then show ?thesis using ij(1) by blast
      next
        assume "j \<notin> R"
        moreover have "ts ! i \<noteq> ts ! j" using c by (rule conflicts_ne)
        ultimately have "?R j z" by (simp add: z evd target_seed_def ta tb sb)
        then show ?thesis using ij(2) by blast
      qed
    qed
  qed
  have 2: "spmf (map_spmf ?Q ?p) True \<le> cr_adv H (cr_red \<A>1 \<A>2)"
    unfolding cr_adv_def cr_game_def cr_red_def
    by (rule spmf_map_pred_le_bind_option) (auto dest: find_collision_Some)
  have 3: "(\<Sum>i<n. spmf (map_spmf (?R i) ?p) True) \<le> (\<Sum>i<n. ow_adv (ow_red i \<A>1 \<A>2))"
    by (rule sum_mono) (simp add: ow_step)
  show ?thesis unfolding frame_game_def using 1 2 3 by linarith
qed

end

end
