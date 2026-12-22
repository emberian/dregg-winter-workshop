theory Route_M_Late_RO
  imports Route_M_Late Secrecy_Adaptive
begin

text \<open>
  Summed release with late corruption, the pad as a random oracle.

  In the code the pad of member j in an order is SHAKE256 over the label
  \<open>pqtr/v2/linear-wrap\<close>, the KEM secret, the order digest and j (\<open>LinearPolicy::pad\<close> in
  src/linear.rs). Here that one hash is a random oracle: for every position j below n a
  uniformly random function g j from (KEM secret, order digest) to a vector of field elements,
  sampled at the start, which every stage of the adversary may evaluate at any point. The
  types of KEM secrets and of order digests are finite (both are 32 bytes in the code), so
  the function is sampled as a whole. Nothing else is idealized: the order digest is a fixed
  function, and the KEM is the locale's.

  The game \<open>lro_game\<close> is \<open>late_game\<close> of theory Route_M_Late with that pad: keys for the
  members outside C; stage 1 sees the keys and names the honest orders; they are sealed;
  stage 2 sees them and fixes the batch; every member that is not corrupted releases its sum.
  Stages 1 and 2 may corrupt a member (\<open>CorQ j\<close>) and get its KEM seed as long as the
  corrupted members stay below t. Stage 3 sees the sums; a corruption query of stage 3 is
  refused. All three stages query the pad (\<open>PadQ k d j\<close>).

  This theory has the game, its form \<open>gbody\<close> with the oracle, the sealing and the release as
  parameters, the step that cuts a run by a property of the final oracle state
  (\<open>gbody_cut\<close>), and the decapsulation-failure hop (\<open>hop_fail_ro\<close>).
\<close>

section \<open>Generic steps\<close>

text \<open>A run kept only when the final state has the property is a run of the oracle that stops
  when the property is lost.\<close>

lemma exec_cut:
  fixes Q :: "'s \<Rightarrow> 'c \<Rightarrow> ('r \<times> 's) spmf"
  assumes sticky: "\<And>s x y s'. \<not> gd s \<Longrightarrow> (y, s') \<in> set_spmf (Q s x) \<Longrightarrow> \<not> gd s'"
  shows "bind_spmf (exec_gpv Q A s) (\<lambda>z. if gd (snd z) then F z else return_pmf None)
       = (if gd s then bind_spmf (exec_gpv (\<lambda>s x. bind_spmf (Q s x) (keep (\<lambda>(y, s'). gd s'))) A s) F else return_pmf None)"
proof (cases "gd s")
  case True
  have e: "exec_gpv (\<lambda>s x. bind_spmf (Q s x) (keep (\<lambda>(y, s'). gd s'))) A s = exec_gpv Q A s \<bind> keep (\<lambda>(a, s'). \<not> \<not> gd s')"
  proof (rule exec_gpv_stop[where bad = "\<lambda>s. \<not> gd s"])
    show "Q s x \<bind> keep (\<lambda>(y, s'). gd s') = Q s x \<bind> keep (\<lambda>(y, s'). \<not> \<not> gd s')" for s x by simp
    show "\<not> gd s'" if "\<not> gd s" "(y, s') \<in> set_spmf (Q s x)" for s x y s' using that by (rule sticky)
    show "\<not> \<not> gd s" using True by simp
  qed
  show ?thesis unfolding e using True by (simp add: bind_spmf_assoc keep_bind split_def)
next
  case False
  interpret I: callee_invariant_on Q "\<lambda>s. \<not> gd s" \<I>_full
  proof (unfold_locales, goal_cases)
    case (1 s x y s')
    then show ?case using sticky by blast
  next
    case 2
    show ?case by simp
  qed
  have "bind_spmf (exec_gpv Q A s) (\<lambda>z. if gd (snd z) then F z else return_pmf None)
      = bind_spmf (exec_gpv Q A s) (\<lambda>_. return_pmf None)"
  proof (rule bind_spmf_cong[OF refl])
    fix z assume z: "z \<in> set_spmf (exec_gpv Q A s)"
    have zz: "(fst z, snd z) \<in> set_spmf (exec_gpv Q A s)" using z by simp
    have "\<not> gd (snd z)" by (rule I.exec_gpv_invariant[OF zz]) (simp_all add: False)
    then show "(if gd (snd z) then F z else return_pmf None) = return_pmf None" by simp
  qed
  then show ?thesis using False by simp
qed

text \<open>A uniform sample of a finite type is invariant under an involution; so the first
  component of an involution of a uniform pair is uniform.\<close>

lemma uniform_involution:
  fixes \<Psi> :: "'a::finite \<Rightarrow> 'a"
  assumes inv: "\<And>x. \<Psi> (\<Psi> x) = x"
  shows "map_spmf \<Psi> (spmf_of_set UNIV) = spmf_of_set UNIV"
proof -
  have inj: "inj_on \<Psi> UNIV" by (rule inj_on_inverseI[where g = \<Psi>]) (rule inv)
  have "x \<in> \<Psi> ` UNIV" for x by (rule image_eqI[where x = "\<Psi> x"]) (simp_all add: inv)
  then have surj: "\<Psi> ` UNIV = UNIV" by blast
  show ?thesis by (simp add: map_spmf_of_set_inj_on[OF inj] surj)
qed

lemma resample_fst:
  fixes \<Psi> :: "'a::finite \<times> 'b::finite \<Rightarrow> 'a \<times> 'b" and F :: "'a \<Rightarrow> 'z spmf"
  assumes inv: "\<And>x. \<Psi> (\<Psi> x) = x"
  shows "bind_spmf (spmf_of_set UNIV) (\<lambda>a. bind_spmf (spmf_of_set UNIV) (\<lambda>b. F (fst (\<Psi> (a, b)))))
       = bind_spmf (spmf_of_set UNIV) F"
proof -
  let ?A = "spmf_of_set (UNIV :: 'a set)" and ?B = "spmf_of_set (UNIV :: 'b set)"
  have llB: "lossless_spmf ?B" by simp
  have P: "pair_spmf ?A ?B = spmf_of_set UNIV" by (simp add: pair_spmf_of_set)
  have m: "map_spmf \<Psi> (pair_spmf ?A ?B) = pair_spmf ?A ?B" unfolding P by (rule uniform_involution) (rule inv)
  have "bind_spmf ?A (\<lambda>a. bind_spmf ?B (\<lambda>b. F (fst (\<Psi> (a, b))))) = bind_spmf (pair_spmf ?A ?B) (\<lambda>x. F (fst (\<Psi> x)))"
    by (simp add: pair_spmf_alt_def bind_spmf_assoc)
  also have "\<dots> = bind_spmf (map_spmf \<Psi> (pair_spmf ?A ?B)) (\<lambda>x. F (fst x))" by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf (pair_spmf ?A ?B) (\<lambda>x. F (fst x))" by (simp only: m)
  also have "\<dots> = bind_spmf ?A F"
    by (simp add: pair_spmf_alt_def bind_spmf_assoc bind_spmf_const lossless_weight_spmfD[OF llB])
  finally show ?thesis .
qed

text \<open>Two independent uniform functions, one read where P holds and the other elsewhere, are
  one uniform function.\<close>

definition mrg2 :: "('x \<Rightarrow> bool) \<Rightarrow> ('x \<Rightarrow> 'y) \<Rightarrow> ('x \<Rightarrow> 'y) \<Rightarrow> 'x \<Rightarrow> 'y" where
  "mrg2 P a b = (\<lambda>x. if P x then a x else b x)"

lemma mrg2_inv: "mrg2 P (mrg2 P a b) (mrg2 P b a) = a" "mrg2 P (mrg2 P b a) (mrg2 P a b) = b"
  by (auto simp add: mrg2_def fun_eq_iff)

lemma uniform_merge:
  fixes F :: "('x::finite \<Rightarrow> 'y::finite) \<Rightarrow> 'z spmf"
  shows "bind_spmf (spmf_of_set UNIV) (\<lambda>a. bind_spmf (spmf_of_set UNIV) (\<lambda>b. F (mrg2 P a b))) = bind_spmf (spmf_of_set UNIV) F"
proof -
  define \<Psi> :: "('x \<Rightarrow> 'y) \<times> ('x \<Rightarrow> 'y) \<Rightarrow> ('x \<Rightarrow> 'y) \<times> ('x \<Rightarrow> 'y)" where "\<Psi> x = (mrg2 P (fst x) (snd x), mrg2 P (snd x) (fst x))" for x
  have inv: "\<Psi> (\<Psi> x) = x" for x by (simp add: \<Psi>_def mrg2_inv)
  have f: "fst (\<Psi> (a, b)) = mrg2 P a b" for a b by (simp add: \<Psi>_def)
  show ?thesis using resample_fst[where \<Psi> = \<Psi> and F = F, OF inv] unfolding f .
qed

lemma sampf_merge:
  fixes F :: "('i \<Rightarrow> 'x::finite \<Rightarrow> 'y::finite) \<Rightarrow> 'z spmf"
  shows "bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) xs) (\<lambda>a. bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) xs)
           (\<lambda>b. F (\<lambda>j. mrg2 (P j) (a j) (b j))))
       = bind_spmf (sampf (\<lambda>_. spmf_of_set UNIV) xs) F"
proof (induction xs arbitrary: F)
  case Nil
  show ?case by (simp add: mrg2_def)
next
  case (Cons x xs)
  let ?U = "spmf_of_set (UNIV :: ('x \<Rightarrow> 'y) set)"
  let ?S = "sampf (\<lambda>_. ?U) xs"
  let ?M = "\<lambda>(a :: 'i \<Rightarrow> 'x \<Rightarrow> 'y) b. (\<lambda>j. mrg2 (P j) (a j) (b j))"
  have u: "(\<lambda>j. mrg2 (P j) ((a(x := ya)) j) ((b(x := yb)) j)) = (?M a b)(x := mrg2 (P x) ya yb)" for a b ya yb
    by (auto simp add: fun_eq_iff)
  have "bind_spmf (sampf (\<lambda>_. ?U) (x # xs)) (\<lambda>a. bind_spmf (sampf (\<lambda>_. ?U) (x # xs)) (\<lambda>b. F (?M a b)))
      = bind_spmf ?U (\<lambda>ya. bind_spmf ?S (\<lambda>a. bind_spmf ?U (\<lambda>yb. bind_spmf ?S (\<lambda>b. F ((?M a b)(x := mrg2 (P x) ya yb))))))"
    by (simp only: sampf.simps bind_spmf_assoc return_bind_spmf u)
  also have "\<dots> = bind_spmf ?U (\<lambda>ya. bind_spmf ?U (\<lambda>yb. bind_spmf ?S (\<lambda>a. bind_spmf ?S (\<lambda>b. F ((?M a b)(x := mrg2 (P x) ya yb))))))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf ?U (\<lambda>y. bind_spmf ?S (\<lambda>a. bind_spmf ?S (\<lambda>b. F ((?M a b)(x := y)))))"
    by (rule uniform_merge[where F = "\<lambda>y. bind_spmf ?S (\<lambda>a. bind_spmf ?S (\<lambda>b. F ((?M a b)(x := y))))" and P = "P x"])
  also have "\<dots> = bind_spmf ?U (\<lambda>y. bind_spmf ?S (\<lambda>h. F (h(x := y))))"
  proof (rule bind_spmf_cong[OF refl])
    fix y
    show "bind_spmf ?S (\<lambda>a. bind_spmf ?S (\<lambda>b. F ((?M a b)(x := y)))) = bind_spmf ?S (\<lambda>h. F (h(x := y)))"
      by (rule Cons.IH[where F = "\<lambda>h. F (h(x := y))"])
  qed
  also have "\<dots> = bind_spmf (sampf (\<lambda>_. ?U) (x # xs)) F"
    by (simp only: sampf.simps bind_spmf_assoc return_bind_spmf)
  finally show ?case .
qed

text \<open>An outcome is good or not: the probability splits.\<close>

lemma spmf_ok_split:
  "spmf (map_spmf f p) True
     \<le> spmf (bind_spmf p (\<lambda>x. if ok x then return_spmf (f x) else return_pmf None)) True + spmf (map_spmf (\<lambda>x. \<not> ok x) p) True"
proof -
  have "spmf (bind_spmf p (\<lambda>x. return_spmf (f x))) True
      \<le> spmf (bind_spmf p (\<lambda>x. if ok x then return_spmf (f x) else return_pmf None)) True
        + spmf (bind_spmf p (\<lambda>x. return_spmf (\<not> ok x))) True"
  proof (rule spmf_bind_le_add)
    fix x
    show "spmf (return_spmf (f x)) True
        \<le> spmf (if ok x then return_spmf (f x) else return_pmf None) True + spmf (return_spmf (\<not> ok x)) True"
      by (cases "ok x"; cases "f x") simp_all
  qed
  then show ?thesis by (simp add: map_spmf_conv_bind_spmf)
qed

lemma spmf_ok_le:
  "spmf (bind_spmf p (\<lambda>x. if ok x then return_spmf (f x) else return_pmf None)) True \<le> spmf (map_spmf f p) True"
  unfolding map_spmf_conv_bind_spmf by (rule spmf_bind_mono) simp

text \<open>Two games that are binds over the same two samples and agree outside an event of the
  samples.\<close>

lemma bind2_bad:
  assumes "\<And>x y. x \<in> set_spmf p \<Longrightarrow> y \<in> set_spmf q \<Longrightarrow> \<not> bad x y \<Longrightarrow> f x y = g x y"
  shows "\<bar>spmf (bind_spmf p (\<lambda>x. bind_spmf q (f x))) True - spmf (bind_spmf p (\<lambda>x. bind_spmf q (g x))) True\<bar>
       \<le> spmf (bind_spmf p (\<lambda>x. map_spmf (bad x) q)) True"
proof -
  have "\<bar>spmf (bind_spmf (pair_spmf p q) (\<lambda>z. f (fst z) (snd z))) True - spmf (bind_spmf (pair_spmf p q) (\<lambda>z. g (fst z) (snd z))) True\<bar>
      \<le> spmf (map_spmf (\<lambda>z. bad (fst z) (snd z)) (pair_spmf p q)) True"
    by (rule bind_bad) (use assms in auto)
  then show ?thesis by (simp add: pair_spmf_alt_def bind_spmf_assoc map_spmf_conv_bind_spmf)
qed

text \<open>An event implied by an event of the first two samples.\<close>

lemma marg2_le:
  assumes imp: "\<And>x y r. x \<in> set_spmf p \<Longrightarrow> y \<in> set_spmf q \<Longrightarrow> r \<in> set_spmf (R x y) \<Longrightarrow> E x y r \<Longrightarrow> E0 x y"
  shows "spmf (bind_spmf p (\<lambda>x. bind_spmf q (\<lambda>y. map_spmf (E x y) (R x y)))) True \<le> spmf (bind_spmf p (\<lambda>x. map_spmf (E0 x) q)) True"
proof (rule spmf_bind_mono)
  fix x assume x: "x \<in> set_spmf p"
  have pw: "spmf (map_spmf (E x y) (R x y)) True \<le> spmf (return_spmf (E0 x y)) True" if y: "y \<in> set_spmf q" for y
  proof (cases "E0 x y")
    case True
    then show ?thesis by (simp add: pmf_le_1)
  next
    case False
    have "map_spmf (E x y) (R x y) = map_spmf (\<lambda>_. False) (R x y)"
      by (rule map_spmf_cong[OF refl]) (use imp[OF x y] False in auto)
    then show ?thesis by (simp add: spmf_map vimage_def)
  qed
  have "spmf (bind_spmf q (\<lambda>y. map_spmf (E x y) (R x y))) True \<le> spmf (bind_spmf q (\<lambda>y. return_spmf (E0 x y))) True"
    by (rule spmf_bind_mono) (rule pw)
  then show "spmf (bind_spmf q (\<lambda>y. map_spmf (E x y) (R x y))) True \<le> spmf (map_spmf (E0 x) q) True"
    by (simp add: map_spmf_conv_bind_spmf)
qed

lemma commute3g:
  "bind_spmf a (\<lambda>x. bind_spmf b (\<lambda>y. bind_spmf c (\<lambda>z. h x y z)))
   = bind_spmf b (\<lambda>y. bind_spmf c (\<lambda>z. bind_spmf a (\<lambda>x. h x y z)))"
proof -
  have "bind_spmf a (\<lambda>x. bind_spmf b (\<lambda>y. bind_spmf c (\<lambda>z. h x y z)))
      = bind_spmf b (\<lambda>y. bind_spmf a (\<lambda>x. bind_spmf c (\<lambda>z. h x y z)))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf b (\<lambda>y. bind_spmf c (\<lambda>z. bind_spmf a (\<lambda>x. h x y z)))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  finally show ?thesis .
qed

lemma commute22:
  "bind_spmf p (\<lambda>x. bind_spmf (q x) (\<lambda>y. bind_spmf r (\<lambda>z. bind_spmf s (\<lambda>w. f x y z w))))
   = bind_spmf r (\<lambda>z. bind_spmf s (\<lambda>w. bind_spmf p (\<lambda>x. bind_spmf (q x) (\<lambda>y. f x y z w))))"
proof -
  have "bind_spmf p (\<lambda>x. bind_spmf (q x) (\<lambda>y. bind_spmf r (\<lambda>z. bind_spmf s (\<lambda>w. f x y z w))))
      = bind_spmf p (\<lambda>x. bind_spmf r (\<lambda>z. bind_spmf s (\<lambda>w. bind_spmf (q x) (\<lambda>y. f x y z w))))"
    by (rule bind_spmf_cong[OF refl]) (rule commute3g)
  also have "\<dots> = bind_spmf r (\<lambda>z. bind_spmf s (\<lambda>w. bind_spmf p (\<lambda>x. bind_spmf (q x) (\<lambda>y. f x y z w))))"
    by (rule commute3g)
  finally show ?thesis .
qed

section \<open>Queries and answers\<close>

text \<open>A pad query names a KEM secret, an order digest and a position; a corruption query names
  a member.\<close>

datatype ('k, 'd) sumq = PadQ 'k 'd nat | CorQ nat
datatype ('v, 's) sumr = PadR 'v | CorR "'s option"

fun is_padq :: "('k, 'd) sumq \<Rightarrow> bool" where
  "is_padq (PadQ k d j) = True" | "is_padq (CorQ j) = False"

text \<open>The parts of an outcome (guess, stage-1 output, sealed orders, batch, oracle state).\<close>

definition rst :: "'a \<times> 'b \<times> 'c \<times> 'd \<times> 'e \<Rightarrow> 'e" where "rst r = snd (snd (snd (snd r)))"
definition rbt :: "'a \<times> 'b \<times> 'c \<times> 'd \<times> 'e \<Rightarrow> 'd" where "rbt r = fst (snd (snd (snd r)))"
definition ros :: "'a \<times> 'b \<times> 'c \<times> 'd \<times> 'e \<Rightarrow> 'c" where "ros r = fst (snd (snd r))"

lemma rparts [simp]: "rst (a, b, c, d, e) = e" "rbt (a, b, c, d, e) = d" "ros (a, b, c, d, e) = c"
  by (simp_all add: rst_def rbt_def ros_def)

section \<open>The game\<close>

locale route_m_ro =
  route_m_late pt n t seed_gen kem_keygen coin_gen encaps_det decaps kem_key_gen digest "\<lambda>_ _ _. 0" C N
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and n t :: nat
    and seed_gen :: "'seed spmf"
    and kem_keygen :: "'seed \<Rightarrow> 'pk \<times> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'pk \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k::finite"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and digest :: "('h \<times> ('m::finite \<Rightarrow> 'f)) \<times> 'kc list \<Rightarrow> 'd::finite"
    and C :: "nat set"
    and N :: nat
begin

text \<open>The locale is \<open>route_m_late\<close> with finite types for KEM secrets and order digests. The pad
  function of \<open>route_m\<close> is set to zero and is not used below: pads come from the sampled
  function g, and only the definitions of \<open>route_m\<close> that do not mention its pad are used
  (\<open>mko\<close>, \<open>valid\<close>, \<open>Hset\<close>, \<open>chal\<close>, \<open>fi\<close>, the batch rule, the two KEM probabilities).\<close>

text \<open>The random oracle: one uniform function per position.\<close>

definition gsamp :: "(nat \<Rightarrow> 'k \<times> 'd \<Rightarrow> 'm \<Rightarrow> 'f) spmf" where
  "gsamp = sampf (\<lambda>_. spmf_of_set UNIV) [0..<n]"

lemma ll_gsamp: "lossless_spmf gsamp"
  unfolding gsamp_def by (rule lossless_sampf) simp

text \<open>The oracle of the adversary. The state is the set of corrupted members and a record of
  the pad queries (position, secret), which the game's output does not depend on. A pad query
  at a position below n is answered with g; at another position (which the scheme never
  uses) with zero. A corruption query is answered with the member's seed if corruption is
  still allowed (\<open>ok\<close>), the member has a key of its own and the corrupted members stay below
  t; otherwise it is refused.\<close>

definition lorc :: "(nat \<Rightarrow> 'k \<times> 'd \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'seed) \<Rightarrow> bool \<Rightarrow> nat set \<times> (nat \<times> 'k) set \<Rightarrow> ('k, 'd) sumq
    \<Rightarrow> (('m \<Rightarrow> 'f, 'seed) sumr \<times> (nat set \<times> (nat \<times> 'k) set)) spmf" where
  "lorc g \<sigma> ok s q = (case q of
       PadQ k d j \<Rightarrow> return_spmf (PadR (if j < n then g j (k, d) else 0), (fst s, insert (j, k) (snd s)))
     | CorQ j \<Rightarrow> (if ok \<and> j < n \<and> j \<notin> C \<and> card (insert j (fst s)) < t
         then return_spmf (CorR (Some (\<sigma> j)), (insert j (fst s), snd s)) else return_spmf (CorR None, s)))"

lemma lossless_lorc: "lossless_spmf (lorc g \<sigma> ok s q)"
  by (cases q) (simp_all add: lorc_def)

lemma lorc_frozen: "(y, s') \<in> set_spmf (lorc g \<sigma> False s q) \<Longrightarrow> fst s' = fst s"
  by (cases q) (auto simp add: lorc_def)

lemma lorc_adm: "(y, s') \<in> set_spmf (lorc g \<sigma> ok s q) \<Longrightarrow> fst s \<in> adm \<Longrightarrow> fst s' \<in> adm"
  by (cases q) (auto simp add: lorc_def adm_def split: if_split_asm)

text \<open>The sealed orders, from the ciphertexts \<open>cs i j\<close> and the pads \<open>pd i j d\<close> as a function of
  the order digest d; a member's sum over a batch, where \<open>dk j c\<close> is the secret member j
  uses for ciphertext c; and the release of the members outside X.\<close>

definition osg where
  "osg b ch \<omega>s cs pd = map (\<lambda>i. mko (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (cs i)
     (\<lambda>j d. share (\<omega>s ! i) j + pd i j d)) [0..<N]"

definition msg :: "(nat \<Rightarrow> 'k \<times> 'd \<Rightarrow> 'm \<Rightarrow> 'f) \<Rightarrow> (nat \<Rightarrow> 'kc \<Rightarrow> 'k) \<Rightarrow> ('h \<times> ('m \<Rightarrow> 'f), 'kc, 'm \<Rightarrow> 'f) order list \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> 'f" where
  "msg g dk bt j = (\<Sum>k<length bt. wsh (bt ! k) j - g j (dk j (B.ct (bt ! k) j), B.odig (bt ! k)))"

definition rlg where
  "rlg g dk bt X = map (\<lambda>j. (j, msg g dk bt j)) (filter (\<lambda>j. j \<notin> X) hm)"

lemma length_osg [simp]: "length (osg b ch \<omega>s cs pd) = N"
  by (simp add: osg_def)

lemma osg_nth: "i < N \<Longrightarrow> osg b ch \<omega>s cs pd ! i = mko (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (cs i)
     (\<lambda>j d. share (\<omega>s ! i) j + pd i j d)"
  by (simp add: osg_def)

lemma osg_ct: "i < N \<Longrightarrow> j < n \<Longrightarrow> B.ct (osg b ch \<omega>s cs pd ! i) j = cs i j"
  by (simp add: osg_nth mko_parts)

lemma osg_head: "i < N \<Longrightarrow> fst (osg b ch \<omega>s cs pd ! i) = (fst ch i, masked (xsel b ch i) (\<omega>s ! i))"
  "i < N \<Longrightarrow> fst (snd (osg b ch \<omega>s cs pd ! i)) = map (cs i) [0..<n]"
  "i < N \<Longrightarrow> B.odig (osg b ch \<omega>s cs pd ! i) = digest ((fst ch i, masked (xsel b ch i) (\<omega>s ! i)), map (cs i) [0..<n])"
  by (simp_all add: osg_nth mko_parts)

lemma msg_cong:
  assumes "\<And>k. k < length bt \<Longrightarrow> g j (dk j (B.ct (bt ! k) j), B.odig (bt ! k)) = g' j (dk' j (B.ct (bt ! k) j), B.odig (bt ! k))"
  shows "msg g dk bt j = msg g' dk' bt j"
  unfolding msg_def by (rule sum.cong[OF refl]) (simp add: assms)

lemma rlg_cong:
  assumes "\<And>j. j \<in> set hm \<Longrightarrow> j \<notin> X \<Longrightarrow> msg g dk bt j = msg g' dk' bt j"
  shows "rlg g dk bt X = rlg g' dk' bt X"
  unfolding rlg_def by (rule map_cong[OF refl]) (simp add: assms)

text \<open>The game with the oracle \<open>O\<close>, the sealing \<open>sl\<close> and the release \<open>rl\<close> as parameters. The
  outcome is the guess, the stage-1 output, the sealed orders, the batch and the final oracle
  state.\<close>

definition gfin where
  "gfin Oc rl A3 ch os z2 = (if valid ch os (fst (fst z2))
     then map_spmf (\<lambda>z3. (fst z3, ch, os, fst (fst z2), snd z3))
        (exec_gpv (Oc False) (A3 (snd (fst z2)) (if B.accepts (fst (fst z2)) then Some (rl ch os (fst (fst z2)) (fst (snd z2))) else None)) (snd z2))
     else return_spmf (False, ch, os, fst (fst z2), snd z2))"

definition gtail where
  "gtail Oc sl rl A2 A3 z1 = bind_spmf (iid N (order_rand (t - 1))) (\<lambda>\<omega>s.
     bind_spmf (exec_gpv (Oc True) (A2 (snd (fst z1)) (sl (fst (fst z1)) \<omega>s)) (snd z1))
       (\<lambda>z2. gfin Oc rl A3 (fst (fst z1)) (sl (fst (fst z1)) \<omega>s) z2))"

definition gbody where
  "gbody Oc sl rl A1 A2 A3 pks = bind_spmf (exec_gpv (Oc True) (A1 pks) (C, {})) (gtail Oc sl rl A2 A3)"

lemma gfin_fst:
  "map_spmf fst (gfin Oc rl A3 ch os z2) = (if valid ch os (fst (fst z2))
     then map_spmf fst (exec_gpv (Oc False) (A3 (snd (fst z2)) (if B.accepts (fst (fst z2)) then Some (rl ch os (fst (fst z2)) (fst (snd z2))) else None)) (snd z2))
     else return_spmf False)"
  by (simp add: gfin_def spmf.map_comp o_def)

lemma gfin_parts:
  assumes "r \<in> set_spmf (gfin Oc rl A3 ch os z2)"
  shows "ros r = os" "rbt r = fst (fst z2)"
  using assms by (auto simp add: gfin_def split: if_split_asm)

text \<open>The sealing with a secret \<open>\<kappa> ch i j\<close> for every pair, and the two ways a member finds its
  secret: by decapsulation, or, for a ciphertext of an honest order, as the secret of that
  order.\<close>

definition slk where
  "slk b g \<sigma> cH cC \<kappa> ch \<omega>s = osg b ch \<omega>s (\<lambda>i j. fst (encf ch \<sigma> cH cC i j)) (\<lambda>i j d. g j (\<kappa> ch i j, d))"

definition kR where "kR \<sigma> cH cC ch i j = snd (encf ch \<sigma> cH cC i j)"

definition dk0 :: "(nat \<Rightarrow> 'seed) \<Rightarrow> nat \<Rightarrow> 'kc \<Rightarrow> 'k" where
  "dk0 \<sigma> j c = decaps (K.kem_sk (\<sigma> j)) c"

definition dk1 where
  "dk1 \<sigma> \<kappa> os j c = (if chal os j c then \<kappa> (fi os j c) j else decaps (K.kem_sk (\<sigma> j)) c)"

definition ssf :: "(nat \<Rightarrow> 'seed) \<Rightarrow> (nat \<times> nat \<Rightarrow> 'coin) \<Rightarrow> nat \<times> nat \<Rightarrow> 'k" where
  "ssf \<sigma> cH p = snd (encaps_det (K.kem_pk (\<sigma> (snd p))) (cH p))"

lemma kR_hm: "j \<in> set hm \<Longrightarrow> kR \<sigma> cH cC ch i j = ssf \<sigma> cH (i, j)"
  by (simp add: kR_def encf_def pkof_def ssf_def set_hm)

lemma slk_ct: "i < N \<Longrightarrow> j \<in> set hm \<Longrightarrow> B.ct (slk b g \<sigma> cH cC \<kappa> ch \<omega>s ! i) j = fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (i, j)))"
  by (simp add: slk_def osg_ct encf_def pkof_def set_hm)

text \<open>The game. \<open>wsh od j\<close> is member j's padded share in order od.\<close>

definition lro_game where
  "lro_game b A1 A2 A3 = do {
     \<sigma> \<leftarrow> sampf (\<lambda>_. seed_gen) hm;
     g \<leftarrow> gsamp;
     ((ch, s1), st1) \<leftarrow> exec_gpv (lorc g \<sigma> True) (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) (C, {});
     cH \<leftarrow> sampf (\<lambda>_. coin_gen) hp;
     cC \<leftarrow> sampf (\<lambda>_. coin_gen) cp;
     \<omega>s \<leftarrow> iid N (order_rand (t - 1));
     let os = map (\<lambda>i. mko (fst ch i, masked (xsel b ch i) (\<omega>s ! i)) (\<lambda>j. fst (encf ch \<sigma> cH cC i j))
                (\<lambda>j d. share (\<omega>s ! i) j + g j (snd (encf ch \<sigma> cH cC i j), d))) [0..<N];
     ((bt, s2), st2) \<leftarrow> exec_gpv (lorc g \<sigma> True) (A2 s1 os) st1;
     if valid ch os bt
     then map_spmf fst (exec_gpv (lorc g \<sigma> False) (A3 s2 (if B.accepts bt
            then Some (map (\<lambda>j. (j, \<Sum>k<length bt. wsh (bt ! k) j - g j (decaps (K.kem_sk (\<sigma> j)) (B.ct (bt ! k) j), B.odig (bt ! k))))
                         (filter (\<lambda>j. j \<notin> fst st2) hm))
            else None)) st2)
     else return_spmf False
   }"

definition lro_adv where
  "lro_adv A1 A2 A3 = \<bar>spmf (lro_game True A1 A2 A3) True - spmf (lro_game False A1 A2 A3) True\<bar>"

text \<open>The same game with the coins drawn first.\<close>

lemma lro_game_gbody:
  "lro_game b A1 A2 A3 = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
     bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g.
       map_spmf fst (gbody (lorc g \<sigma>) (slk b g \<sigma> cH cC (kR \<sigma> cH cC)) (\<lambda>ch os bt X. rlg g (dk0 \<sigma>) bt X) A1 A2 A3 (\<lambda>j. K.kem_pk (\<sigma> j)))))))"
proof -
  define E where "E \<sigma> g = exec_gpv (lorc g \<sigma> True) (A1 (\<lambda>j. K.kem_pk (\<sigma> j))) (C, {})" for \<sigma> g
  define R where "R \<sigma> g z1 cH cC = map_spmf fst (gtail (lorc g \<sigma>) (slk b g \<sigma> cH cC (kR \<sigma> cH cC)) (\<lambda>ch os bt X. rlg g (dk0 \<sigma>) bt X) A2 A3 z1)"
    for \<sigma> g z1 cH cC
  have a: "lro_game b A1 A2 A3 = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf gsamp (\<lambda>g. bind_spmf (E \<sigma> g) (\<lambda>z1.
      bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. R \<sigma> g z1 cH cC)))))"
    unfolding E_def R_def
    by (simp add: lro_game_def gtail_def gfin_fst slk_def osg_def kR_def rlg_def msg_def dk0_def split_def Let_def
        map_bind_spmf o_def bind_spmf_assoc cong: if_cong)
  have b: "bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
     bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g.
       map_spmf fst (gbody (lorc g \<sigma>) (slk b g \<sigma> cH cC (kR \<sigma> cH cC)) (\<lambda>ch os bt X. rlg g (dk0 \<sigma>) bt X) A1 A2 A3 (\<lambda>j. K.kem_pk (\<sigma> j)))))))
     = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC.
        bind_spmf gsamp (\<lambda>g. bind_spmf (E \<sigma> g) (\<lambda>z1. R \<sigma> g z1 cH cC)))))"
    unfolding E_def R_def by (simp add: gbody_def map_bind_spmf o_def)
  show ?thesis unfolding a b by (rule bind_spmf_cong[OF refl]) (rule commute22)
qed

section \<open>Cutting a run by a property of the final oracle state\<close>

definition stk :: "('s \<Rightarrow> bool) \<Rightarrow> (bool \<Rightarrow> 's \<Rightarrow> 'q \<Rightarrow> ('r \<times> 's) spmf) \<Rightarrow> bool" where
  "stk gd Oc \<longleftrightarrow> (\<forall>ok s x y s'. \<not> gd s \<longrightarrow> (y, s') \<in> set_spmf (Oc ok s x) \<longrightarrow> \<not> gd s')"

lemma stkD: "stk gd Oc \<Longrightarrow> \<not> gd s \<Longrightarrow> (y, s') \<in> set_spmf (Oc ok s x) \<Longrightarrow> \<not> gd s'"
  unfolding stk_def by blast

definition stp where
  "stp gd Oc ok = (\<lambda>s q. bind_spmf (Oc ok s q) (keep (\<lambda>(y, s'). gd s')))"

lemma gfin_cut:
  assumes stk: "stk gd Oc"
  shows "bind_spmf (gfin Oc rl A3 ch os z2) (\<lambda>r. if gd (rst r) then F r else return_pmf None)
       = (if gd (snd z2) then bind_spmf (gfin (stp gd Oc) rl A3 ch os z2) F else return_pmf None)"
proof (cases "valid ch os (fst (fst z2))")
  case True
  have st: "\<not> gd s \<Longrightarrow> (y, s') \<in> set_spmf (Oc False s x) \<Longrightarrow> \<not> gd s'" for s x y s' using stk by (rule stkD)
  let ?A = "A3 (snd (fst z2)) (if B.accepts (fst (fst z2)) then Some (rl ch os (fst (fst z2)) (fst (snd z2))) else None)"
  have c: "bind_spmf (exec_gpv (Oc False) ?A (snd z2)) (\<lambda>z. if gd (snd z) then F (fst z, ch, os, fst (fst z2), snd z) else return_pmf None)
      = (if gd (snd z2) then bind_spmf (exec_gpv (\<lambda>s x. bind_spmf (Oc False s x) (keep (\<lambda>(y, s'). gd s'))) ?A (snd z2))
           (\<lambda>z. F (fst z, ch, os, fst (fst z2), snd z)) else return_pmf None)"
    by (rule exec_cut[where Q = "Oc False" and gd = gd, OF st])
  show ?thesis using True c by (simp add: gfin_def stp_def bind_map_spmf o_def)
next
  case False
  then show ?thesis by (simp add: gfin_def)
qed

lemma gtail_cut:
  assumes stk: "stk gd Oc"
  shows "bind_spmf (gtail Oc sl rl A2 A3 z1) (\<lambda>r. if gd (rst r) then F r else return_pmf None)
       = (if gd (snd z1) then bind_spmf (gtail (stp gd Oc) sl rl A2 A3 z1) F else return_pmf None)"
proof -
  have st: "\<not> gd s \<Longrightarrow> (y, s') \<in> set_spmf (Oc True s x) \<Longrightarrow> \<not> gd s'" for s x y s' using stk by (rule stkD)
  let ?R = "iid N (order_rand (t - 1))"
  have in2: "bind_spmf (exec_gpv (Oc True) (A2 (snd (fst z1)) (sl (fst (fst z1)) \<omega>s)) (snd z1))
        (\<lambda>z2. bind_spmf (gfin Oc rl A3 (fst (fst z1)) (sl (fst (fst z1)) \<omega>s) z2) (\<lambda>r. if gd (rst r) then F r else return_pmf None))
      = (if gd (snd z1) then bind_spmf (exec_gpv (stp gd Oc True) (A2 (snd (fst z1)) (sl (fst (fst z1)) \<omega>s)) (snd z1))
        (\<lambda>z2. bind_spmf (gfin (stp gd Oc) rl A3 (fst (fst z1)) (sl (fst (fst z1)) \<omega>s) z2) F) else return_pmf None)" for \<omega>s
    unfolding gfin_cut[OF stk] stp_def[of gd Oc True]
    by (rule exec_cut[where Q = "Oc True" and gd = gd, OF st])
  have "bind_spmf (gtail Oc sl rl A2 A3 z1) (\<lambda>r. if gd (rst r) then F r else return_pmf None)
      = bind_spmf ?R (\<lambda>\<omega>s. bind_spmf (exec_gpv (Oc True) (A2 (snd (fst z1)) (sl (fst (fst z1)) \<omega>s)) (snd z1))
        (\<lambda>z2. bind_spmf (gfin Oc rl A3 (fst (fst z1)) (sl (fst (fst z1)) \<omega>s) z2) (\<lambda>r. if gd (rst r) then F r else return_pmf None)))"
    by (simp add: gtail_def bind_spmf_assoc)
  also have "\<dots> = bind_spmf ?R (\<lambda>\<omega>s. if gd (snd z1) then bind_spmf (exec_gpv (stp gd Oc True) (A2 (snd (fst z1)) (sl (fst (fst z1)) \<omega>s)) (snd z1))
        (\<lambda>z2. bind_spmf (gfin (stp gd Oc) rl A3 (fst (fst z1)) (sl (fst (fst z1)) \<omega>s) z2) F) else return_pmf None)"
    by (simp only: in2)
  also have "\<dots> = (if gd (snd z1) then bind_spmf (gtail (stp gd Oc) sl rl A2 A3 z1) F else return_pmf None)"
    by (simp add: gtail_def bind_spmf_assoc bind_if_out)
  finally show ?thesis .
qed

theorem gbody_cut:
  assumes stk: "stk gd Oc"
  shows "bind_spmf (gbody Oc sl rl A1 A2 A3 pks) (\<lambda>r. if gd (rst r) then F r else return_pmf None)
       = (if gd (C, {}) then bind_spmf (gbody (stp gd Oc) sl rl A1 A2 A3 pks) F else return_pmf None)"
proof -
  have st: "\<not> gd s \<Longrightarrow> (y, s') \<in> set_spmf (Oc True s x) \<Longrightarrow> \<not> gd s'" for s x y s' using stk by (rule stkD)
  have "bind_spmf (gbody Oc sl rl A1 A2 A3 pks) (\<lambda>r. if gd (rst r) then F r else return_pmf None)
      = bind_spmf (exec_gpv (Oc True) (A1 pks) (C, {})) (\<lambda>z1. if gd (snd z1) then bind_spmf (gtail (stp gd Oc) sl rl A2 A3 z1) F else return_pmf None)"
    by (simp only: gbody_def bind_spmf_assoc gtail_cut[OF stk])
  also have "\<dots> = (if gd (C, {}) then bind_spmf (exec_gpv (\<lambda>s x. bind_spmf (Oc True s x) (keep (\<lambda>(y, s'). gd s'))) (A1 pks) (C, {}))
        (\<lambda>z1. bind_spmf (gtail (stp gd Oc) sl rl A2 A3 z1) F) else return_pmf None)"
    by (rule exec_cut[where Q = "Oc True" and gd = gd, OF st])
  also have "\<dots> = (if gd (C, {}) then bind_spmf (gbody (stp gd Oc) sl rl A1 A2 A3 pks) F else return_pmf None)"
    by (simp add: gbody_def bind_spmf_assoc stp_def[of gd Oc True])
  finally show ?thesis .
qed

text \<open>The release only matters where the cut keeps the outcome.\<close>

lemma gfin_cong_cut:
  assumes rl: "valid ch os (fst (fst z2)) \<Longrightarrow> B.accepts (fst (fst z2)) \<Longrightarrow> P \<Longrightarrow> rl ch os (fst (fst z2)) (fst (snd z2)) = rl' ch os (fst (fst z2)) (fst (snd z2))"
    and cut: "\<And>r. r \<in> set_spmf (gfin Oc rl A3 ch os z2) \<union> set_spmf (gfin Oc rl' A3 ch os z2) \<Longrightarrow> \<not> P \<Longrightarrow> F r = return_pmf None"
  shows "bind_spmf (gfin Oc rl A3 ch os z2) F = bind_spmf (gfin Oc rl' A3 ch os z2) F"
proof (cases P)
  case True
  have "gfin Oc rl A3 ch os z2 = gfin Oc rl' A3 ch os z2"
    using rl True by (simp add: gfin_def cong: if_cong)
  then show ?thesis by simp
next
  case False
  have 1: "bind_spmf (gfin Oc rl A3 ch os z2) F = bind_spmf (gfin Oc rl A3 ch os z2) (\<lambda>_. return_pmf None)"
    by (rule bind_spmf_cong[OF refl]) (use cut False in auto)
  have 2: "bind_spmf (gfin Oc rl' A3 ch os z2) F = bind_spmf (gfin Oc rl' A3 ch os z2) (\<lambda>_. return_pmf None)"
    by (rule bind_spmf_cong[OF refl]) (use cut False in auto)
  show ?thesis unfolding 1 2 by simp
qed

lemma gbody_cong_rl:
  assumes "\<And>ch \<omega>s bt X. rl ch (sl ch \<omega>s) bt X = rl' ch (sl ch \<omega>s) bt X"
  shows "gbody Oc sl rl A1 A2 A3 pks = gbody Oc sl rl' A1 A2 A3 pks"
proof -
  have "gtail Oc sl rl A2 A3 z1 = gtail Oc sl rl' A2 A3 z1" for z1
    by (simp add: gtail_def gfin_def assms cong: if_cong)
  then have "gtail Oc sl rl A2 A3 = gtail Oc sl rl' A2 A3" by (rule ext)
  then show ?thesis by (simp add: gbody_def)
qed

text \<open>The stopped oracle reads g and the seeds only where the property allows.\<close>

lemma stp_lorc_cong:
  assumes pad: "\<And>X L j k d. gd (X, insert (j, k) L) \<Longrightarrow> j < n \<Longrightarrow> g j (k, d) = g' j (k, d)"
    and cor: "\<And>X L j. gd (insert j X, L) \<Longrightarrow> j \<notin> C \<Longrightarrow> \<sigma> j = \<sigma>' j"
  shows "stp gd (lorc g \<sigma>) = stp gd (lorc g' \<sigma>')"
proof (intro ext)
  fix ok and s :: "nat set \<times> (nat \<times> 'k) set" and q :: "('k, 'd) sumq"
  obtain X L where s: "s = (X, L)" by (cases s)
  show "stp gd (lorc g \<sigma>) ok s q = stp gd (lorc g' \<sigma>') ok s q"
  proof (cases q)
    case (PadQ k d j)
    show ?thesis
    proof (cases "gd (X, insert (j, k) L)")
      case True
      have "(if j < n then g j (k, d) else 0) = (if j < n then g' j (k, d) else 0)"
        using pad[OF True] by simp
      then show ?thesis by (simp add: stp_def lorc_def PadQ s)
    next
      case False
      then show ?thesis by (simp add: stp_def lorc_def PadQ s keep_def)
    qed
  next
    case (CorQ j)
    show ?thesis
    proof (cases "ok \<and> j < n \<and> j \<notin> C \<and> card (insert j X) < t")
      case True
      show ?thesis
      proof (cases "gd (insert j X, L)")
        case g: True
        have "\<sigma> j = \<sigma>' j" using cor[OF g] True by simp
        then show ?thesis using True by (simp add: stp_def lorc_def CorQ s)
      next
        case False
        then show ?thesis using True by (simp add: stp_def lorc_def CorQ s keep_def)
      qed
    next
      case False
      then have "lorc g \<sigma> ok s q = lorc g' \<sigma>' ok s q" by (auto simp add: lorc_def CorQ s)
      then show ?thesis by (simp add: stp_def)
    qed
  qed
qed

section \<open>Decapsulation failures\<close>

text \<open>The game \<open>g1\<close>: a member that meets a ciphertext of an honest order uses that order's
  encapsulated secret. Its outcome carries the seeds and the honest coins, for the events
  below.\<close>

definition wbody where
  "wbody Oc b g \<sigma> cH cC \<kappa> A1 A2 A3 = gbody Oc (slk b g \<sigma> cH cC \<kappa>) (\<lambda>ch os bt X. rlg g (dk1 \<sigma> (\<kappa> ch) os) bt X) A1 A2 A3 (\<lambda>j. K.kem_pk (\<sigma> j))"

definition g1 where
  "g1 b A1 A2 A3 = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (\<lambda>cH.
     bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g.
       map_spmf (\<lambda>r. (\<sigma>, cH, r)) (wbody (lorc g \<sigma>) b g \<sigma> cH cC (kR \<sigma> cH cC) A1 A2 A3)))))"

lemma dk_fail:
  assumes nf: "\<not> failH \<sigma> cH" and j: "j \<in> set hm"
  shows "dk1 \<sigma> (kR \<sigma> cH cC ch) (slk b g \<sigma> cH cC \<kappa> ch \<omega>s) j c = dk0 \<sigma> j c"
proof (cases "chal (slk b g \<sigma> cH cC \<kappa> ch \<omega>s) j c")
  case True
  let ?os = "slk b g \<sigma> cH cC \<kappa> ch \<omega>s"
  let ?i = "fi ?os j c"
  have i: "?i < N" and c: "B.ct (?os ! ?i) j = c" using fi[OF True] by simp_all
  have p: "(?i, j) \<in> set hp" using i j by (simp add: set_hp)
  have "\<not> K.fails (\<sigma> j) (cH (?i, j))" using nf p by (auto simp add: failH_def)
  then have d: "decaps (K.kem_sk (\<sigma> j)) (fst (encaps_det (K.kem_pk (\<sigma> j)) (cH (?i, j))))
      = snd (encaps_det (K.kem_pk (\<sigma> j)) (cH (?i, j)))"
    by (simp add: K.fails_def split_def)
  have "decaps (K.kem_sk (\<sigma> j)) (B.ct (?os ! ?i) j) = snd (encaps_det (K.kem_pk (\<sigma> j)) (cH (?i, j)))"
    unfolding slk_ct[OF i j] by (rule d)
  then have "decaps (K.kem_sk (\<sigma> j)) c = ssf \<sigma> cH (?i, j)" unfolding c ssf_def by simp
  then show ?thesis using True by (simp add: dk1_def dk0_def kR_hm[OF j])
next
  case False
  then show ?thesis by (simp add: dk1_def dk0_def)
qed

lemma hop_fail_ro:
  "\<bar>spmf (lro_game b A1 A2 A3) True - spmf (map_spmf (\<lambda>z. fst (snd (snd z))) (g1 b A1 A2 A3)) True\<bar> \<le> fail_prob"
proof -
  define W0 where "W0 = (\<lambda>\<sigma> cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g.
       map_spmf fst (gbody (lorc g \<sigma>) (slk b g \<sigma> cH cC (kR \<sigma> cH cC)) (\<lambda>ch os bt X. rlg g (dk0 \<sigma>) bt X) A1 A2 A3 (\<lambda>j. K.kem_pk (\<sigma> j))))))"
  define W1 where "W1 = (\<lambda>\<sigma> cH. bind_spmf (sampf (\<lambda>_. coin_gen) cp) (\<lambda>cC. bind_spmf gsamp (\<lambda>g.
       map_spmf fst (wbody (lorc g \<sigma>) b g \<sigma> cH cC (kR \<sigma> cH cC) A1 A2 A3))))"
  have a: "lro_game b A1 A2 A3 = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (W0 \<sigma>))"
    unfolding lro_game_gbody W0_def by (rule refl)
  have b: "map_spmf (\<lambda>z. fst (snd (snd z))) (g1 b A1 A2 A3) = bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (W1 \<sigma>))"
    by (simp add: g1_def W1_def map_bind_spmf o_def spmf.map_comp)
  have eq: "W0 \<sigma> cH = W1 \<sigma> cH" if nf: "\<not> failH \<sigma> cH" for \<sigma> cH
  proof -
    have "gbody (lorc g \<sigma>) (slk b g \<sigma> cH cC (kR \<sigma> cH cC)) (\<lambda>ch os bt X. rlg g (dk0 \<sigma>) bt X) A1 A2 A3 (\<lambda>j. K.kem_pk (\<sigma> j))
        = wbody (lorc g \<sigma>) b g \<sigma> cH cC (kR \<sigma> cH cC) A1 A2 A3" for cC g
      unfolding wbody_def
    proof (rule gbody_cong_rl)
      fix ch \<omega>s bt X
      show "rlg g (dk0 \<sigma>) bt X = rlg g (dk1 \<sigma> (kR \<sigma> cH cC ch) (slk b g \<sigma> cH cC (kR \<sigma> cH cC) ch \<omega>s)) bt X"
        by (rule rlg_cong, rule msg_cong) (simp add: dk_fail[OF nf])
    qed
    then show ?thesis by (simp add: W0_def W1_def)
  qed
  have "\<bar>spmf (bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (W0 \<sigma>))) True
      - spmf (bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. bind_spmf (sampf (\<lambda>_. coin_gen) hp) (W1 \<sigma>))) True\<bar>
      \<le> spmf (bind_spmf (sampf (\<lambda>_. seed_gen) hm) (\<lambda>\<sigma>. map_spmf (failH \<sigma>) (sampf (\<lambda>_. coin_gen) hp))) True"
    by (rule bind2_bad) (rule eq)
  then show ?thesis unfolding a b fail_prob_def .
qed

end

end
