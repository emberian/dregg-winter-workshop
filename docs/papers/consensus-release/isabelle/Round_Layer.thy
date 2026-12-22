theory Round_Layer
  imports Round_Pad Secrecy_Adaptive
begin

text \<open>
  Secrecy of one layer of pqtr-tske's round keys (src/roundkey.rs, \<open>RoundBook::layer\<close>), with
  everything the layer publishes in the adversary's view and the three hashes as random
  oracles.

  One honest dealer, one round. Seat j's seed of the round is \<open>\<sigma> ! j\<close>. The pad oracle of seat j
  maps a seed to a pair: the pad for this dealer, and everything else that seed yields in the
  code and that is public or may become known (the commitment leaf, the pads for other
  dealers). The tag oracle of seat j maps a share to the tag the layer carries for that seat
  (the salt of the code is public once the layer is sent, and is treated as public from the
  start). The key oracle maps the value of the dealer's polynomial at zero to the sealing key.
  Each oracle is a uniformly random function, sampled at the start.

  The seats in K0 are known from the start: the dealer's own seat (its seed is in the layer)
  and the corrupted seats that granted the dealer pads of their own choice. Their pads are a,
  any function of the public parts of the honest seeds' oracle values (the commitments are
  published before the grants). The seats in Op are those whose seed the adversary can obtain later (an honest seat
  that sends a non-nil precommit of the round, or that is corrupted): the opening oracle hands
  out the seed and refuses when the known seats would reach the threshold t. Every other seat
  (a corrupted seat that granted nothing: the dealer then uses a pad of its own that never
  leaves) is never known. The adversary sees the layer first: the public parts of the seeds'
  oracle values, the corrections, all n tags, and one of two payloads sealed under the key.

  The theorem bounds the advantage in telling the two payloads apart by the one-time advantage
  against the sealing, plus the probability that a query names the polynomial's value at zero,
  an unknown seat's share, or an unopened seat's seed. The seats are opened adaptively, after
  the layer is seen.
\<close>

datatype ('sd, 'v) lquery = QPad 'sd nat | QTag nat 'v | QKey 'v | QOpen nat
datatype ('sd, 'y, 'tg, 'k) lresp = RPad 'y | RTag 'tg | RKey 'k | ROpen "'sd option"

record ('sd, 'v) lstate =
  known :: "nat set"
  plog :: "('sd \<times> nat) set"
  tlog :: "(nat \<times> 'v) set"
  klog :: "'v set"
  decl :: bool

section \<open>A uniformly random function programmed at one point is a uniformly random function\<close>

lemma uniform_invol:
  assumes fin: "finite A" and cl: "\<And>x. x \<in> A \<Longrightarrow> f x \<in> A" and inv: "\<And>x. x \<in> A \<Longrightarrow> f (f x) = x"
  shows "map_spmf f (spmf_of_set A) = spmf_of_set A"
proof -
  have inj: "inj_on f A" by (rule inj_on_inverseI[where g = f]) (rule inv)
  have img: "f ` A = A"
  proof (intro equalityI subsetI)
    fix y assume "y \<in> f ` A" then show "y \<in> A" using cl by auto
  next
    fix y assume y: "y \<in> A"
    have "f (f y) = y" "f y \<in> A" using cl inv y by auto
    then show "y \<in> f ` A" by (metis image_eqI)
  qed
  show ?thesis by (simp add: map_spmf_of_set_inj_on[OF inj] img)
qed

definition progl :: "(nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'x) \<Rightarrow> nat \<Rightarrow> 'y list \<Rightarrow> ('x \<Rightarrow> 'y) list \<Rightarrow> ('x \<Rightarrow> 'y) list" where
  "progl P x n ys fs = map (\<lambda>j. if P j then (fs ! j)(x j := ys ! j) else fs ! j) [0..<n]"

definition readl :: "(nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'x) \<Rightarrow> nat \<Rightarrow> 'y list \<Rightarrow> ('x \<Rightarrow> 'y) list \<Rightarrow> 'y list" where
  "readl P x n ys fs = map (\<lambda>j. if P j then (fs ! j) (x j) else ys ! j) [0..<n]"

lemma length_progl [simp]: "length (progl P x n ys fs) = n" by (simp add: progl_def)
lemma length_readl [simp]: "length (readl P x n ys fs) = n" by (simp add: readl_def)

lemma progl_nth: "j < n \<Longrightarrow> progl P x n ys fs ! j = (if P j then (fs ! j)(x j := ys ! j) else fs ! j)"
  by (simp add: progl_def)

lemma readl_nth: "j < n \<Longrightarrow> readl P x n ys fs ! j = (if P j then (fs ! j) (x j) else ys ! j)"
  by (simp add: readl_def)

lemma readl_readl: "readl P x n (readl P x n ys fs') fs = readl P x n ys fs"
  by (rule nth_equalityI) (simp_all add: readl_nth)

lemma readl_progl: "length ys = n \<Longrightarrow> readl P x n ys (progl P x n ys fs) = ys"
  by (rule nth_equalityI) (simp_all add: readl_nth progl_nth)

lemma finite_len: "finite {xs :: 'a::finite list. length xs = n}"
  using finite_lists_length_eq[of "UNIV :: 'a set" n] by simp

lemma prog_swap:
  fixes x :: "nat \<Rightarrow> 'x::finite"
  shows "map_spmf (\<lambda>(ys, fs). (readl P x n ys fs, progl P x n ys fs))
           (pair_spmf (iid n (spmf_of_set UNIV)) (iid n (spmf_of_set UNIV)))
       = (pair_spmf (iid n (spmf_of_set UNIV)) (iid n (spmf_of_set UNIV)) :: ('y::finite list \<times> ('x \<Rightarrow> 'y) list) spmf)"
proof -
  let ?A = "{ys :: 'y list. length ys = n} \<times> {fs :: ('x \<Rightarrow> 'y) list. length fs = n}"
  have fin: "finite ?A" by (intro finite_SigmaI finite_len)
  have "map_spmf (\<lambda>(ys, fs). (readl P x n ys fs, progl P x n ys fs)) (spmf_of_set ?A) = spmf_of_set ?A"
  proof (rule uniform_invol[OF fin])
    fix z assume "z \<in> ?A"
    then obtain ys fs where z: "z = (ys, fs)" "length ys = n" "length fs = n" by auto
    show "(case z of (ys, fs) \<Rightarrow> (readl P x n ys fs, progl P x n ys fs)) \<in> ?A" by (simp add: z)
    have 1: "readl P x n (readl P x n ys fs) (progl P x n ys fs) = ys"
      by (rule nth_equalityI) (simp_all add: readl_nth progl_nth z)
    have 2: "progl P x n (readl P x n ys fs) (progl P x n ys fs) = fs"
      by (rule nth_equalityI) (simp_all add: readl_nth progl_nth z)
    show "(case (case z of (ys, fs) \<Rightarrow> (readl P x n ys fs, progl P x n ys fs)) of (ys, fs) \<Rightarrow> (readl P x n ys fs, progl P x n ys fs)) = z"
      by (simp add: z 1 2)
  qed
  then show ?thesis by (simp add: iid_uniform_lists pair_spmf_of_set[OF finite_len finite_len])
qed

lemma prog_swap_bind:
  fixes x :: "nat \<Rightarrow> 'x::finite" and F :: "'y::finite list \<Rightarrow> ('x \<Rightarrow> 'y) list \<Rightarrow> 'r spmf"
  shows "bind_spmf (iid n (spmf_of_set UNIV)) (\<lambda>ys. bind_spmf (iid n (spmf_of_set UNIV)) (\<lambda>fs. F (readl P x n ys fs) (progl P x n ys fs)))
       = bind_spmf (iid n (spmf_of_set UNIV)) (\<lambda>ys. bind_spmf (iid n (spmf_of_set UNIV)) (\<lambda>fs. F ys fs))"
proof -
  let ?D = "pair_spmf (iid n (spmf_of_set UNIV)) (iid n (spmf_of_set UNIV)) :: ('y list \<times> ('x \<Rightarrow> 'y) list) spmf"
  have "bind_spmf (iid n (spmf_of_set UNIV)) (\<lambda>ys. bind_spmf (iid n (spmf_of_set UNIV)) (\<lambda>fs. F (readl P x n ys fs) (progl P x n ys fs)))
      = bind_spmf (map_spmf (\<lambda>(ys, fs). (readl P x n ys fs, progl P x n ys fs)) ?D) (\<lambda>(ys, fs). F ys fs)"
    by (simp add: pair_spmf_alt_def bind_map_spmf o_def bind_spmf_assoc)
  also have "\<dots> = bind_spmf ?D (\<lambda>(ys, fs). F ys fs)" by (simp only: prog_swap)
  also have "\<dots> = bind_spmf (iid n (spmf_of_set UNIV)) (\<lambda>ys. bind_spmf (iid n (spmf_of_set UNIV)) (\<lambda>fs. F ys fs))"
    by (simp add: pair_spmf_alt_def bind_spmf_assoc)
  finally show ?thesis .
qed

lemma lossless_iid_uniform [simp]: "lossless_spmf (iid n (spmf_of_set (UNIV :: 'a::finite set)))"
  by (rule lossless_iid) simp

text \<open>The programmed values are then independent of the function: they can be dropped.\<close>

lemma prog_drop:
  fixes x :: "nat \<Rightarrow> 'x::finite" and F :: "('x \<Rightarrow> 'y::finite) list \<Rightarrow> 'r spmf"
  shows "bind_spmf (iid n (spmf_of_set UNIV)) (\<lambda>ys. bind_spmf (iid n (spmf_of_set UNIV)) (\<lambda>fs. F (progl P x n ys fs)))
       = bind_spmf (iid n (spmf_of_set UNIV)) F"
  using prog_swap_bind[where F = "\<lambda>ys fs. F fs" and P = P and x = x and n = n]
  by (simp add: bind_spmf_const lossless_weight_spmfD)

lemma prog_swap1:
  "map_spmf (\<lambda>(y, f). (f x, f(x := y))) (pair_spmf (spmf_of_set UNIV) (spmf_of_set UNIV))
     = (pair_spmf (spmf_of_set UNIV) (spmf_of_set UNIV) :: ('y::finite \<times> ('x::finite \<Rightarrow> 'y)) spmf)"
proof -
  have f: "finite (UNIV :: 'y set)" "finite (UNIV :: ('x \<Rightarrow> 'y) set)" by simp_all
  show ?thesis unfolding pair_spmf_of_set[OF f] by (rule uniform_invol) auto
qed

lemma prog_drop1:
  fixes F :: "('x::finite \<Rightarrow> 'y::finite) \<Rightarrow> 'r spmf"
  shows "bind_spmf (spmf_of_set UNIV) (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>f. F (f(x := y)))) = bind_spmf (spmf_of_set UNIV) F"
proof -
  let ?D = "pair_spmf (spmf_of_set UNIV) (spmf_of_set UNIV) :: ('y \<times> ('x \<Rightarrow> 'y)) spmf"
  have "bind_spmf (spmf_of_set UNIV) (\<lambda>y. bind_spmf (spmf_of_set UNIV) (\<lambda>f. F (f(x := y))))
      = bind_spmf (map_spmf (\<lambda>(y, f). (f x, f(x := y))) ?D) (\<lambda>(y, f). F f)"
    by (simp add: pair_spmf_alt_def bind_map_spmf o_def bind_spmf_assoc)
  also have "\<dots> = bind_spmf ?D (\<lambda>(y, f). F f)" by (simp only: prog_swap1)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) F"
    by (simp add: pair_spmf_alt_def bind_spmf_assoc bind_spmf_const lossless_weight_spmfD)
  finally show ?thesis .
qed

lemma abs_tri:
  fixes x y u v B :: real
  assumes "\<bar>x - u\<bar> \<le> B" "\<bar>y - v\<bar> \<le> B"
  shows "\<bar>x - y\<bar> \<le> \<bar>u - v\<bar> + 2 * B"
  using assms by linarith

lemma pull6:
  "bind_spmf p1 (\<lambda>a. bind_spmf p2 (\<lambda>b. bind_spmf p3 (\<lambda>c. bind_spmf p4 (\<lambda>d. bind_spmf p5 (\<lambda>e. bind_spmf q (\<lambda>x. F a b c d e x))))))
   = bind_spmf q (\<lambda>x. bind_spmf p1 (\<lambda>a. bind_spmf p2 (\<lambda>b. bind_spmf p3 (\<lambda>c. bind_spmf p4 (\<lambda>d. bind_spmf p5 (\<lambda>e. F a b c d e x))))))"
proof -
  have 5: "bind_spmf p5 (\<lambda>e. bind_spmf q (\<lambda>x. G e x)) = bind_spmf q (\<lambda>x. bind_spmf p5 (\<lambda>e. G e x))" for G :: "_ \<Rightarrow> _ \<Rightarrow> 'z spmf"
    by (rule bind_commute_spmf)
  have 4: "bind_spmf p4 (\<lambda>e. bind_spmf q (\<lambda>x. G e x)) = bind_spmf q (\<lambda>x. bind_spmf p4 (\<lambda>e. G e x))" for G :: "_ \<Rightarrow> _ \<Rightarrow> 'z spmf"
    by (rule bind_commute_spmf)
  have 3: "bind_spmf p3 (\<lambda>e. bind_spmf q (\<lambda>x. G e x)) = bind_spmf q (\<lambda>x. bind_spmf p3 (\<lambda>e. G e x))" for G :: "_ \<Rightarrow> _ \<Rightarrow> 'z spmf"
    by (rule bind_commute_spmf)
  have 2: "bind_spmf p2 (\<lambda>e. bind_spmf q (\<lambda>x. G e x)) = bind_spmf q (\<lambda>x. bind_spmf p2 (\<lambda>e. G e x))" for G :: "_ \<Rightarrow> _ \<Rightarrow> 'z spmf"
    by (rule bind_commute_spmf)
  have 1: "bind_spmf p1 (\<lambda>e. bind_spmf q (\<lambda>x. G e x)) = bind_spmf q (\<lambda>x. bind_spmf p1 (\<lambda>e. G e x))" for G :: "_ \<Rightarrow> _ \<Rightarrow> 'z spmf"
    by (rule bind_commute_spmf)
  show ?thesis by (subst 5, subst 4, subst 3, subst 2, subst 1) (rule refl)
qed

section \<open>The layer game\<close>

locale round_layer = round_pad pt n t
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and n t +
  fixes K0 Op :: "nat set" and a :: "'y0::finite list \<Rightarrow> nat \<Rightarrow> 'm::finite \<Rightarrow> 'f"
    and seal :: "'k::finite \<Rightarrow> 'msg \<Rightarrow> 'ct" and m0 m1 :: 'msg
  assumes K0: "K0 \<subseteq> {..<n}" "card K0 < t" and Op: "Op \<subseteq> {..<n}" "Op \<inter> K0 = {}"
begin

text \<open>Shares, the value at zero and the corrections, from the values the seeds yield: a public
  part and a pad per seat. The pads of the seats in K0 are a of the public parts.\<close>

definition pds :: "('y0 \<times> ('m \<Rightarrow> 'f)) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "pds ys = mrg K0 (a (map fst ys)) (map snd ys)"
definition shr :: "('y0 \<times> ('m \<Rightarrow> 'f)) list \<Rightarrow> nat \<Rightarrow> 'm \<Rightarrow> 'f" where "shr ys j = share (pds ys) j"
definition sct :: "('y0 \<times> ('m \<Rightarrow> 'f)) list \<Rightarrow> 'm \<Rightarrow> 'f" where "sct ys = secret (pds ys)"
definition crr :: "('y0 \<times> ('m \<Rightarrow> 'f)) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where "crr ys = corrections (pds ys)"

text \<open>
  The oracle, for given answers to the three hashes. A pad query at a seat of Op that is not
  known, and a tag query at a seat that is not known, are logged, and every key query is. The
  logs do not influence any answer. An allowed opening of a seat in N is declined and recorded
  instead (N is empty in the game; the proof uses singletons).
\<close>

definition gorc :: "nat set \<Rightarrow> 'sd list \<Rightarrow> (nat \<Rightarrow> 'sd \<Rightarrow> ('sd, 'm \<Rightarrow> 'f) lstate \<Rightarrow> 'y)
    \<Rightarrow> (nat \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('sd, 'm \<Rightarrow> 'f) lstate \<Rightarrow> 'tg) \<Rightarrow> (('m \<Rightarrow> 'f) \<Rightarrow> 'k)
    \<Rightarrow> ('sd, 'm \<Rightarrow> 'f) lstate \<Rightarrow> ('sd, 'm \<Rightarrow> 'f) lquery
    \<Rightarrow> (('sd, 'y, 'tg, 'k) lresp \<times> ('sd, 'm \<Rightarrow> 'f) lstate) spmf" where
  "gorc N \<sigma> fa ta ka s q = return_spmf (case q of
      QPad x j \<Rightarrow> (RPad (fa j x s), if j \<in> Op \<and> j \<notin> known s then s\<lparr>plog := insert (x, j) (plog s)\<rparr> else s)
    | QTag j v \<Rightarrow> (RTag (ta j v s), if j < n \<and> j \<notin> known s then s\<lparr>tlog := insert (j, v) (tlog s)\<rparr> else s)
    | QKey v \<Rightarrow> (RKey (ka v), s\<lparr>klog := insert v (klog s)\<rparr>)
    | QOpen j \<Rightarrow> (if j \<in> Op \<and> j \<notin> known s \<and> card (insert j (known s)) < t
        then (if j \<in> N then (ROpen None, s\<lparr>decl := True\<rparr>) else (ROpen (Some (\<sigma> ! j)), s\<lparr>known := insert j (known s)\<rparr>))
        else (ROpen None, s)))"

text \<open>The hashes as they are.\<close>

definition hap :: "('sd \<Rightarrow> 'y) list \<Rightarrow> nat \<Rightarrow> 'sd \<Rightarrow> ('sd, 'm \<Rightarrow> 'f) lstate \<Rightarrow> 'y" where
  "hap fp = (\<lambda>j x s. if j < n then (fp ! j) x else undefined)"
definition hat :: "(('m \<Rightarrow> 'f) \<Rightarrow> 'tg) list \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('sd, 'm \<Rightarrow> 'f) lstate \<Rightarrow> 'tg" where
  "hat ft = (\<lambda>j v s. if j < n then (ft ! j) v else undefined)"

text \<open>The hashes with the values the layer uses drawn separately: \<open>ys ! j\<close> at seat j's seed,
  \<open>ws ! j\<close> at seat j's share, \<open>kst\<close> at the value at zero. With \<open>pr\<close> they are answered at those
  points always (this is the game); without, only for a seat that is known, and never for the
  key (the ideal game).\<close>

definition pap :: "bool \<Rightarrow> 'sd list \<Rightarrow> 'y list \<Rightarrow> ('sd \<Rightarrow> 'y) list \<Rightarrow> nat \<Rightarrow> 'sd \<Rightarrow> ('sd, 'm \<Rightarrow> 'f) lstate \<Rightarrow> 'y" where
  "pap pr \<sigma> ys fp = (\<lambda>j x s. if j \<in> Op \<and> x = \<sigma> ! j \<and> (pr \<or> j \<in> known s) then ys ! j
     else if j < n then (fp ! j) x else undefined)"
definition pat :: "bool \<Rightarrow> ('y0 \<times> ('m \<Rightarrow> 'f)) list \<Rightarrow> 'tg list \<Rightarrow> (('m \<Rightarrow> 'f) \<Rightarrow> 'tg) list \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('sd, 'm \<Rightarrow> 'f) lstate \<Rightarrow> 'tg" where
  "pat pr ys ws ft = (\<lambda>j v s. if j < n \<and> v = shr ys j \<and> (pr \<or> j \<in> known s) then ws ! j
     else if j < n then (ft ! j) v else undefined)"
definition pak :: "bool \<Rightarrow> ('y0 \<times> ('m \<Rightarrow> 'f)) list \<Rightarrow> 'k \<Rightarrow> (('m \<Rightarrow> 'f) \<Rightarrow> 'k) \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> 'k" where
  "pak pr ys kst fk = (\<lambda>v. if pr \<and> v = sct ys then kst else fk v)"

definition orc where
  "orc pr N \<sigma> ys ws kst fp ft fk = gorc N \<sigma> (pap pr \<sigma> ys fp) (pat pr ys ws ft) (pak pr ys kst fk)"

definition lview :: "('y0 \<times> ('m \<Rightarrow> 'f)) list \<Rightarrow> 'tg list \<Rightarrow> 'k \<Rightarrow> bool \<Rightarrow> 'y0 list \<times> ('m \<Rightarrow> 'f) list \<times> 'tg list \<times> 'ct" where
  "lview ys ws ky b = (map fst ys, crr ys, ws, seal ky (if b then m1 else m0))"

definition s0 :: "('sd, 'm \<Rightarrow> 'f) lstate" where
  "s0 = \<lparr>known = K0, plog = {}, tlog = {}, klog = {}, decl = False\<rparr>"

text \<open>The game as the code runs it: seeds, three random functions, the layer computed from
  them. A seat outside Op and K0 has a pad of the dealer's own, \<open>ys0 ! j\<close>.\<close>

definition hrun where
  "hrun b A \<sigma> ys0 fp ft fk = (let ys = readl (\<lambda>j. j \<in> Op) (\<lambda>j. \<sigma> ! j) n ys0 fp;
       ws = map (\<lambda>j. (ft ! j) (shr ys j)) [0..<n]
     in exec_gpv (gorc {} \<sigma> (hap fp) (hat ft) fk) (A (lview ys ws (fk (sct ys)) b)) s0)"

definition layer_game where
  "layer_game b A = do {
     \<sigma> \<leftarrow> iid n (spmf_of_set (UNIV :: 'sd::finite set));
     ys0 \<leftarrow> iid n (spmf_of_set (UNIV :: ('y0 \<times> ('m \<Rightarrow> 'f)) set));
     fp \<leftarrow> iid n (spmf_of_set (UNIV :: ('sd \<Rightarrow> 'y0 \<times> ('m \<Rightarrow> 'f)) set));
     ft \<leftarrow> iid n (spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'tg::finite) set));
     fk \<leftarrow> spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'k) set);
     map_spmf fst (hrun b A \<sigma> ys0 fp ft fk) }"

definition layer_adv where
  "layer_adv A = \<bar>spmf (layer_game True A) True - spmf (layer_game False A) True\<bar>"

text \<open>The same with the layer's oracle values drawn separately, real (\<open>pr\<close>) or ideal.\<close>

definition run where
  "run pr N b A = do {
     \<sigma> \<leftarrow> iid n (spmf_of_set (UNIV :: 'sd::finite set));
     ys \<leftarrow> iid n (spmf_of_set (UNIV :: ('y0 \<times> ('m \<Rightarrow> 'f)) set));
     fp \<leftarrow> iid n (spmf_of_set (UNIV :: ('sd \<Rightarrow> 'y0 \<times> ('m \<Rightarrow> 'f)) set));
     ws \<leftarrow> iid n (spmf_of_set (UNIV :: 'tg::finite set));
     ft \<leftarrow> iid n (spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'tg) set));
     kst \<leftarrow> spmf_of_set (UNIV :: 'k set);
     fk \<leftarrow> spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'k) set);
     map_spmf (\<lambda>(g, s). (g, s, \<sigma>, ys)) (exec_gpv (orc pr N \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0) }"

section \<open>The game is the programmed game\<close>

lemma Op_lt: "j \<in> Op \<Longrightarrow> j < n" using Op(1) by auto

lemma orc_prog:
  "orc True {} \<sigma> ys ws kst fp ft fk
     = gorc {} \<sigma> (hap (progl (\<lambda>j. j \<in> Op) (\<lambda>j. \<sigma> ! j) n ys fp))
         (hat (progl (\<lambda>_. True) (\<lambda>j. shr ys j) n ws ft)) (fk(sct ys := kst))"
proof -
  have 1: "pap True \<sigma> ys fp = hap (progl (\<lambda>j. j \<in> Op) (\<lambda>j. \<sigma> ! j) n ys fp)"
    by (auto simp add: pap_def hap_def progl_nth fun_eq_iff dest: Op_lt)
  have 2: "pat True ys ws ft = hat (progl (\<lambda>_. True) (\<lambda>j. shr ys j) n ws ft)"
    by (auto simp add: pat_def hat_def progl_nth fun_eq_iff)
  have 3: "pak True ys kst fk = fk(sct ys := kst)"
    by (auto simp add: pak_def fun_eq_iff)
  show ?thesis by (simp add: orc_def 1 2 3)
qed

lemma hrun_prog:
  assumes "length ys = n" "length ws = n"
  shows "hrun b A \<sigma> ys (progl (\<lambda>j. j \<in> Op) (\<lambda>j. \<sigma> ! j) n ys fp)
           (progl (\<lambda>_. True) (\<lambda>j. shr ys j) n ws ft) (fk(sct ys := kst))
       = exec_gpv (orc True {} \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0"
proof -
  have "map (\<lambda>j. (progl (\<lambda>_. True) (\<lambda>j. shr ys j) n ws ft ! j) (shr ys j)) [0..<n] = ws"
    by (rule nth_equalityI) (simp_all add: progl_nth assms)
  then show ?thesis
    by (simp add: hrun_def Let_def readl_progl[OF assms(1)] orc_prog)
qed

lemma hrun_readl: "hrun b A \<sigma> (readl (\<lambda>j. j \<in> Op) (\<lambda>j. \<sigma> ! j) n ys fp') fp ft fk = hrun b A \<sigma> ys fp ft fk"
  by (simp add: hrun_def readl_readl)

theorem layer_game_run:
  fixes A :: "_ \<Rightarrow> (bool, ('sd::finite, 'm \<Rightarrow> 'f) lquery, ('sd, 'y0 \<times> ('m \<Rightarrow> 'f), 'tg::finite, 'k) lresp) gpv"
  shows "layer_game b A = map_spmf fst (run True {} b A)"
proof -
  define H where "H \<sigma> ys fp ft fk = map_spmf fst (hrun b A \<sigma> ys fp ft fk)" for \<sigma> ys fp ft fk
  let ?Us = "iid n (spmf_of_set (UNIV :: 'sd set))"
  let ?Uy = "iid n (spmf_of_set (UNIV :: ('y0 \<times> ('m \<Rightarrow> 'f)) set))"
  let ?Up = "iid n (spmf_of_set (UNIV :: ('sd \<Rightarrow> 'y0 \<times> ('m \<Rightarrow> 'f)) set))"
  let ?Uw = "iid n (spmf_of_set (UNIV :: 'tg set))"
  let ?Ut = "iid n (spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'tg) set))"
  let ?Uk = "spmf_of_set (UNIV :: 'k set)"
  let ?Uf = "spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'k) set)"
  let ?PO = "\<lambda>j. j \<in> Op"
  have "map_spmf fst (run True {} b A)
      = bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf ?Uy (\<lambda>ys. bind_spmf ?Up (\<lambda>fp. bind_spmf ?Uw (\<lambda>ws. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uk (\<lambda>kst. bind_spmf ?Uf (\<lambda>fk.
          H \<sigma> ys (progl ?PO (\<lambda>j. \<sigma> ! j) n ys fp) (progl (\<lambda>_. True) (\<lambda>j. shr ys j) n ws ft) (fk(sct ys := kst)))))))))"
    unfolding run_def map_bind_spmf o_def
  proof (intro bind_spmf_cong refl)
    fix \<sigma> ys fp ws ft kst fk
    assume "ys \<in> set_spmf ?Uy" "ws \<in> set_spmf ?Uw"
    then have len: "length ys = n" "length ws = n" by (auto dest: set_iid_length)
    show "map_spmf fst (map_spmf (\<lambda>(g, s). (g, s, \<sigma>, ys)) (exec_gpv (orc True {} \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0))
        = H \<sigma> ys (progl ?PO (\<lambda>j. \<sigma> ! j) n ys fp) (progl (\<lambda>_. True) (\<lambda>j. shr ys j) n ws ft) (fk(sct ys := kst))"
      by (simp add: H_def hrun_prog[OF len] spmf.map_comp o_def split_def)
  qed
  also have "\<dots> = bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf ?Uy (\<lambda>ys. bind_spmf ?Up (\<lambda>fp. bind_spmf ?Uw (\<lambda>ws. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uf (\<lambda>fk.
          H \<sigma> ys (progl ?PO (\<lambda>j. \<sigma> ! j) n ys fp) (progl (\<lambda>_. True) (\<lambda>j. shr ys j) n ws ft) fk))))))"
    by (intro bind_spmf_cong refl prog_drop1)
  also have "\<dots> = bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf ?Uy (\<lambda>ys. bind_spmf ?Up (\<lambda>fp. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uf (\<lambda>fk.
          H \<sigma> ys (progl ?PO (\<lambda>j. \<sigma> ! j) n ys fp) ft fk)))))"
  proof (intro bind_spmf_cong refl)
    fix \<sigma> ys fp
    show "bind_spmf ?Uw (\<lambda>ws. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uf (\<lambda>fk.
          H \<sigma> ys (progl ?PO (\<lambda>j. \<sigma> ! j) n ys fp) (progl (\<lambda>_. True) (\<lambda>j. shr ys j) n ws ft) fk)))
        = bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uf (\<lambda>fk. H \<sigma> ys (progl ?PO (\<lambda>j. \<sigma> ! j) n ys fp) ft fk))"
      by (rule prog_drop[where F = "\<lambda>ft. bind_spmf ?Uf (\<lambda>fk. H \<sigma> ys (progl ?PO (\<lambda>j. \<sigma> ! j) n ys fp) ft fk)"])
  qed
  also have "\<dots> = bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf ?Uy (\<lambda>ys. bind_spmf ?Up (\<lambda>fp. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uf (\<lambda>fk.
          H \<sigma> ys fp ft fk)))))"
  proof (rule bind_spmf_cong[OF refl])
    fix \<sigma>
    have "bind_spmf ?Uy (\<lambda>ys. bind_spmf ?Up (\<lambda>fp. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uf (\<lambda>fk.
            H \<sigma> ys (progl ?PO (\<lambda>j. \<sigma> ! j) n ys fp) ft fk))))
        = bind_spmf ?Uy (\<lambda>ys. bind_spmf ?Up (\<lambda>fp. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uf (\<lambda>fk.
            H \<sigma> (readl ?PO (\<lambda>j. \<sigma> ! j) n ys fp) (progl ?PO (\<lambda>j. \<sigma> ! j) n ys fp) ft fk))))"
      by (simp add: H_def hrun_readl)
    also have "\<dots> = bind_spmf ?Uy (\<lambda>ys. bind_spmf ?Up (\<lambda>fp. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uf (\<lambda>fk. H \<sigma> ys fp ft fk))))"
      by (rule prog_swap_bind[where F = "\<lambda>ys fp. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uf (\<lambda>fk. H \<sigma> ys fp ft fk))"])
    finally show "bind_spmf ?Uy (\<lambda>ys. bind_spmf ?Up (\<lambda>fp. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uf (\<lambda>fk.
            H \<sigma> ys (progl ?PO (\<lambda>j. \<sigma> ! j) n ys fp) ft fk))))
        = bind_spmf ?Uy (\<lambda>ys. bind_spmf ?Up (\<lambda>fp. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uf (\<lambda>fk. H \<sigma> ys fp ft fk))))" .
  qed
  also have "\<dots> = layer_game b A" by (simp add: layer_game_def H_def)
  finally show ?thesis by simp
qed

section \<open>Real and ideal agree until a query names a hidden value\<close>

definition bad :: "'sd list \<Rightarrow> ('y0 \<times> ('m \<Rightarrow> 'f)) list \<Rightarrow> ('sd, 'm \<Rightarrow> 'f) lstate \<Rightarrow> bool" where
  "bad \<sigma> ys s \<longleftrightarrow> (\<exists>(x, j)\<in>plog s. x = \<sigma> ! j) \<or> (\<exists>(j, v)\<in>tlog s. v = shr ys j) \<or> sct ys \<in> klog s"

lemma lossless_gorc [simp]: "lossless_spmf (gorc N \<sigma> fa ta ka s q)"
  by (simp add: gorc_def)

lemma lossless_exec_orc:
  assumes "lossless_gpv \<I>_full A'"
  shows "lossless_spmf (exec_gpv (orc pr N \<sigma> ys ws kst fp ft fk) A' s)"
  by (rule lossless_exec_gpv[where \<I>=\<I>_full]) (simp_all add: assms orc_def)

lemma orc_until:
  assumes "\<not> bad \<sigma> ys s"
  shows "orc True N \<sigma> ys ws kst fp ft fk s q \<bind> keep (\<lambda>(y, s'). \<not> bad \<sigma> ys s')
       = orc False N \<sigma> ys ws kst fp ft fk s q \<bind> keep (\<lambda>(y, s'). \<not> bad \<sigma> ys s')"
  using assms
  by (cases q) (auto simp add: orc_def gorc_def pap_def pat_def pak_def bad_def keep_def)

lemma orc_sticky:
  assumes "bad \<sigma> ys' s" "(y, s') \<in> set_spmf (orc pr N \<sigma> ys ws kst fp ft fk s q)"
  shows "bad \<sigma> ys' s'"
  using assms
  by (cases q) (auto simp add: orc_def gorc_def bad_def split: if_split_asm)

lemma s0_good: "\<not> bad \<sigma> ys s0" by (simp add: bad_def s0_def)

definition badx where "badx = (\<lambda>(g, s, \<sigma>, ys). bad \<sigma> ys s)"

lemma run_until_bad:
  fixes A :: "_ \<Rightarrow> (bool, ('sd::finite, 'm \<Rightarrow> 'f) lquery, ('sd, 'y0 \<times> ('m \<Rightarrow> 'f), 'tg::finite, 'k) lresp) gpv"
  assumes ll: "\<And>v. lossless_gpv \<I>_full (A v)"
  shows "\<bar>spmf (map_spmf fst (run True {} b A)) True - spmf (map_spmf fst (run False {} b A)) True\<bar>
       \<le> spmf (map_spmf badx (run False {} b A)) True"
  unfolding run_def map_bind_spmf o_def
proof (intro abs_bind_le)
  fix \<sigma> :: "'sd list" and ys :: "('y0 \<times> ('m \<Rightarrow> 'f)) list" and fp ws ft kst fk
  let ?g = "\<lambda>(g :: bool, s'). \<not> bad \<sigma> ys s'"
  define p where "p = exec_gpv (orc True {} \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0"
  define q where "q = exec_gpv (orc False {} \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0"
  have eq: "p \<bind> keep ?g = q \<bind> keep ?g"
    unfolding p_def q_def
  proof (rule exec_gpv_until[where bad = "bad \<sigma> ys"])
    show "orc True {} \<sigma> ys ws kst fp ft fk s x \<bind> keep (\<lambda>(y, s'). \<not> bad \<sigma> ys s')
        = orc False {} \<sigma> ys ws kst fp ft fk s x \<bind> keep (\<lambda>(y, s'). \<not> bad \<sigma> ys s')"
      if "\<not> bad \<sigma> ys s" for s x using that by (rule orc_until)
    show "bad \<sigma> ys s'" if "bad \<sigma> ys s" "(y, s') \<in> set_spmf (orc True {} \<sigma> ys ws kst fp ft fk s x)" for s x y s'
      using that by (rule orc_sticky)
    show "bad \<sigma> ys s'" if "bad \<sigma> ys s" "(y, s') \<in> set_spmf (orc False {} \<sigma> ys ws kst fp ft fk s x)" for s x y s'
      using that by (rule orc_sticky)
    show "\<not> bad \<sigma> ys s0" by (rule s0_good)
  qed
  have lp: "lossless_spmf p" unfolding p_def by (rule lossless_exec_orc[OF ll])
  have lq: "lossless_spmf q" unfolding q_def by (rule lossless_exec_orc[OF ll])
  have "\<bar>spmf (map_spmf fst p) True - spmf (map_spmf fst q) True\<bar> \<le> spmf (map_spmf (\<lambda>x. \<not> ?g x) q) True"
    by (rule until_bad[OF eq lp lq])
  then show "\<bar>spmf (map_spmf fst (map_spmf (\<lambda>(g, s). (g, s, \<sigma>, ys)) (exec_gpv (orc True {} \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0))) True
       - spmf (map_spmf fst (map_spmf (\<lambda>(g, s). (g, s, \<sigma>, ys)) (exec_gpv (orc False {} \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0))) True\<bar>
     \<le> spmf (map_spmf badx (map_spmf (\<lambda>(g, s). (g, s, \<sigma>, ys)) (exec_gpv (orc False {} \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0))) True"
    by (simp add: p_def q_def spmf.map_comp o_def split_def badx_def)
qed

section \<open>The ideal game is the one-time game of the sealing\<close>

definition ot_game :: "bool \<Rightarrow> ('ct \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "ot_game b B = bind_spmf (spmf_of_set (UNIV :: 'k set)) (\<lambda>k. B (seal k (if b then m1 else m0)))"

definition ot_adv :: "('ct \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "ot_adv B = \<bar>spmf (ot_game True B) True - spmf (ot_game False B) True\<bar>"

definition ot_red where
  "ot_red A ct = do {
     \<sigma> \<leftarrow> iid n (spmf_of_set (UNIV :: 'sd::finite set));
     ys \<leftarrow> iid n (spmf_of_set (UNIV :: ('y0 \<times> ('m \<Rightarrow> 'f)) set));
     fp \<leftarrow> iid n (spmf_of_set (UNIV :: ('sd \<Rightarrow> 'y0 \<times> ('m \<Rightarrow> 'f)) set));
     ws \<leftarrow> iid n (spmf_of_set (UNIV :: 'tg::finite set));
     ft \<leftarrow> iid n (spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'tg) set));
     fk \<leftarrow> spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'k) set);
     map_spmf fst (exec_gpv (orc False {} \<sigma> ys ws undefined fp ft fk) (A (map fst ys, crr ys, ws, ct)) s0) }"

lemma orc_False_kst: "orc False N \<sigma> ys ws kst fp ft fk = orc False N \<sigma> ys ws undefined fp ft fk"
  by (simp add: orc_def pak_def)

lemma ideal_ot:
  fixes A :: "_ \<Rightarrow> (bool, ('sd::finite, 'm \<Rightarrow> 'f) lquery, ('sd, 'y0 \<times> ('m \<Rightarrow> 'f), 'tg::finite, 'k) lresp) gpv"
  shows "map_spmf fst (run False {} b A) = ot_game b (ot_red A)"
proof -
  have "map_spmf fst (run False {} b A) =
    bind_spmf (iid n (spmf_of_set (UNIV :: 'sd set))) (\<lambda>\<sigma>. bind_spmf (iid n (spmf_of_set (UNIV :: ('y0 \<times> ('m \<Rightarrow> 'f)) set))) (\<lambda>ys.
    bind_spmf (iid n (spmf_of_set (UNIV :: ('sd \<Rightarrow> 'y0 \<times> ('m \<Rightarrow> 'f)) set))) (\<lambda>fp. bind_spmf (iid n (spmf_of_set (UNIV :: 'tg set))) (\<lambda>ws.
    bind_spmf (iid n (spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'tg) set))) (\<lambda>ft. bind_spmf (spmf_of_set (UNIV :: 'k set)) (\<lambda>kst.
    bind_spmf (spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'k) set)) (\<lambda>fk.
      map_spmf fst (exec_gpv (orc False {} \<sigma> ys ws undefined fp ft fk) (A (map fst ys, crr ys, ws, seal kst (if b then m1 else m0))) s0))))))))"
    unfolding run_def map_bind_spmf o_def
    by (subst orc_False_kst) (simp add: spmf.map_comp o_def split_def lview_def)
  also have "\<dots> = ot_game b (ot_red A)"
    unfolding ot_game_def ot_red_def by (rule pull6)
  finally show ?thesis .
qed

section \<open>What the oracle keeps invariant\<close>

definition linv :: "nat set \<Rightarrow> ('sd, 'm \<Rightarrow> 'f) lstate \<Rightarrow> bool" where
  "linv N s \<longleftrightarrow> K0 \<subseteq> known s \<and> known s \<subseteq> {..<n} \<and> card (known s) < t \<and> known s \<inter> N \<subseteq> K0
     \<and> (\<forall>(x, j)\<in>plog s. j \<in> Op) \<and> (\<forall>(j, v)\<in>tlog s. j < n \<and> j \<notin> K0)"

lemma linv_s0: "linv N s0" using K0 by (simp add: linv_def s0_def)

lemma orc_linv:
  assumes "(y, s') \<in> set_spmf (orc pr N \<sigma> ys ws kst fp ft fk s q)" "linv N s"
  shows "linv N s'"
  using assms Op(1)
  by (cases q) (auto simp add: orc_def gorc_def linv_def split: if_split_asm)

lemma orc_invariant: "callee_invariant_on (orc pr N \<sigma> ys ws kst fp ft fk) (linv N) \<I>_full"
  apply unfold_locales
  subgoal by (erule (1) orc_linv)
  subgoal by simp
  done

lemma exec_linv:
  assumes "(g, s) \<in> set_spmf (exec_gpv (orc pr N \<sigma> ys ws kst fp ft fk) A' s0)"
  shows "linv N s"
  by (rule callee_invariant_on.exec_gpv_invariant[OF orc_invariant assms]) (simp_all add: linv_s0)

lemma orc_mono: "(y, s') \<in> set_spmf (orc pr N \<sigma> ys ws kst fp ft fk s q) \<Longrightarrow> known s \<subseteq> known s'"
  by (cases q) (auto simp add: orc_def gorc_def split: if_split_asm)

lemma run_support:
  assumes "(g, s, \<sigma>, ys) \<in> set_spmf (run pr N b A)"
  shows "linv N s" "length ys = n" "length \<sigma> = n"
  using assms by (auto simp add: run_def dest: exec_linv set_iid_length)

section \<open>Moving the polynomial along one that vanishes on the known seats\<close>

definition goodT :: "nat set \<Rightarrow> bool" where
  "goodT T \<longleftrightarrow> K0 \<subseteq> T \<and> T \<subseteq> {..<n} \<and> card T < t"

lemma linv_goodT: "linv N s \<Longrightarrow> goodT (known s)" by (simp add: linv_def goodT_def)

lemma vq_nz:
  assumes T: "T \<subseteq> {..<n}" and j: "j < n" "j \<notin> T"
  shows "poly (vq T) (pt j) \<noteq> 0"
proof
  assume z: "poly (vq T) (pt j) = 0"
  have fin: "finite T" using T by (rule finite_subset) simp
  have nz: "vq T \<noteq> 0" using vq(2)[OF T] by auto
  have inj: "inj_on pt (insert j T)" using pt_inj by (rule inj_on_subset) (use T j in auto)
  have "pt ` insert j T \<subseteq> {x. poly (vq T) x = 0}" using vq(3)[OF T] z by auto
  then have "card (pt ` insert j T) \<le> card {x. poly (vq T) x = 0}"
    by (rule card_mono[OF poly_roots_finite[OF nz]])
  moreover have "card (pt ` insert j T) = Suc (card T)" using card_image[OF inj] fin j(2) by simp
  moreover have "card {x. poly (vq T) x = 0} \<le> degree (vq T)" by (rule poly_roots_degree[OF nz])
  ultimately show False using vq(1)[OF T] by linarith
qed

lemma mrg_shiftT:
  assumes T: "goodT T" and len: "length us = n" and k: "k < n"
  shows "mrg K0 a' (shiftp (vq T) \<delta> us) ! k = (\<lambda>m. (mrg K0 a' us ! k) m + \<delta> m * poly (vq T) (pt k))"
proof -
  have "k \<in> K0 \<Longrightarrow> poly (vq T) (pt k) = 0" using vq(3)[of T k] T by (auto simp add: goodT_def)
  then show ?thesis using k len by (auto simp add: mrg_def shiftp_def fun_eq_iff)
qed

lemma dpoly_shiftT:
  assumes T: "goodT T" and len: "length us = n"
  shows "dpoly (mrg K0 a' (shiftp (vq T) \<delta> us)) m = dpoly (mrg K0 a' us) m + smult (\<delta> m) (vq T)"
proof (rule poly_unique)
  have T': "T \<subseteq> {..<n}" "card T < t" using T by (simp_all add: goodT_def)
  show "degree (dpoly (mrg K0 a' (shiftp (vq T) \<delta> us)) m) < t" by (rule dpoly_degree)
  have h1: "degree (smult (\<delta> m) (vq T)) < t" using vq(1)[OF T'(1)] T'(2) degree_smult_le[of "\<delta> m" "vq T"] by linarith
  show "degree (dpoly (mrg K0 a' us) m + smult (\<delta> m) (vq T)) < t"
    by (meson degree_add_le_max dpoly_degree h1 le_less_trans max_less_iff_conj)
  fix k assume k: "k < t"
  then have kn: "k < n" using t_le by simp
  show "poly (dpoly (mrg K0 a' (shiftp (vq T) \<delta> us)) m) (pt k) = poly (dpoly (mrg K0 a' us) m + smult (\<delta> m) (vq T)) (pt k)"
    using k by (simp add: dpoly_at mrg_shiftT[OF T len kn])
qed

text \<open>The same shift on the pairs the pad oracle yields: the pad component moves, the public
  component stays.\<close>

definition shy :: "nat set \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('y0 \<times> ('m \<Rightarrow> 'f)) list \<Rightarrow> ('y0 \<times> ('m \<Rightarrow> 'f)) list" where
  "shy T \<delta> ys = map (\<lambda>k. (fst (ys ! k), \<lambda>m. snd (ys ! k) m + \<delta> m * poly (vq T) (pt k))) [0..<n]"

lemma length_shy [simp]: "length (shy T \<delta> ys) = n" by (simp add: shy_def)

lemma snd_shy: "length ys = n \<Longrightarrow> map snd (shy T \<delta> ys) = shiftp (vq T) \<delta> (map snd ys)"
  by (rule nth_equalityI) (simp_all add: shy_def shiftp_def)

lemma fst_shy: "length ys = n \<Longrightarrow> map fst (shy T \<delta> ys) = map fst ys"
  by (rule nth_equalityI) (simp_all add: shy_def)

lemma dpoly_shy:
  assumes "goodT T" "length ys = n"
  shows "dpoly (pds (shy T \<delta> ys)) m = dpoly (pds ys) m + smult (\<delta> m) (vq T)"
  using assms by (simp add: pds_def fst_shy snd_shy dpoly_shiftT)

lemma sct_shift:
  assumes "goodT T" "length ys = n"
  shows "sct (shy T \<delta> ys) = (\<lambda>m. sct ys m + \<delta> m)"
  using dpoly_shy[OF assms] vq(2)[of T] assms(1) by (simp add: sct_def secret_def fun_eq_iff goodT_def)

lemma shr_shift:
  assumes "goodT T" "length ys = n"
  shows "shr (shy T \<delta> ys) j = (\<lambda>m. shr ys j m + \<delta> m * poly (vq T) (pt j))"
  by (simp add: shr_def share_def dpoly_shy[OF assms] fun_eq_iff)

lemma shr_shift_in:
  assumes "goodT T" "length ys = n" "j \<in> T"
  shows "shr (shy T \<delta> ys) j = shr ys j"
  using vq(3)[of T j] assms by (simp add: shr_shift[OF assms(1,2)] goodT_def)

lemma crr_shift:
  assumes T: "goodT T" and len: "length ys = n"
  shows "crr (shy T \<delta> ys) = crr ys"
proof -
  let ?a = "a (map fst ys)" and ?us = "map snd ys"
  have "(\<lambda>m. share (mrg K0 ?a (shiftp (vq T) \<delta> ?us)) k m - (mrg K0 ?a (shiftp (vq T) \<delta> ?us) ! k) m)
      = (\<lambda>m. share (mrg K0 ?a ?us) k m - (mrg K0 ?a ?us ! k) m)" if "k \<in> set [t..<n]" for k
  proof -
    have kn: "k < n" using that by simp
    have l: "length ?us = n" using len by simp
    show ?thesis
      by (simp add: share_def dpoly_shiftT[OF T l] mrg_shiftT[OF T l kn] fun_eq_iff algebra_simps)
  qed
  then show ?thesis unfolding crr_def corrections_def pds_def by (simp add: fst_shy[OF len] snd_shy[OF len] cong: map_cong)
qed

lemma shy_nth_in:
  assumes "goodT T" "j \<in> T"
  shows "shy T \<delta> ys ! j = ys ! j"
proof -
  have "j < n" "poly (vq T) (pt j) = 0" using vq(3)[of T j] assms by (auto simp add: goodT_def)
  then show ?thesis by (simp add: shy_def)
qed

lemma shy_inv: "length ys = n \<Longrightarrow> shy T (\<lambda>m. - \<delta> m) (shy T \<delta> ys) = ys"
  by (rule nth_equalityI) (simp_all add: shy_def prod_eq_iff fun_eq_iff)

lemma shy_uniform:
  "map_spmf (shy T \<delta>) (iid n (spmf_of_set UNIV)) = (iid n (spmf_of_set UNIV) :: ('y0 \<times> ('m \<Rightarrow> 'f)) list spmf)"
proof -
  let ?A = "{xs :: ('y0 \<times> ('m \<Rightarrow> 'f)) list. length xs = n}"
  have inj: "inj_on (shy T \<delta>) ?A"
    by (rule inj_on_inverseI[where g = "shy T (\<lambda>m. - \<delta> m)"]) (simp add: shy_inv)
  have img: "shy T \<delta> ` ?A = ?A"
  proof (intro equalityI subsetI)
    fix y assume "y \<in> shy T \<delta> ` ?A"
    then obtain x where "y = shy T \<delta> x" by blast
    then show "y \<in> ?A" by simp
  next
    fix y assume y: "y \<in> ?A"
    have "shy T \<delta> (shy T (\<lambda>m. - \<delta> m) y) = y"
      using shy_inv[of y T "\<lambda>m. - \<delta> m"] y by simp
    moreover have "shy T (\<lambda>m. - \<delta> m) y \<in> ?A" by simp
    ultimately show "y \<in> shy T \<delta> ` ?A" by (metis image_eqI)
  qed
  show ?thesis unfolding iid_uniform_lists by (simp add: map_spmf_of_set_inj_on[OF inj] img)
qed

text \<open>While the known seats lie in T, the ideal oracle answers the same for the shifted pads.\<close>

lemma orc_shift:
  assumes T: "goodT T" and len: "length ys = n" and s: "known s \<subseteq> T"
  shows "orc False N \<sigma> (shy T \<delta> ys) ws kst fp ft fk s q = orc False N \<sigma> ys ws kst fp ft fk s q"
proof -
  have 1: "pap False \<sigma> (shy T \<delta> ys) fp j x s = pap False \<sigma> ys fp j x s" for j x
    using s shy_nth_in[OF T, of j \<delta> ys] by (auto simp add: pap_def)
  have 2: "pat False (shy T \<delta> ys) ws ft j v s = pat False ys ws ft j v s" for j v
    using s shr_shift_in[OF T len, of j \<delta>] by (auto simp add: pat_def)
  show ?thesis by (cases q) (simp_all add: orc_def gorc_def 1 2 pak_def)
qed

lemma lview_shift:
  assumes "goodT T" "length ys = n"
  shows "lview (shy T \<delta> ys) ws kst b = lview ys ws kst b"
  using assms by (simp add: lview_def fst_shy crr_shift)

lemma exec_shift:
  assumes T: "goodT T" and len: "length ys = n"
  shows "exec_gpv (orc False N \<sigma> (shy T \<delta> ys) ws kst fp ft fk) A' s0 \<bind> keep (\<lambda>(g, s'). known s' \<subseteq> T)
       = exec_gpv (orc False N \<sigma> ys ws kst fp ft fk) A' s0 \<bind> keep (\<lambda>(g, s'). known s' \<subseteq> T)"
proof -
  let ?Q1 = "orc False N \<sigma> (shy T \<delta> ys) ws kst fp ft fk" and ?Q2 = "orc False N \<sigma> ys ws kst fp ft fk"
  have "exec_gpv ?Q1 A' s0 \<bind> keep (\<lambda>(g, s'). \<not> \<not> known s' \<subseteq> T) = exec_gpv ?Q2 A' s0 \<bind> keep (\<lambda>(g, s'). \<not> \<not> known s' \<subseteq> T)"
  proof (rule exec_gpv_until[where bad = "\<lambda>s. \<not> known s \<subseteq> T"])
    show "?Q1 s x \<bind> keep (\<lambda>(y, s'). \<not> \<not> known s' \<subseteq> T) = ?Q2 s x \<bind> keep (\<lambda>(y, s'). \<not> \<not> known s' \<subseteq> T)"
      if "\<not> \<not> known s \<subseteq> T" for s x
      using that by (simp add: orc_shift[OF T len])
    show "\<not> known s' \<subseteq> T" if "\<not> known s \<subseteq> T" "(y, s') \<in> set_spmf (?Q1 s x)" for s x y s'
      using that orc_mono[of y s' False N \<sigma> _ ws kst fp ft fk s x] by blast
    show "\<not> known s' \<subseteq> T" if "\<not> known s \<subseteq> T" "(y, s') \<in> set_spmf (?Q2 s x)" for s x y s'
      using that orc_mono[of y s' False N \<sigma> _ ws kst fp ft fk s x] by blast
    show "\<not> \<not> known s0 \<subseteq> T" using T by (simp add: s0_def goodT_def)
  qed
  then show ?thesis by simp
qed

text \<open>The ideal run, cut to the runs that end with known set T.\<close>

definition cutT :: "nat set \<Rightarrow> ('g \<Rightarrow> ('sd, 'm \<Rightarrow> 'f) lstate \<Rightarrow> 'r spmf) \<Rightarrow> ('g \<times> ('sd, 'm \<Rightarrow> 'f) lstate) spmf \<Rightarrow> 'r spmf" where
  "cutT T h p = bind_spmf p (\<lambda>(g, s). if known s = T then h g s else return_pmf None)"

lemma cut_keep: "cutT T h (p \<bind> keep (\<lambda>(g, s'). known s' \<subseteq> T)) = cutT T h p"
  unfolding cutT_def bind_spmf_assoc
  by (rule bind_spmf_cong[OF refl]) (auto simp add: keep_def split: if_split_asm)

lemma cut_shift:
  assumes T: "goodT T" and len: "length ys = n"
  shows "cutT T h (exec_gpv (orc False N \<sigma> (shy T \<delta> ys) ws kst fp ft fk) (A (lview (shy T \<delta> ys) ws kst b)) s0)
       = cutT T h (exec_gpv (orc False N \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0)"
proof -
  have "cutT T h (exec_gpv (orc False N \<sigma> (shy T \<delta> ys) ws kst fp ft fk) (A (lview (shy T \<delta> ys) ws kst b)) s0)
      = cutT T h (exec_gpv (orc False N \<sigma> (shy T \<delta> ys) ws kst fp ft fk) (A (lview ys ws kst b)) s0 \<bind> keep (\<lambda>(g, s'). known s' \<subseteq> T))"
    by (simp add: cut_keep lview_shift[OF T len])
  also have "\<dots> = cutT T h (exec_gpv (orc False N \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0 \<bind> keep (\<lambda>(g, s'). known s' \<subseteq> T))"
    by (simp only: exec_shift[OF T len])
  also have "\<dots> = cutT T h (exec_gpv (orc False N \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0)"
    by (simp add: cut_keep)
  finally show ?thesis .
qed

text \<open>
  Adaptive privacy of the sharing, in the form used below. In the ideal game, shifting the
  sampled pads along the polynomial that is 1 at zero and vanishes on the seats known at the
  end of the run does not change the joint distribution of the run and the pads. The seats are
  opened adaptively; the argument goes over the set the run ends with.
\<close>

definition shx where
  "shx \<delta> = (\<lambda>(g, s, \<sigma>, ys). (g, s, \<sigma>, shy (known s) \<delta> ys))"

theorem run_shift:
  fixes A :: "_ \<Rightarrow> (bool, ('sd::finite, 'm \<Rightarrow> 'f) lquery, ('sd, 'y0 \<times> ('m \<Rightarrow> 'f), 'tg::finite, 'k) lresp) gpv"
  shows "map_spmf (shx \<delta>) (run False N b A) = run False N b A"
proof (rule spmf_eq_by_index[where I = "\<lambda>(g, s, \<sigma>, ys). known s"])
  fix x assume x: "x \<in> set_spmf (map_spmf (shx \<delta>) (run False N b A)) \<union> set_spmf (run False N b A)"
  obtain g s \<sigma>0 ys0 where xx: "x = (g, s, \<sigma>0, ys0)" by (cases x)
  define T where "T = known s"
  have "\<exists>\<sigma>' ys'. (g, s, \<sigma>', ys') \<in> set_spmf (run False N b A)"
    using x unfolding xx by (auto simp add: shx_def)
  then obtain \<sigma>' ys' where "(g, s, \<sigma>', ys') \<in> set_spmf (run False N b A)" by blast
  then have "linv N s" by (rule run_support(1))
  then have good: "goodT T" unfolding T_def by (rule linv_goodT)
  let ?Us = "iid n (spmf_of_set (UNIV :: 'sd set))"
  let ?Uy = "iid n (spmf_of_set (UNIV :: ('y0 \<times> ('m \<Rightarrow> 'f)) set))"
  let ?Up = "iid n (spmf_of_set (UNIV :: ('sd \<Rightarrow> 'y0 \<times> ('m \<Rightarrow> 'f)) set))"
  let ?Uw = "iid n (spmf_of_set (UNIV :: 'tg set))"
  let ?Ut = "iid n (spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'tg) set))"
  let ?Uk = "spmf_of_set (UNIV :: 'k set)"
  let ?Uf = "spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'k) set)"
  define Fz where "Fz \<sigma> z y = bind_spmf ?Up (\<lambda>fp. bind_spmf ?Uw (\<lambda>ws. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uk (\<lambda>kst. bind_spmf ?Uf (\<lambda>fk.
      cutT T (\<lambda>g s. return_spmf (g, s, \<sigma>, y)) (exec_gpv (orc False N \<sigma> z ws kst fp ft fk) (A (lview z ws kst b)) s0))))))"
    for \<sigma> :: "'sd list" and z y :: "('y0 \<times> ('m \<Rightarrow> 'f)) list"
  let ?K = "keep (\<lambda>y. (case y of (g, s, \<sigma>, ys) \<Rightarrow> known s) = (case x of (g, s, \<sigma>, ys) \<Rightarrow> known s))"
  have R: "run False N b A \<bind> ?K = bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf ?Uy (\<lambda>ys. Fz \<sigma> ys ys))"
    by (simp add: run_def Fz_def cutT_def bind_spmf_assoc bind_map_spmf o_def split_def keep_def xx T_def)
  have L1: "map_spmf (shx \<delta>) (run False N b A) \<bind> ?K = bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf ?Uy (\<lambda>ys. Fz \<sigma> ys (shy T \<delta> ys)))"
    by (simp add: run_def Fz_def cutT_def bind_spmf_assoc bind_map_spmf map_bind_spmf o_def split_def keep_def xx T_def shx_def cong: if_cong)
  have L2: "Fz \<sigma> ys (shy T \<delta> ys) = Fz \<sigma> (shy T \<delta> ys) (shy T \<delta> ys)" if "ys \<in> set_spmf ?Uy" for \<sigma> ys
  proof -
    have len: "length ys = n" using that by (rule set_iid_length)
    show ?thesis unfolding Fz_def by (simp only: cut_shift[OF good len])
  qed
  have L3: "bind_spmf ?Uy (\<lambda>ys. Fz \<sigma> (shy T \<delta> ys) (shy T \<delta> ys)) = bind_spmf ?Uy (\<lambda>ys. Fz \<sigma> ys ys)" for \<sigma>
  proof -
    have "bind_spmf ?Uy (\<lambda>ys. Fz \<sigma> (shy T \<delta> ys) (shy T \<delta> ys)) = bind_spmf (map_spmf (shy T \<delta>) ?Uy) (\<lambda>ys. Fz \<sigma> ys ys)"
      by (simp add: bind_map_spmf o_def)
    then show ?thesis by (simp only: shy_uniform)
  qed
  have "map_spmf (shx \<delta>) (run False N b A) \<bind> ?K = bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf ?Uy (\<lambda>ys. Fz \<sigma> (shy T \<delta> ys) (shy T \<delta> ys)))"
    unfolding L1 by (intro bind_spmf_cong[OF refl] L2)
  also have "\<dots> = bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf ?Uy (\<lambda>ys. Fz \<sigma> ys ys))" by (simp only: L3)
  finally show "map_spmf (shx \<delta>) (run False N b A) \<bind> ?K = run False N b A \<bind> ?K" by (simp only: R)
qed

section \<open>Guessing a uniform value\<close>

lemma scale_uniform:
  fixes c :: "'m \<Rightarrow> 'f" and c2 :: 'f
  assumes "c2 \<noteq> 0"
  shows "map_spmf (\<lambda>\<delta>. (\<lambda>m. c m + \<delta> m * c2)) (spmf_of_set UNIV) = spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set)"
proof -
  have inj: "inj_on (\<lambda>\<delta>. (\<lambda>m. c m + \<delta> m * c2)) (UNIV :: ('m \<Rightarrow> 'f) set)"
    using assms by (auto simp add: inj_on_def fun_eq_iff)
  have "range (\<lambda>\<delta>. (\<lambda>m. c m + \<delta> m * c2)) = (UNIV :: ('m \<Rightarrow> 'f) set)"
  proof (intro equalityI subsetI)
    fix y :: "'m \<Rightarrow> 'f"
    show "y \<in> range (\<lambda>\<delta>. (\<lambda>m. c m + \<delta> m * c2))"
      by (rule image_eqI[where x = "\<lambda>m. (y m - c m) / c2"]) (use assms in \<open>simp_all add: fun_eq_iff\<close>)
  qed simp
  then show ?thesis by (simp add: map_spmf_of_set_inj_on[OF inj])
qed

lemma guess_scale:
  fixes L :: "('m \<Rightarrow> 'f) set" and c2 :: 'f
  assumes "c2 \<noteq> 0" "card L \<le> q"
  shows "spmf (map_spmf (\<lambda>\<delta>. (\<lambda>m. c m + \<delta> m * c2) \<in> L) (spmf_of_set UNIV)) True \<le> real q / real CARD('m \<Rightarrow> 'f)"
proof -
  have "map_spmf (\<lambda>\<delta>. (\<lambda>m. c m + \<delta> m * c2) \<in> L) (spmf_of_set UNIV)
      = map_spmf (\<lambda>z. z \<in> L) (map_spmf (\<lambda>\<delta>. (\<lambda>m. c m + \<delta> m * c2)) (spmf_of_set UNIV))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (\<lambda>z. z \<in> L) (spmf_of_set UNIV)" by (simp only: scale_uniform[OF assms(1)])
  finally have "spmf (map_spmf (\<lambda>\<delta>. (\<lambda>m. c m + \<delta> m * c2) \<in> L) (spmf_of_set UNIV)) True
      = measure (measure_spmf (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set))) L"
    by (simp add: spmf_pred_conv_measure)
  also have "\<dots> = real (card L) / real CARD('m \<Rightarrow> 'f)" by (simp add: measure_spmf_of_set)
  also have "\<dots> \<le> real q / real CARD('m \<Rightarrow> 'f)" using assms(2) by (simp add: divide_right_mono)
  finally show ?thesis .
qed

lemma guess_mem:
  fixes L :: "'x::finite set"
  assumes "card L \<le> q"
  shows "spmf (map_spmf (\<lambda>z. z \<in> L) (spmf_of_set UNIV)) True \<le> real q / real CARD('x)"
proof -
  have "spmf (map_spmf (\<lambda>z. z \<in> L) (spmf_of_set UNIV)) True = measure (measure_spmf (spmf_of_set (UNIV :: 'x set))) L"
    by (simp add: spmf_pred_conv_measure)
  also have "\<dots> = real (card L) / real CARD('x)" by (simp add: measure_spmf_of_set)
  also have "\<dots> \<le> real q / real CARD('x)" using assms by (simp add: divide_right_mono)
  finally show ?thesis .
qed

lemma spmf_bind_const_eq:
  assumes c: "\<And>x. x \<in> set_spmf p \<Longrightarrow> spmf (f x) y = c" and ll: "lossless_spmf p"
  shows "spmf (bind_spmf p f) y = c"
proof -
  from ll have "set_spmf p \<noteq> {}" by (auto simp add: set_spmf_eq_empty)
  then obtain x0 where x0: "x0 \<in> set_spmf p" by auto
  have le: "spmf (bind_spmf p f) y \<le> spmf (bind_spmf p (\<lambda>_. f x0)) y" by (rule spmf_bind_mono) (simp add: c x0)
  have ge: "spmf (bind_spmf p (\<lambda>_. f x0)) y \<le> spmf (bind_spmf p f) y" by (rule spmf_bind_mono) (simp add: c x0)
  have "bind_spmf p (\<lambda>_. f x0) = f x0" using ll by (simp add: bind_spmf_const lossless_weight_spmfD)
  then show ?thesis using le ge c[OF x0] by simp
qed

lemma guess_after:
  assumes "\<And>y. y \<in> set_spmf q \<Longrightarrow> spmf (map_spmf (\<lambda>z. P z y) p) True \<le> c" and "0 \<le> c"
  shows "spmf (bind_spmf p (\<lambda>z. bind_spmf q (\<lambda>y. return_spmf (P z y)))) True \<le> c"
proof -
  have eq: "bind_spmf p (\<lambda>z. bind_spmf q (\<lambda>y. return_spmf (P z y))) = bind_spmf q (\<lambda>y. map_spmf (\<lambda>z. P z y) p)"
    unfolding map_spmf_conv_bind_spmf by (rule bind_commute_spmf)
  show ?thesis unfolding eq by (rule spmf_bind_le_const) (fact assms)+
qed

lemma spmf_or_le: "spmf (map_spmf (\<lambda>x. P x \<or> Q x) p) True \<le> spmf (map_spmf P p) True + spmf (map_spmf Q p) True"
proof -
  have "{x. P x \<or> Q x} = {x. P x} \<union> {x. Q x}" by auto
  then show ?thesis unfolding spmf_pred_conv_measure
    using measure_Un_le[of "{x. P x}" "measure_spmf p" "{x. Q x}"] by simp
qed

lemma spmf_ex_le: "spmf (map_spmf (\<lambda>x. \<exists>j<k. P j x) p) True \<le> (\<Sum>j<(k::nat). spmf (map_spmf (P j) p) True)"
proof (induction k)
  case 0
  show ?case by (simp add: spmf_pred_conv_measure)
next
  case (Suc k)
  have "(\<lambda>x. \<exists>j<Suc k. P j x) = (\<lambda>x. (\<exists>j<k. P j x) \<or> P k x)" by (auto simp add: fun_eq_iff less_Suc_eq)
  then have "spmf (map_spmf (\<lambda>x. \<exists>j<Suc k. P j x) p) True
      \<le> spmf (map_spmf (\<lambda>x. \<exists>j<k. P j x) p) True + spmf (map_spmf (P k) p) True"
    using spmf_or_le[of "\<lambda>x. \<exists>j<k. P j x" "P k" p] by simp
  then show ?case using Suc.IH by simp
qed

lemma card_sect1:
  assumes "finite S"
  shows "card {v. (j, v) \<in> S} \<le> card S"
  by (rule card_inj_on_le[where f = "\<lambda>v. (j, v)", OF _ _ assms]) (auto simp add: inj_on_def)

lemma card_sect2:
  assumes "finite S"
  shows "card {z. (z, j) \<in> S} \<le> card S"
  by (rule card_inj_on_le[where f = "\<lambda>z. (z, j)", OF _ _ assms]) (auto simp add: inj_on_def)

section \<open>The three guesses\<close>

definition khit where "khit = (\<lambda>(g, s, \<sigma>, ys). sct ys \<in> klog s)"
definition thit where "thit j = (\<lambda>(g, s, \<sigma>, ys). (j, shr ys j) \<in> tlog s)"
definition phit where "phit j = (\<lambda>(g, s, \<sigma>, ys). (\<sigma> ! j, j) \<in> plog s)"

text \<open>The bound on the adversary's queries, on the runs of the ideal oracle: at most qp logged
  pad queries, qt logged tag queries and qk key queries.\<close>

definition qbound where
  "qbound A qp qt qk \<longleftrightarrow> (\<forall>N \<sigma> ys ws kst fp ft fk v g s.
     (g, s) \<in> set_spmf (exec_gpv (orc False N \<sigma> ys ws kst fp ft fk) (A v) s0)
     \<longrightarrow> finite (plog s) \<and> card (plog s) \<le> qp \<and> finite (tlog s) \<and> card (tlog s) \<le> qt \<and> card (klog s) \<le> qk)"

lemma run_qb:
  assumes "qbound A qp qt qk" "(g, s, \<sigma>, ys) \<in> set_spmf (run False N b A)"
  shows "finite (plog s) \<and> card (plog s) \<le> qp \<and> finite (tlog s) \<and> card (tlog s) \<le> qt \<and> card (klog s) \<le> qk"
proof -
  from assms(2) obtain \<sigma>' ys' ws kst fp ft fk
    where "(g, s) \<in> set_spmf (exec_gpv (orc False N \<sigma>' ys' ws kst fp ft fk) (A (lview ys' ws kst b)) s0)"
    by (auto simp add: run_def)
  with assms(1) show ?thesis unfolding qbound_def by blast
qed

text \<open>The value at zero. In the ideal game it is never read, and the shift moves it by any
  amount without changing the run: a key query names it with probability at most qk over the
  number of values.\<close>

lemma key_hit:
  fixes A :: "_ \<Rightarrow> (bool, ('sd::finite, 'm \<Rightarrow> 'f) lquery, ('sd, 'y0 \<times> ('m \<Rightarrow> 'f), 'tg::finite, 'k) lresp) gpv"
  assumes qb: "qbound A qp qt qk"
  shows "spmf (map_spmf khit (run False N b A)) True \<le> real qk / real CARD('m \<Rightarrow> 'f)"
proof -
  let ?R = "run False N b A"
  define h where "h \<delta> x = (case x of (g :: bool, s :: ('sd, 'm \<Rightarrow> 'f) lstate, \<sigma> :: 'sd list, ys :: ('y0 \<times> ('m \<Rightarrow> 'f)) list)
      \<Rightarrow> (\<lambda>m. sct ys m + \<delta> m * 1) \<in> klog s)" for \<delta> :: "'m \<Rightarrow> 'f" and x
  have each: "spmf (map_spmf khit ?R) True = spmf (map_spmf (h \<delta>) ?R) True" for \<delta>
  proof -
    have "map_spmf khit ?R = map_spmf khit (map_spmf (shx \<delta>) ?R)" by (simp only: run_shift)
    also have "\<dots> = map_spmf (h \<delta>) ?R"
      unfolding spmf.map_comp
    proof (rule map_spmf_cong[OF refl])
      fix x assume x: "x \<in> set_spmf ?R"
      obtain g s \<sigma> ys where xx: "x = (g, s, \<sigma>, ys)" by (cases x)
      have good: "goodT (known s)" and len: "length ys = n"
        using x run_support[of g s \<sigma> ys False N b A] linv_goodT unfolding xx by auto
      show "(khit \<circ> shx \<delta>) x = h \<delta> x"
        by (simp add: xx khit_def shx_def h_def sct_shift[OF good len])
    qed
    finally show ?thesis by simp
  qed
  have "spmf (map_spmf khit ?R) True = spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>\<delta>. bind_spmf ?R (\<lambda>x. return_spmf (h \<delta> x)))) True"
  proof (rule spmf_bind_const_eq[symmetric])
    fix \<delta> :: "'m \<Rightarrow> 'f"
    show "spmf (bind_spmf ?R (\<lambda>x. return_spmf (h \<delta> x))) True = spmf (map_spmf khit ?R) True"
      using each[of \<delta>] by (simp add: map_spmf_conv_bind_spmf)
  qed simp
  also have "\<dots> \<le> real qk / real CARD('m \<Rightarrow> 'f)"
  proof (rule guess_after)
    fix x assume x: "x \<in> set_spmf ?R"
    obtain g s \<sigma> ys where xx: "x = (g, s, \<sigma>, ys)" by (cases x)
    have c: "card (klog s) \<le> qk" using run_qb[OF qb] x unfolding xx by blast
    have "spmf (map_spmf (\<lambda>\<delta>. (\<lambda>m. sct ys m + \<delta> m * 1) \<in> klog s) (spmf_of_set UNIV)) True \<le> real qk / real CARD('m \<Rightarrow> 'f)"
      by (rule guess_scale) (simp_all add: c)
    then show "spmf (map_spmf (\<lambda>\<delta>. h \<delta> x) (spmf_of_set UNIV)) True \<le> real qk / real CARD('m \<Rightarrow> 'f)"
      by (simp add: h_def xx)
  qed simp
  finally show ?thesis .
qed

text \<open>The share of a seat that is never opened. The shift moves it by a nonzero multiple.\<close>

lemma tag_hit_decl:
  fixes A :: "_ \<Rightarrow> (bool, ('sd::finite, 'm \<Rightarrow> 'f) lquery, ('sd, 'y0 \<times> ('m \<Rightarrow> 'f), 'tg::finite, 'k) lresp) gpv"
  assumes qb: "qbound A qp qt qk" and j: "j < n" "j \<notin> K0"
  shows "spmf (map_spmf (thit j) (run False {j} b A)) True \<le> real qt / real CARD('m \<Rightarrow> 'f)"
proof -
  let ?R = "run False {j} b A"
  define h where "h \<delta> x = (case x of (g :: bool, s :: ('sd, 'm \<Rightarrow> 'f) lstate, \<sigma> :: 'sd list, ys :: ('y0 \<times> ('m \<Rightarrow> 'f)) list)
      \<Rightarrow> (\<lambda>m. shr ys j m + \<delta> m * poly (vq (known s)) (pt j)) \<in> {v. (j, v) \<in> tlog s})" for \<delta> :: "'m \<Rightarrow> 'f" and x
  have each: "spmf (map_spmf (thit j) ?R) True = spmf (map_spmf (h \<delta>) ?R) True" for \<delta>
  proof -
    have "map_spmf (thit j) ?R = map_spmf (thit j) (map_spmf (shx \<delta>) ?R)" by (simp only: run_shift)
    also have "\<dots> = map_spmf (h \<delta>) ?R"
      unfolding spmf.map_comp
    proof (rule map_spmf_cong[OF refl])
      fix x assume x: "x \<in> set_spmf ?R"
      obtain g s \<sigma> ys where xx: "x = (g, s, \<sigma>, ys)" by (cases x)
      have good: "goodT (known s)" and len: "length ys = n"
        using x run_support[of g s \<sigma> ys False "{j}" b A] linv_goodT unfolding xx by auto
      show "(thit j \<circ> shx \<delta>) x = h \<delta> x"
        by (simp add: xx thit_def shx_def h_def shr_shift[OF good len])
    qed
    finally show ?thesis by simp
  qed
  have "spmf (map_spmf (thit j) ?R) True = spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>\<delta>. bind_spmf ?R (\<lambda>x. return_spmf (h \<delta> x)))) True"
  proof (rule spmf_bind_const_eq[symmetric])
    fix \<delta> :: "'m \<Rightarrow> 'f"
    show "spmf (bind_spmf ?R (\<lambda>x. return_spmf (h \<delta> x))) True = spmf (map_spmf (thit j) ?R) True"
      using each[of \<delta>] by (simp add: map_spmf_conv_bind_spmf)
  qed simp
  also have "\<dots> \<le> real qt / real CARD('m \<Rightarrow> 'f)"
  proof (rule guess_after)
    fix x assume x: "x \<in> set_spmf ?R"
    obtain g s \<sigma> ys where xx: "x = (g, s, \<sigma>, ys)" by (cases x)
    have inv: "linv {j} s" using x run_support(1)[of g s \<sigma> ys False "{j}" b A] unfolding xx by simp
    have nz: "poly (vq (known s)) (pt j) \<noteq> 0"
      by (rule vq_nz) (use inv j in \<open>auto simp add: linv_def\<close>)
    have "finite (tlog s)" "card (tlog s) \<le> qt" using run_qb[OF qb] x unfolding xx by blast+
    then have c: "card {v. (j, v) \<in> tlog s} \<le> qt" using card_sect1[of "tlog s" j] by linarith
    have "spmf (map_spmf (\<lambda>\<delta>. (\<lambda>m. shr ys j m + \<delta> m * poly (vq (known s)) (pt j)) \<in> {v. (j, v) \<in> tlog s}) (spmf_of_set UNIV)) True
        \<le> real qt / real CARD('m \<Rightarrow> 'f)"
      by (rule guess_scale[OF nz c])
    then show "spmf (map_spmf (\<lambda>\<delta>. h \<delta> x) (spmf_of_set UNIV)) True \<le> real qt / real CARD('m \<Rightarrow> 'f)"
      by (simp add: h_def xx)
  qed simp
  finally show ?thesis .
qed

text \<open>The seed of a seat that is never opened: the ideal oracle does not read it.\<close>

lemma orc_seed:
  assumes "j \<notin> known s"
  shows "orc False {j} (\<sigma>[j := z]) ys ws kst fp ft fk s q = orc False {j} \<sigma> ys ws kst fp ft fk s q"
proof -
  have 1: "pap False (\<sigma>[j := z]) ys fp j' x s = pap False \<sigma> ys fp j' x s" for j' x
  proof (cases "j' = j")
    case True
    then show ?thesis using assms by (simp add: pap_def)
  next
    case False
    have "\<sigma>[j := z] ! j' = \<sigma> ! j'" by (rule nth_list_update_neq) (use False in auto)
    then show ?thesis by (simp add: pap_def)
  qed
  have 2: "\<sigma>[j := z] ! j' = \<sigma> ! j'" if "j' \<noteq> j" for j'
    by (rule nth_list_update_neq) (use that in auto)
  show ?thesis by (cases q) (auto simp add: orc_def gorc_def 1 2)
qed

lemma exec_seed:
  assumes j: "j \<notin> K0"
  shows "exec_gpv (orc False {j} (\<sigma>[j := z]) ys ws kst fp ft fk) A' s0 = exec_gpv (orc False {j} \<sigma> ys ws kst fp ft fk) A' s0"
proof -
  let ?Q1 = "orc False {j} (\<sigma>[j := z]) ys ws kst fp ft fk" and ?Q2 = "orc False {j} \<sigma> ys ws kst fp ft fk"
  have nk: "j \<notin> known s" if "(g, s) \<in> set_spmf (exec_gpv (orc False {j} \<sigma>' ys ws kst fp ft fk) A' s0)" for g s \<sigma>'
    using exec_linv[OF that] j by (auto simp add: linv_def)
  have all: "p \<bind> keep (\<lambda>(g, s'). \<not> j \<in> known s') = p" if "\<And>g s. (g, s) \<in> set_spmf p \<Longrightarrow> j \<notin> known s"
    for p :: "('g \<times> ('sd, 'm \<Rightarrow> 'f) lstate) spmf"
  proof -
    have "p \<bind> keep (\<lambda>(g, s'). \<not> j \<in> known s') = p \<bind> return_spmf"
      by (rule bind_spmf_cong[OF refl]) (use that in \<open>auto simp add: keep_def\<close>)
    then show ?thesis by simp
  qed
  have "exec_gpv ?Q1 A' s0 \<bind> keep (\<lambda>(g, s'). \<not> j \<in> known s') = exec_gpv ?Q2 A' s0 \<bind> keep (\<lambda>(g, s'). \<not> j \<in> known s')"
  proof (rule exec_gpv_until[where bad = "\<lambda>s. j \<in> known s"])
    show "?Q1 s x \<bind> keep (\<lambda>(y, s'). \<not> j \<in> known s') = ?Q2 s x \<bind> keep (\<lambda>(y, s'). \<not> j \<in> known s')" if "\<not> j \<in> known s" for s x
      using that by (simp add: orc_seed)
    show "j \<in> known s'" if "j \<in> known s" "(y, s') \<in> set_spmf (?Q1 s x)" for s x y s'
      using that orc_mono[of y s' False "{j}" "\<sigma>[j := z]" ys ws kst fp ft fk s x] by blast
    show "j \<in> known s'" if "j \<in> known s" "(y, s') \<in> set_spmf (?Q2 s x)" for s x y s'
      using that orc_mono[of y s' False "{j}" \<sigma> ys ws kst fp ft fk s x] by blast
    show "\<not> j \<in> known s0" using j by (simp add: s0_def)
  qed
  moreover have "exec_gpv ?Q1 A' s0 \<bind> keep (\<lambda>(g, s'). \<not> j \<in> known s') = exec_gpv ?Q1 A' s0" by (rule all) (rule nk)
  moreover have "exec_gpv ?Q2 A' s0 \<bind> keep (\<lambda>(g, s'). \<not> j \<in> known s') = exec_gpv ?Q2 A' s0" by (rule all) (rule nk)
  ultimately show ?thesis by simp
qed

lemma iid_split:
  assumes "j < n"
  shows "map_spmf (\<lambda>\<sigma>. (\<sigma>[j := c0], \<sigma> ! j)) (iid n (spmf_of_set (UNIV :: 'x::finite set)))
       = map_spmf (\<lambda>(\<sigma>, z). (\<sigma>[j := c0], z)) (pair_spmf (iid n (spmf_of_set UNIV)) (spmf_of_set UNIV))"
proof -
  let ?A = "{xs :: 'x list. length xs = n} \<times> (UNIV :: 'x set)"
  let ?D = "pair_spmf (iid n (spmf_of_set (UNIV :: 'x set))) (spmf_of_set (UNIV :: 'x set))"
  have fu: "finite (UNIV :: 'x set)" by simp
  have D: "?D = spmf_of_set ?A" by (simp add: iid_uniform_lists pair_spmf_of_set[OF finite_len fu])
  have w: "map_spmf fst ?D = iid n (spmf_of_set UNIV)" by (simp add: lossless_weight_spmfD)
  have inv: "map_spmf (\<lambda>(\<sigma>, z). (\<sigma>[j := z], \<sigma> ! j)) ?D = ?D"
    unfolding D by (rule uniform_invol) (use assms in \<open>auto simp add: finite_len\<close>)
  have "map_spmf (\<lambda>(\<sigma>, z). (\<sigma>[j := c0], z)) ?D = map_spmf (\<lambda>(\<sigma>, z). (\<sigma>[j := c0], z)) (map_spmf (\<lambda>(\<sigma>, z). (\<sigma>[j := z], \<sigma> ! j)) ?D)"
    by (simp only: inv)
  also have "\<dots> = map_spmf (\<lambda>x. ((fst x)[j := c0], fst x ! j)) ?D"
    by (simp add: spmf.map_comp o_def split_def)
  also have "\<dots> = map_spmf (\<lambda>\<sigma>. (\<sigma>[j := c0], \<sigma> ! j)) (map_spmf fst ?D)"
    by (simp only: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (\<lambda>\<sigma>. (\<sigma>[j := c0], \<sigma> ! j)) (iid n (spmf_of_set UNIV))"
    by (simp only: w)
  finally show ?thesis by simp
qed

lemma pad_hit_decl:
  fixes A :: "_ \<Rightarrow> (bool, ('sd::finite, 'm \<Rightarrow> 'f) lquery, ('sd, 'y0 \<times> ('m \<Rightarrow> 'f), 'tg::finite, 'k) lresp) gpv"
  assumes qb: "qbound A qp qt qk" and j: "j < n" "j \<notin> K0"
  shows "spmf (map_spmf (phit j) (run False {j} b A)) True \<le> real qp / real CARD('sd)"
proof -
  let ?Us = "iid n (spmf_of_set (UNIV :: 'sd set))"
  let ?Uy = "iid n (spmf_of_set (UNIV :: ('y0 \<times> ('m \<Rightarrow> 'f)) set))"
  let ?Up = "iid n (spmf_of_set (UNIV :: ('sd \<Rightarrow> 'y0 \<times> ('m \<Rightarrow> 'f)) set))"
  let ?Uw = "iid n (spmf_of_set (UNIV :: 'tg set))"
  let ?Ut = "iid n (spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'tg) set))"
  let ?Uk = "spmf_of_set (UNIV :: 'k set)"
  let ?Uf = "spmf_of_set (UNIV :: (('m \<Rightarrow> 'f) \<Rightarrow> 'k) set)"
  define CH where "CH \<sigma> = bind_spmf ?Uy (\<lambda>ys. bind_spmf ?Up (\<lambda>fp. bind_spmf ?Uw (\<lambda>ws. bind_spmf ?Ut (\<lambda>ft. bind_spmf ?Uk (\<lambda>kst. bind_spmf ?Uf (\<lambda>fk.
      exec_gpv (orc False {j} \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0))))))" for \<sigma>
  have CHs: "CH (\<sigma>[j := c0]) = CH \<sigma>" for \<sigma> c0 unfolding CH_def by (simp add: exec_seed[OF j(2)])
  have CHq: "finite (plog (snd y)) \<and> card (plog (snd y)) \<le> qp" if "y \<in> set_spmf (CH \<sigma>)" for y \<sigma>
  proof -
    from that obtain ys ws kst fp ft fk
      where "(fst y, snd y) \<in> set_spmf (exec_gpv (orc False {j} \<sigma> ys ws kst fp ft fk) (A (lview ys ws kst b)) s0)"
      by (auto simp add: CH_def)
    with qb show ?thesis unfolding qbound_def by blast
  qed
  have "map_spmf (phit j) (run False {j} b A) = bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf (CH \<sigma>) (\<lambda>y. return_spmf ((\<sigma> ! j, j) \<in> plog (snd y))))"
    by (simp add: run_def CH_def phit_def map_spmf_conv_bind_spmf bind_spmf_assoc split_def)
  also have "\<dots> = bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf (CH (\<sigma>[j := undefined])) (\<lambda>y. return_spmf ((\<sigma> ! j, j) \<in> plog (snd y))))"
    by (simp add: CHs)
  also have "\<dots> = bind_spmf (map_spmf (\<lambda>\<sigma>. (\<sigma>[j := undefined], \<sigma> ! j)) ?Us) (\<lambda>(\<sigma>', z). bind_spmf (CH \<sigma>') (\<lambda>y. return_spmf ((z, j) \<in> plog (snd y))))"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf (spmf_of_set UNIV) (\<lambda>z. bind_spmf (CH (\<sigma>[j := undefined])) (\<lambda>y. return_spmf ((z, j) \<in> plog (snd y)))))"
    by (simp add: iid_split[OF j(1)] bind_map_spmf o_def pair_spmf_alt_def bind_spmf_assoc split_def)
  finally have eq: "spmf (map_spmf (phit j) (run False {j} b A)) True
      = spmf (bind_spmf ?Us (\<lambda>\<sigma>. bind_spmf (spmf_of_set UNIV) (\<lambda>z. bind_spmf (CH (\<sigma>[j := undefined])) (\<lambda>y. return_spmf ((z, j) \<in> plog (snd y)))))) True"
    by simp
  show ?thesis unfolding eq
  proof (rule spmf_bind_le_const)
    fix \<sigma> :: "'sd list"
    show "spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>z. bind_spmf (CH (\<sigma>[j := undefined])) (\<lambda>y. return_spmf ((z, j) \<in> plog (snd y))))) True
        \<le> real qp / real CARD('sd)"
    proof (rule guess_after)
      fix y assume y: "y \<in> set_spmf (CH (\<sigma>[j := undefined]))"
      have "card {z. (z, j) \<in> plog (snd y)} \<le> qp" using CHq[OF y] card_sect2[of "plog (snd y)" j] by linarith
      then have "spmf (map_spmf (\<lambda>z. z \<in> {z. (z, j) \<in> plog (snd y)}) (spmf_of_set UNIV)) True \<le> real qp / real CARD('sd)"
        by (rule guess_mem)
      then show "spmf (map_spmf (\<lambda>z. (z, j) \<in> plog (snd y)) (spmf_of_set UNIV)) True \<le> real qp / real CARD('sd)" by simp
    qed simp
  qed simp
qed

section \<open>A seat that is opened later: the guess came before the opening\<close>

text \<open>
  A logged query at seat j was made while j was not known. Compare the ideal game with the one
  that declines to open j: they agree until j is opened, and from then on the first logs nothing
  more for j. So an event of the logs at seat j is at least as likely when j is never opened.
\<close>

lemma decl_le:
  assumes j: "j \<notin> K0" and ll: "lossless_gpv \<I>_full A'"
    and E: "\<And>s1 s2 :: ('sd, 'm \<Rightarrow> 'f) lstate. {x. (x, j) \<in> plog s1} \<subseteq> {x. (x, j) \<in> plog s2}
        \<Longrightarrow> {v. (j, v) \<in> tlog s1} \<subseteq> {v. (j, v) \<in> tlog s2} \<Longrightarrow> E s1 \<Longrightarrow> E s2"
  shows "spmf (map_spmf (\<lambda>(g, s). E s) (exec_gpv (orc False {} \<sigma> ys ws kst fp ft fk) A' s0)) True
       \<le> spmf (map_spmf (\<lambda>(g, s). E s) (exec_gpv (orc False {j} \<sigma> ys ws kst fp ft fk) A' s0)) True"
proof -
  let ?O1 = "orc False {} \<sigma> ys ws kst fp ft fk" and ?O2 = "orc False {j} \<sigma> ys ws kst fp ft fk"
  define X where "X = (\<lambda>(s1 :: ('sd, 'm \<Rightarrow> 'f) lstate) (s2 :: ('sd, 'm \<Rightarrow> 'f) lstate). s1 = s2 \<and> j \<notin> known s2 \<and> \<not> decl s2)"
  define XB where "XB = (\<lambda>(s1 :: ('sd, 'm \<Rightarrow> 'f) lstate) (s2 :: ('sd, 'm \<Rightarrow> 'f) lstate).
      {x. (x, j) \<in> plog s1} \<subseteq> {x. (x, j) \<in> plog s2} \<and> {v. (j, v) \<in> tlog s1} \<subseteq> {v. (j, v) \<in> tlog s2})"
  let ?R = "\<lambda>(a, s1') (b, s2'). (j \<in> known s1') = decl s2' \<and> (if decl s2' then XB s1' s2' else a = b \<and> X s1' s2')"
  have XBE: "E s2" if "XB s1 s2" "E s1" for s1 s2
    by (rule E[of s1 s2]) (use that in \<open>simp_all add: XB_def\<close>)
  have rel: "rel_spmf ?R (exec_gpv ?O1 A' s0) (exec_gpv ?O2 A' s0)"
  proof (rule exec_gpv_oracle_bisim_bad_plossless[where X = X and X_bad = XB and ?bad1.0 = "\<lambda>s. j \<in> known s" and ?bad2.0 = decl and \<I> = \<I>_full])
    show "if decl s0 then XB s0 s0 else X s0 s0" using j by (simp add: X_def s0_def)
    show "(j \<in> known s0) = decl s0" using j by (simp add: s0_def)
    show "rel_spmf ?R (?O1 s1 x) (?O2 s2 x)" if "X s1 s2" for s1 s2 x
      using that by (cases x) (auto simp add: X_def XB_def orc_def gorc_def)
    show "callee_invariant_on ?O1 (\<lambda>s1. j \<in> known s1 \<and> XB s1 s2) \<I>_full" for s2
      by unfold_locales (auto simp add: XB_def orc_def gorc_def split: lquery.split_asm if_split_asm)
    show "callee_invariant_on ?O2 (\<lambda>s2. decl s2 \<and> XB s1 s2) \<I>_full" for s1
      by unfold_locales (auto simp add: XB_def orc_def gorc_def split: lquery.split_asm if_split_asm)
    show "lossless_spmf (?O1 s1 x)" for s1 x by (simp add: orc_def)
    show "lossless_spmf (?O2 s2 x)" for s2 x by (simp add: orc_def)
    show "plossless_gpv \<I>_full A'" by (rule lossless_imp_plossless_gpv[OF ll]) simp
    show "\<I>_full \<turnstile>c ?O1 s1 \<surd>" for s1 by simp
    show "\<I>_full \<turnstile>c ?O2 s2 \<surd>" for s2 by simp
    show "\<I>_full \<turnstile>g A' \<surd>" by simp
  qed
  have "measure (measure_spmf (exec_gpv ?O1 A' s0)) {x. case x of (g, s) \<Rightarrow> E s}
      \<le> measure (measure_spmf (exec_gpv ?O2 A' s0)) {y. \<exists>x\<in>{x. case x of (g, s) \<Rightarrow> E s}. ?R x y}"
    by (rule rel_spmf_measureD[OF rel])
  also have "\<dots> \<le> measure (measure_spmf (exec_gpv ?O2 A' s0)) {x. case x of (g, s) \<Rightarrow> E s}"
  proof (rule measure_spmf.finite_measure_mono)
    show "{y. \<exists>x\<in>{x. case x of (g, s) \<Rightarrow> E s}. ?R x y} \<subseteq> {x. case x of (g, s) \<Rightarrow> E s}"
    proof (rule subsetI)
      fix y assume "y \<in> {y. \<exists>x\<in>{x. case x of (g, s) \<Rightarrow> E s}. ?R x y}"
      then obtain x where x: "case x of (g, s) \<Rightarrow> E s" and r: "?R x y" by blast
      obtain g1 s1 where xx: "x = (g1, s1)" by (cases x)
      obtain g2 s2 where yy: "y = (g2, s2)" by (cases y)
      have e1: "E s1" using x by (simp add: xx)
      have "E s2"
      proof (cases "decl s2")
        case True
        then have "XB s1 s2" using r by (simp add: xx yy)
        then show ?thesis using e1 XBE by blast
      next
        case False
        then have "X s1 s2" using r by (simp add: xx yy)
        then show ?thesis using e1 by (simp add: X_def)
      qed
      then show "y \<in> {x. case x of (g, s) \<Rightarrow> E s}" by (simp add: yy)
    qed
  qed simp
  finally show ?thesis by (simp only: spmf_pred_conv_measure)
qed

lemma hit_decl:
  fixes A :: "_ \<Rightarrow> (bool, ('sd::finite, 'm \<Rightarrow> 'f) lquery, ('sd, 'y0 \<times> ('m \<Rightarrow> 'f), 'tg::finite, 'k) lresp) gpv"
  assumes ll: "\<And>v. lossless_gpv \<I>_full (A v)" and j: "j \<notin> K0"
  shows "spmf (map_spmf (thit j) (run False {} b A)) True \<le> spmf (map_spmf (thit j) (run False {j} b A)) True"
    and "spmf (map_spmf (phit j) (run False {} b A)) True \<le> spmf (map_spmf (phit j) (run False {j} b A)) True"
proof -
  have t: "spmf (map_spmf (thit j) (map_spmf (\<lambda>(g, s). (g, s, \<sigma>, ys)) (exec_gpv (orc False {} \<sigma> ys ws kst fp ft fk) (A v) s0))) True
      \<le> spmf (map_spmf (thit j) (map_spmf (\<lambda>(g, s). (g, s, \<sigma>, ys)) (exec_gpv (orc False {j} \<sigma> ys ws kst fp ft fk) (A v) s0))) True"
    for \<sigma> :: "'sd list" and ys :: "('y0 \<times> ('m \<Rightarrow> 'f)) list" and ws kst fp ft fk v
  proof -
    have "spmf (map_spmf (\<lambda>(g, s). (j, shr ys j) \<in> tlog s) (exec_gpv (orc False {} \<sigma> ys ws kst fp ft fk) (A v) s0)) True
        \<le> spmf (map_spmf (\<lambda>(g, s). (j, shr ys j) \<in> tlog s) (exec_gpv (orc False {j} \<sigma> ys ws kst fp ft fk) (A v) s0)) True"
      by (rule decl_le[OF j ll]) auto
    then show ?thesis by (simp add: spmf.map_comp o_def split_def thit_def)
  qed
  have p: "spmf (map_spmf (phit j) (map_spmf (\<lambda>(g, s). (g, s, \<sigma>, ys)) (exec_gpv (orc False {} \<sigma> ys ws kst fp ft fk) (A v) s0))) True
      \<le> spmf (map_spmf (phit j) (map_spmf (\<lambda>(g, s). (g, s, \<sigma>, ys)) (exec_gpv (orc False {j} \<sigma> ys ws kst fp ft fk) (A v) s0))) True"
    for \<sigma> :: "'sd list" and ys :: "('y0 \<times> ('m \<Rightarrow> 'f)) list" and ws kst fp ft fk v
  proof -
    have "spmf (map_spmf (\<lambda>(g, s). (\<sigma> ! j, j) \<in> plog s) (exec_gpv (orc False {} \<sigma> ys ws kst fp ft fk) (A v) s0)) True
        \<le> spmf (map_spmf (\<lambda>(g, s). (\<sigma> ! j, j) \<in> plog s) (exec_gpv (orc False {j} \<sigma> ys ws kst fp ft fk) (A v) s0)) True"
      by (rule decl_le[OF j ll]) auto
    then show ?thesis by (simp add: spmf.map_comp o_def split_def phit_def)
  qed
  show "spmf (map_spmf (thit j) (run False {} b A)) True \<le> spmf (map_spmf (thit j) (run False {j} b A)) True"
    unfolding run_def map_bind_spmf o_def by (intro spmf_bind_mono t)
  show "spmf (map_spmf (phit j) (run False {} b A)) True \<le> spmf (map_spmf (phit j) (run False {j} b A)) True"
    unfolding run_def map_bind_spmf o_def by (intro spmf_bind_mono p)
qed

section \<open>The bad event in the ideal game\<close>

lemma seat_tag:
  fixes A :: "_ \<Rightarrow> (bool, ('sd::finite, 'm \<Rightarrow> 'f) lquery, ('sd, 'y0 \<times> ('m \<Rightarrow> 'f), 'tg::finite, 'k) lresp) gpv"
  assumes ll: "\<And>v. lossless_gpv \<I>_full (A v)" and qb: "qbound A qp qt qk" and j: "j < n"
  shows "spmf (map_spmf (thit j) (run False {} b A)) True \<le> real qt / real CARD('m \<Rightarrow> 'f)"
proof (cases "j \<in> K0")
  case True
  have "spmf (map_spmf (thit j) (run False {} b A)) True \<le> spmf (map_spmf (\<lambda>_. False) (run False {} b A)) True"
  proof (rule spmf_map_pred_mono)
    fix x assume x: "x \<in> set_spmf (run False {} b A)" and h: "thit j x"
    obtain g s \<sigma> ys where xx: "x = (g, s, \<sigma>, ys)" by (cases x)
    have "linv {} s" using x run_support(1)[of g s \<sigma> ys False "{}" b A] unfolding xx by simp
    then show False using h True unfolding xx by (auto simp add: thit_def linv_def)
  qed
  also have "\<dots> = 0" by (simp add: spmf_pred_conv_measure)
  finally show ?thesis by (rule order_trans) simp
next
  case False
  show ?thesis using hit_decl(1)[where A = A and b = b, OF ll False] tag_hit_decl[OF qb j False, where b = b] by linarith
qed

lemma seat_pad:
  fixes A :: "_ \<Rightarrow> (bool, ('sd::finite, 'm \<Rightarrow> 'f) lquery, ('sd, 'y0 \<times> ('m \<Rightarrow> 'f), 'tg::finite, 'k) lresp) gpv"
  assumes ll: "\<And>v. lossless_gpv \<I>_full (A v)" and qb: "qbound A qp qt qk" and j: "j < n"
  shows "spmf (map_spmf (phit j) (run False {} b A)) True \<le> real qp / real CARD('sd)"
proof (cases "j \<in> Op")
  case False
  have "spmf (map_spmf (phit j) (run False {} b A)) True \<le> spmf (map_spmf (\<lambda>_. False) (run False {} b A)) True"
  proof (rule spmf_map_pred_mono)
    fix x assume x: "x \<in> set_spmf (run False {} b A)" and h: "phit j x"
    obtain g s \<sigma> ys where xx: "x = (g, s, \<sigma>, ys)" by (cases x)
    have "linv {} s" using x run_support(1)[of g s \<sigma> ys False "{}" b A] unfolding xx by simp
    then show False using h False unfolding xx by (auto simp add: phit_def linv_def)
  qed
  also have "\<dots> = 0" by (simp add: spmf_pred_conv_measure)
  finally show ?thesis by (rule order_trans) simp
next
  case True
  then have nk: "j \<notin> K0" using Op(2) by auto
  show ?thesis using hit_decl(2)[where A = A and b = b, OF ll nk] pad_hit_decl[OF qb j nk, where b = b] by linarith
qed

lemma bad_cases:
  assumes "linv N s" "bad \<sigma> ys s"
  shows "sct ys \<in> klog s \<or> ((\<exists>j<n. (j, shr ys j) \<in> tlog s) \<or> (\<exists>j<n. (\<sigma> ! j, j) \<in> plog s))"
proof -
  consider (p) x j where "(x, j) \<in> plog s" "x = \<sigma> ! j" | (t) j v where "(j, v) \<in> tlog s" "v = shr ys j"
    | (k) "sct ys \<in> klog s"
    using assms(2) by (auto simp add: bad_def)
  then show ?thesis
  proof cases
    case p
    then have "j \<in> Op" using assms(1) by (auto simp add: linv_def)
    then have "j < n" by (rule Op_lt)
    then show ?thesis using p by blast
  next
    case t
    then have "j < n" using assms(1) by (auto simp add: linv_def)
    then show ?thesis using t by blast
  next
    case k
    then show ?thesis by simp
  qed
qed

lemma ideal_bad:
  fixes A :: "_ \<Rightarrow> (bool, ('sd::finite, 'm \<Rightarrow> 'f) lquery, ('sd, 'y0 \<times> ('m \<Rightarrow> 'f), 'tg::finite, 'k) lresp) gpv"
  assumes ll: "\<And>v. lossless_gpv \<I>_full (A v)" and qb: "qbound A qp qt qk"
  shows "spmf (map_spmf badx (run False {} b A)) True
       \<le> real qk / real CARD('m \<Rightarrow> 'f) + (real n * (real qt / real CARD('m \<Rightarrow> 'f)) + real n * (real qp / real CARD('sd)))"
proof -
  let ?R = "run False {} b A"
  have "spmf (map_spmf badx ?R) True \<le> spmf (map_spmf (\<lambda>x. khit x \<or> ((\<exists>j<n. thit j x) \<or> (\<exists>j<n. phit j x))) ?R) True"
  proof (rule spmf_map_pred_mono)
    fix x assume x: "x \<in> set_spmf ?R" and bx: "badx x"
    obtain g s \<sigma> ys where xx: "x = (g, s, \<sigma>, ys)" by (cases x)
    have "linv {} s" using x run_support(1)[of g s \<sigma> ys False "{}" b A] unfolding xx by simp
    from bad_cases[OF this, of \<sigma> ys] bx
    show "khit x \<or> ((\<exists>j<n. thit j x) \<or> (\<exists>j<n. phit j x))"
      by (simp add: xx badx_def khit_def thit_def phit_def)
  qed
  also have "\<dots> \<le> spmf (map_spmf khit ?R) True
      + (spmf (map_spmf (\<lambda>x. \<exists>j<n. thit j x) ?R) True + spmf (map_spmf (\<lambda>x. \<exists>j<n. phit j x) ?R) True)"
    by (rule order_trans[OF spmf_or_le]) (intro add_left_mono spmf_or_le)
  also have "\<dots> \<le> spmf (map_spmf khit ?R) True
      + ((\<Sum>j<n. spmf (map_spmf (thit j) ?R) True) + (\<Sum>j<n. spmf (map_spmf (phit j) ?R) True))"
    by (intro add_left_mono add_mono spmf_ex_le)
  also have "\<dots> \<le> real qk / real CARD('m \<Rightarrow> 'f) + (real n * (real qt / real CARD('m \<Rightarrow> 'f)) + real n * (real qp / real CARD('sd)))"
  proof (intro add_mono key_hit[OF qb])
    have "(\<Sum>j<n. spmf (map_spmf (thit j) ?R) True) \<le> (\<Sum>j<n. real qt / real CARD('m \<Rightarrow> 'f))"
      by (rule sum_mono) (simp add: seat_tag[where A = A, OF ll qb])
    then show "(\<Sum>j<n. spmf (map_spmf (thit j) ?R) True) \<le> real n * (real qt / real CARD('m \<Rightarrow> 'f))" by simp
    have "(\<Sum>j<n. spmf (map_spmf (phit j) ?R) True) \<le> (\<Sum>j<n. real qp / real CARD('sd))"
      by (rule sum_mono) (simp add: seat_pad[where A = A, OF ll qb])
    then show "(\<Sum>j<n. spmf (map_spmf (phit j) ?R) True) \<le> real n * (real qp / real CARD('sd))" by simp
  qed
  finally show ?thesis .
qed

section \<open>Secrecy of a layer\<close>

text \<open>
  For a lossless adversary within the query bound: the advantage in telling which of the two
  payloads the layer seals is at most the one-time advantage of an explicit adversary against
  the sealing under a fresh key, plus twice the probability of a guess. The opened seats are
  chosen adaptively and stay below the threshold together with K0; the tags of all n seats and
  the public parts of the seeds' oracle values are in the view.
\<close>

theorem layer_secrecy:
  fixes A :: "_ \<Rightarrow> (bool, ('sd::finite, 'm \<Rightarrow> 'f) lquery, ('sd, 'y0 \<times> ('m \<Rightarrow> 'f), 'tg::finite, 'k) lresp) gpv"
  assumes ll: "\<And>v. lossless_gpv \<I>_full (A v)" and qb: "qbound A qp qt qk"
  shows "layer_adv A \<le> ot_adv (ot_red A)
     + 2 * (real qk / real CARD('m \<Rightarrow> 'f) + (real n * (real qt / real CARD('m \<Rightarrow> 'f)) + real n * (real qp / real CARD('sd))))"
proof -
  let ?B = "real qk / real CARD('m \<Rightarrow> 'f) + (real n * (real qt / real CARD('m \<Rightarrow> 'f)) + real n * (real qp / real CARD('sd)))"
  have T: "\<bar>spmf (layer_game b A) True - spmf (ot_game b (ot_red A)) True\<bar> \<le> ?B" for b
  proof -
    have "\<bar>spmf (map_spmf fst (run True {} b A)) True - spmf (map_spmf fst (run False {} b A)) True\<bar> \<le> ?B"
      using run_until_bad[where A = A and b = b, OF ll] ideal_bad[where A = A and b = b, OF ll qb] by linarith
    then show ?thesis by (simp add: layer_game_run ideal_ot)
  qed
  show ?thesis unfolding layer_adv_def ot_adv_def by (rule abs_tri[OF T[of True] T[of False]])
qed

end

end
