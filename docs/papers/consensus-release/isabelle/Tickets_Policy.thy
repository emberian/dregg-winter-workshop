theory Tickets_Policy
  imports Tickets_Hash
begin

text \<open>
  A derivation oracle for policies of several shapes, and the ticket game of theory Tickets_Hash
  played against it for one policy.

  In theory Secrecy_ROM the derivation oracle answers a point (K, digest) with coefficients for
  every gate, coins for every leaf and a body key of the one formula of the locale. The answer's
  distribution depends on the formula's shape (its gates, thresholds and leaf positions), so one
  such oracle serves one shape. Here a point is (shape, K, digest) and the answer is drawn for
  that shape (\<open>spro\<close>). If every policy in use has one shape this is the oracle of Secrecy_ROM.

  A program that queries this oracle is turned into a program for the oracle of one shape h
  (\<open>pwr\<close>): a query with shape h is forwarded, a query with another shape is answered from a
  table the program keeps, sampled lazily. Running the converted program against the one-shape
  oracle is running the original against \<open>spro\<close> (\<open>pwr_exec\<close>); the hash oracle beside it is
  untouched.
\<close>

section \<open>Executions under a map of the oracle's state\<close>

lemma exec_gpv_state_map:
  assumes st: "\<And>s x. map_spmf (apsnd f) (oa s x) = ob (f s) x"
  shows "map_spmf (apsnd f) (exec_gpv oa H s) = exec_gpv ob H (f s)"
proof -
  have "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s2' = f s1') (exec_gpv oa H s) (exec_gpv ob H (f s))"
  proof (rule exec_gpv_oracle_bisim'[where X = "\<lambda>s1 s2. s2 = f s1"])
    show "f s = f s" ..
  next
    fix s1 s2 x
    assume X: "s2 = f s1"
    have "rel_spmf (\<lambda>a b. b = apsnd f a) (oa s1 x) (map_spmf (apsnd f) (oa s1 x))"
      unfolding spmf_rel_map by (rule rel_spmf_reflI) simp
    then have "rel_spmf (\<lambda>a b. b = apsnd f a) (oa s1 x) (ob s2 x)" unfolding st X .
    then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s2' = f s1') (oa s1 x) (ob s2 x)"
      by (rule rel_spmf_mono) auto
  qed
  then have "rel_spmf (=) (map_spmf (apsnd f) (exec_gpv oa H s)) (exec_gpv ob H (f s))"
    unfolding spmf_rel_map by (rule rel_spmf_mono) auto
  then show ?thesis by (simp add: spmf_rel_eq)
qed

section \<open>The oracle\<close>

text \<open>The shape of a formula: the formula without its atoms.\<close>

definition shp :: "'a formula \<Rightarrow> unit formula" where
  "shp f = map_formula (\<lambda>_. ()) f"

lemma shp_map [simp]: "shp (map_formula g f) = shp f"
  by (simp add: shp_def formula.map_comp o_def)

text \<open>One answer for a shape: coefficients for every gate, coins for every leaf, a body key
  (\<open>rho_gen\<close> of theory Secrecy_ROM, as a function of the shape).\<close>

definition rhoS :: "'coin spmf \<Rightarrow> 'bk spmf \<Rightarrow> unit formula
    \<Rightarrow> ((nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f::finite) list) \<times> (nat list \<Rightarrow> 'coin) \<times> 'bk) spmf" where
  "rhoS cg bg sh = bind_spmf (rcoef sh) (\<lambda>cf. bind_spmf (sampf (\<lambda>_. cg) (leaf_paths sh)) (\<lambda>cn.
     bind_spmf bg (\<lambda>bk. return_spmf (cf, cn, bk))))"

text \<open>A lazily sampled oracle with one answer distribution, and the oracle whose point carries
  the index of its answer distribution.\<close>

definition lzo :: "'y spmf \<Rightarrow> ('x \<rightharpoonup> 'y) \<Rightarrow> 'x \<Rightarrow> ('y \<times> ('x \<rightharpoonup> 'y)) spmf" where
  "lzo D tab x = (case tab x of Some y \<Rightarrow> return_spmf (y, tab) | None \<Rightarrow> map_spmf (\<lambda>y. (y, tab(x \<mapsto> y))) D)"

definition spro :: "('h \<Rightarrow> 'y spmf) \<Rightarrow> ('h \<times> 'x \<rightharpoonup> 'y) \<Rightarrow> 'h \<times> 'x \<Rightarrow> ('y \<times> ('h \<times> 'x \<rightharpoonup> 'y)) spmf" where
  "spro R tab q = lzo (R (fst q)) tab q"

text \<open>The table of \<open>spro\<close> from the table of the oracle for h and the table kept for the other
  indices.\<close>

definition pjoin :: "'h \<Rightarrow> ('h \<times> 'x \<rightharpoonup> 'y) \<Rightarrow> ('x \<rightharpoonup> 'y) \<Rightarrow> ('h \<times> 'x \<rightharpoonup> 'y)" where
  "pjoin h s t = (\<lambda>q. if fst q = h then t (snd q) else s q)"

lemma pjoin_same [simp]: "pjoin h s t (h, w) = t w"
  by (simp add: pjoin_def)

lemma pjoin_other: "h' \<noteq> h \<Longrightarrow> pjoin h s t (h', w) = s (h', w)"
  by (simp add: pjoin_def)

lemma pjoin_empty [simp]: "pjoin h Map.empty Map.empty = Map.empty"
  by (simp add: pjoin_def fun_eq_iff)

lemma pjoin_upd_same: "pjoin h s (t(w \<mapsto> y)) = (pjoin h s t)((h, w) \<mapsto> y)"
  by (auto simp add: pjoin_def fun_eq_iff)

lemma pjoin_upd_other: "h' \<noteq> h \<Longrightarrow> pjoin h (s((h', w) \<mapsto> y)) t = (pjoin h s t)((h', w) \<mapsto> y)"
  by (auto simp add: pjoin_def fun_eq_iff)

lemma lzo_pjoin: "lzo D (pjoin h s t) (h, w) = map_spmf (\<lambda>r. (fst r, pjoin h s (snd r))) (lzo D t w)"
  by (cases "t w") (simp_all add: lzo_def spmf.map_comp o_def pjoin_upd_same)

section \<open>The conversion\<close>

text \<open>A program queries the hash (\<open>Inl\<close>) and \<open>spro\<close> (\<open>Inr\<close>). The converted program queries the
  hash and the oracle for the index h, and keeps a table for the other indices.\<close>

definition pcal :: "'h \<Rightarrow> ('h \<Rightarrow> 'y spmf) \<Rightarrow> ('h \<times> 'x \<rightharpoonup> 'y) \<Rightarrow> 'u + 'h \<times> 'x
    \<Rightarrow> (('l + 'y) \<times> ('h \<times> 'x \<rightharpoonup> 'y), 'u + 'x, 'l + 'y) gpv" where
  "pcal h R s q = (case q of
       Inl u \<Rightarrow> Pause (Inl u) (\<lambda>r. Done (r, s))
     | Inr hx \<Rightarrow> if fst hx = h then Pause (Inr (snd hx)) (\<lambda>r. Done (r, s))
         else (case s hx of Some y \<Rightarrow> Done (Inr y, s)
            | None \<Rightarrow> bind_gpv (lift_spmf (R (fst hx))) (\<lambda>y. Done (Inr y, s(hx \<mapsto> y)))))"

definition pwr :: "'h \<Rightarrow> ('h \<Rightarrow> 'y spmf) \<Rightarrow> ('a, 'u + 'h \<times> 'x, 'l + 'y) gpv \<Rightarrow> ('h \<times> 'x \<rightharpoonup> 'y)
    \<Rightarrow> ('a \<times> ('h \<times> 'x \<rightharpoonup> 'y), 'u + 'x, 'l + 'y) gpv" where
  "pwr h R H s = inline (pcal h R) H s"

definition pwf :: "'h \<Rightarrow> ('h \<Rightarrow> 'y spmf) \<Rightarrow> ('a, 'u + 'h \<times> 'x, 'l + 'y) gpv \<Rightarrow> ('h \<times> 'x \<rightharpoonup> 'y)
    \<Rightarrow> ('a, 'u + 'x, 'l + 'y) gpv" where
  "pwf h R H s = map_gpv fst id (pwr h R H s)"

lemma pwr_Done [simp]: "pwr h R (Done x) s = Done (x, s)"
  by (simp add: pwr_def)

lemma pwr_Fail [simp]: "pwr h R Fail s = Fail"
  by (simp add: pwr_def)

lemma pwr_bind: "pwr h R (bind_gpv H K) s = bind_gpv (pwr h R H s) (\<lambda>xs. pwr h R (K (fst xs)) (snd xs))"
  by (simp add: pwr_def split_def)

lemma pwr_lift: "pwr h R (lift_spmf p) s = bind_gpv (lift_spmf p) (\<lambda>x. Done (x, s))"
  by (simp add: pwr_def map_gpv_conv_bind[symmetric] map_lift_spmf)

lemma pwr_hash: "pwr h R (Pause (Inl u) K) s = Pause (Inl u) (\<lambda>r. pwr h R (K r) s)"
  by (simp add: pwr_def pcal_def bind_rpv_def)

lemma pwr_same: "pwr h R (Pause (Inr (h, w)) K) s = Pause (Inr w) (\<lambda>r. pwr h R (K r) s)"
  by (simp add: pwr_def pcal_def bind_rpv_def)

lemma pwr_if: "pwr h R (if c then H else H') s = (if c then pwr h R H s else pwr h R H' s)"
  by simp

lemma pwf_Done [simp]: "pwf h R (Done x) s = Done x"
  by (simp add: pwf_def)

lemma pwf_Fail [simp]: "pwf h R Fail s = Fail"
  by (simp add: pwf_def)

lemma pwf_bind: "pwf h R (bind_gpv H K) s = bind_gpv (pwr h R H s) (\<lambda>xs. pwf h R (K (fst xs)) (snd xs))"
  by (simp add: pwf_def pwr_bind map_gpv_id_bind_gpv o_def)

lemma pwf_if: "pwf h R (if c then H else H') s = (if c then pwf h R H s else pwf h R H' s)"
  by simp

lemma lossless_pwr:
  assumes "lossless_gpv \<I>_full H" "\<And>h'. lossless_spmf (R h')"
  shows "lossless_gpv \<I>_full (pwr h R H s)"
  unfolding pwr_def
  by (auto intro!: lossless_inline[where \<I> = \<I>_full] assms simp add: pcal_def split: sum.split option.split)

lemma lossless_pwf:
  assumes "lossless_gpv \<I>_full H" "\<And>h'. lossless_spmf (R h')"
  shows "lossless_gpv \<I>_full (pwf h R H s)"
  unfolding pwf_def by (simp add: lossless_pwr[OF assms])

text \<open>One query. \<open>oz\<close> is an oracle that, read through the map g of its state, is the lazily
  sampled oracle for the index h (g is the identity for that oracle itself, and the update at
  the challenge point for the oracle after the challenge).\<close>

lemma pcal_step:
  fixes oz :: "'t \<Rightarrow> 'x \<Rightarrow> ('y \<times> 't) spmf" and g :: "'t \<Rightarrow> ('x \<rightharpoonup> 'y)" and R :: "'h \<Rightarrow> 'y spmf"
    and F :: "'u \<Rightarrow> 'l"
  assumes oz: "\<And>t w. map_spmf (apsnd g) (oz t w) = lzo (R h) (g t) w"
  shows "map_spmf (\<lambda>r. (fst (fst r), fst (snd r), pjoin h (snd (fst r)) (g (snd (snd r)))))
           (exec_gpv (por (hor F) oz) (pcal h R s q) (hs, t))
       = por (hor F) (spro R) (hs, pjoin h s (g t)) q"
proof (cases q)
  case (Inl u)
  then show ?thesis by (simp add: pcal_def por_def hor_def)
next
  case (Inr hx)
  obtain h' w where hx: "hx = (h', w)" by (cases hx)
  show ?thesis
  proof (cases "h' = h")
    case True
    have e: "exec_gpv (por (hor F) oz) (pcal h R s (Inr (h, w))) (hs, t)
        = map_spmf (\<lambda>y. ((Inr (fst y), s), hs, snd y)) (oz t w)"
      by (simp add: pcal_def por_def map_spmf_conv_bind_spmf split_def)
    have "por (hor F) (spro R) (hs, pjoin h s (g t)) (Inr (h, w))
        = map_spmf (\<lambda>y. (Inr (fst y), hs, pjoin h s (snd y))) (lzo (R h) (g t) w)"
      by (simp add: por_def spro_def lzo_pjoin spmf.map_comp o_def)
    also have "\<dots> = map_spmf (\<lambda>y. (Inr (fst y), hs, pjoin h s (g (snd y)))) (oz t w)"
      unfolding oz[symmetric] by (simp add: spmf.map_comp o_def)
    finally show ?thesis unfolding Inr hx True e by (simp add: spmf.map_comp o_def)
  next
    case False
    show ?thesis
    proof (cases "s (h', w)")
      case None
      have e: "exec_gpv (por (hor F) oz) (pcal h R s (Inr (h', w))) (hs, t)
          = map_spmf (\<lambda>y. ((Inr y, s((h', w) \<mapsto> y)), hs, t)) (R h')"
        using False None by (simp add: pcal_def exec_gpv_bind_lift_spmf map_spmf_conv_bind_spmf)
      have "por (hor F) (spro R) (hs, pjoin h s (g t)) (Inr (h', w))
          = map_spmf (\<lambda>y. (Inr y, hs, (pjoin h s (g t))((h', w) \<mapsto> y))) (R h')"
        using False None by (simp add: por_def spro_def lzo_def pjoin_other spmf.map_comp o_def)
      then show ?thesis unfolding Inr hx e using False by (simp add: spmf.map_comp o_def pjoin_upd_other)
    next
      case (Some y)
      then show ?thesis unfolding Inr hx using False
        by (simp add: pcal_def por_def spro_def lzo_def pjoin_other)
    qed
  qed
qed

text \<open>A run of the converted program beside the hash oracle is a run of the program against
  \<open>spro\<close> beside the hash oracle.\<close>

lemma pwr_exec:
  fixes oz :: "'t \<Rightarrow> 'x \<Rightarrow> ('y \<times> 't) spmf" and g :: "'t \<Rightarrow> ('x \<rightharpoonup> 'y)" and R :: "'h \<Rightarrow> 'y spmf"
    and F :: "'u \<Rightarrow> 'l" and H :: "('a, 'u + 'h \<times> 'x, 'l + 'y) gpv"
  assumes oz: "\<And>t w. map_spmf (apsnd g) (oz t w) = lzo (R h) (g t) w"
  shows "map_spmf (\<lambda>r. (fst (fst r), fst (snd r), pjoin h (snd (fst r)) (g (snd (snd r)))))
           (exec_gpv (por (hor F) oz) (pwr h R H s) (hs, t))
       = exec_gpv (por (hor F) (spro R)) H (hs, pjoin h s (g t))"
proof -
  let ?f = "\<lambda>z :: ('h \<times> 'x \<rightharpoonup> 'y) \<times> 'u set \<times> 't. (fst (snd z), pjoin h (fst z) (g (snd (snd z))))"
  let ?O1 = "\<lambda>(s', \<sigma>) y. map_spmf (\<lambda>((x, s'), \<sigma>). (x, s', \<sigma>)) (exec_gpv (por (hor F) oz) (pcal h R s' y) \<sigma>)"
  have fe: "apsnd ?f \<circ> (\<lambda>((x, s'), \<sigma>). (x, s', \<sigma>))
      = (\<lambda>r. (fst (fst r), fst (snd r), pjoin h (snd (fst r)) (g (snd (snd r)))))"
    by (auto simp add: fun_eq_iff)
  have st: "map_spmf (apsnd ?f) (?O1 z q) = por (hor F) (spro R) (?f z) q" for z q
  proof -
    obtain s' hs' t' where z: "z = (s', hs', t')" by (cases z) auto
    show ?thesis unfolding z by (simp only: prod.case spmf.map_comp fe fst_conv snd_conv pcal_step[where g = g and oz = oz and R = R and h = h, OF oz])
  qed
  have main: "map_spmf (apsnd ?f) (exec_gpv ?O1 H (s, hs, t)) = exec_gpv (por (hor F) (spro R)) H (?f (s, hs, t))"
    by (rule exec_gpv_state_map[where f = ?f and ob = "por (hor F) (spro R)", OF st])
  have fe2: "(\<lambda>r. (fst (fst r), fst (snd r), pjoin h (snd (fst r)) (g (snd (snd r))))) \<circ> (\<lambda>(x, s', \<sigma>). ((x, s'), \<sigma>))
      = apsnd ?f"
    by (auto simp add: fun_eq_iff)
  show ?thesis unfolding pwr_def exec_gpv_inline spmf.map_comp fe2 using main by simp
qed

lemma pwr_exec_lzo:
  fixes R :: "'h \<Rightarrow> 'y spmf" and F :: "'u \<Rightarrow> 'l" and H :: "('a, 'u + 'h \<times> 'x, 'l + 'y) gpv"
  shows "map_spmf (\<lambda>r. (fst (fst r), fst (snd r), pjoin h (snd (fst r)) (snd (snd r))))
           (exec_gpv (por (hor F) (lzo (R h))) (pwr h R H s) (hs, t))
       = exec_gpv (por (hor F) (spro R)) H (hs, pjoin h s t)"
  using pwr_exec[where g = id and oz = "lzo (R h)" and h = h and R = R and F = F and H = H and s = s and hs = hs and t = t]
  by simp

section \<open>Counting queries through the conversion\<close>

text \<open>Hash queries: the converted program asks the hash where the program does.\<close>

lemma pwr_hcnt:
  fixes oz :: "'t \<Rightarrow> 'x \<Rightarrow> ('y \<times> 't) spmf" and g :: "'t \<Rightarrow> ('x \<rightharpoonup> 'y)" and R :: "'h \<Rightarrow> 'y spmf"
    and H :: "('a, 'u::finite + 'h \<times> 'x, 'l + 'y) gpv"
  assumes oz: "\<And>t w. map_spmf (apsnd g) (oz t w) = lzo (R h) (g t) w" and c: "hcnt (spro R) c H"
  shows "hcnt oz c (pwr h R H s)"
  unfolding hcnt_def
proof (intro allI impI)
  fix F :: "'u \<Rightarrow> 'l" and hs t y
  assume y: "y \<in> set_spmf (exec_gpv (por (hor F) oz) (pwr h R H s) (hs, t))"
  have "(fst (fst y), fst (snd y), pjoin h (snd (fst y)) (g (snd (snd y))))
      \<in> set_spmf (exec_gpv (por (hor F) (spro R)) H (hs, pjoin h s (g t)))"
    unfolding pwr_exec[where g = g and oz = oz and R = R and h = h, OF oz, symmetric] using y by (auto intro!: image_eqI[where x = y])
  from hcntD[OF c this] show "card (fst (snd y)) \<le> card hs + c" by simp
qed

text \<open>Derivation points. \<open>padds R c p\<close>: from any table, a run of p leaves at most c more points
  in the table of \<open>spro\<close>.\<close>

definition padds :: "('h \<Rightarrow> 'y spmf) \<Rightarrow> nat \<Rightarrow> ('r, 'h \<times> 'x, 'y) gpv \<Rightarrow> bool" where
  "padds R c gpv \<longleftrightarrow> (\<forall>tab y. y \<in> set_spmf (exec_gpv (spro R) gpv tab) \<longrightarrow>
     dom tab \<subseteq> dom (snd y) \<and> finite (dom (snd y) - dom tab) \<and> card (dom (snd y) - dom tab) \<le> c)"

lemma padds_Done: "padds R 0 (Done x)"
  by (simp add: padds_def)

lemma padds_lift: "padds R 0 (lift_spmf p)"
  by (auto simp add: padds_def)

lemma padds_mono: "padds R c gpv \<Longrightarrow> c \<le> d \<Longrightarrow> padds R d gpv"
  unfolding padds_def by (meson le_trans)

lemma padds_bind:
  assumes g: "padds R c gpv" and f: "\<And>x. padds R d (f x)"
  shows "padds R (c + d) (bind_gpv gpv f)"
  unfolding padds_def
proof (intro allI impI)
  fix tab y
  assume "y \<in> set_spmf (exec_gpv (spro R) (bind_gpv gpv f) tab)"
  then obtain xs where xs: "xs \<in> set_spmf (exec_gpv (spro R) gpv tab)"
    and y: "y \<in> set_spmf (exec_gpv (spro R) (f (fst xs)) (snd xs))"
    by (auto simp add: exec_gpv_bind split_def)
  have 1: "dom tab \<subseteq> dom (snd xs)" "finite (dom (snd xs) - dom tab)" "card (dom (snd xs) - dom tab) \<le> c"
    using g xs unfolding padds_def by blast+
  have 2: "dom (snd xs) \<subseteq> dom (snd y)" "finite (dom (snd y) - dom (snd xs))" "card (dom (snd y) - dom (snd xs)) \<le> d"
    using f[of "fst xs"] y unfolding padds_def by blast+
  have u: "dom (snd y) - dom tab \<subseteq> (dom (snd xs) - dom tab) \<union> (dom (snd y) - dom (snd xs))" by blast
  have fin: "finite ((dom (snd xs) - dom tab) \<union> (dom (snd y) - dom (snd xs)))" using 1(2) 2(2) by simp
  have "card (dom (snd y) - dom tab) \<le> card ((dom (snd xs) - dom tab) \<union> (dom (snd y) - dom (snd xs)))"
    by (rule card_mono[OF fin u])
  also have "\<dots> \<le> card (dom (snd xs) - dom tab) + card (dom (snd y) - dom (snd xs))" by (rule card_Un_le)
  finally have cd: "card (dom (snd y) - dom tab) \<le> c + d" using 1(3) 2(3) by linarith
  show "dom tab \<subseteq> dom (snd y) \<and> finite (dom (snd y) - dom tab) \<and> card (dom (snd y) - dom tab) \<le> c + d"
    using 1(1) 2(1) finite_subset[OF u fin] cd by blast
qed

lemma padds_query:
  assumes k: "\<And>y. padds R c (k y)"
  shows "padds R (Suc c) (Pause x k)"
  unfolding padds_def
proof (intro allI impI)
  fix tab y
  assume "y \<in> set_spmf (exec_gpv (spro R) (Pause x k) tab)"
  then obtain ys where ys: "ys \<in> set_spmf (spro R tab x)"
    and y: "y \<in> set_spmf (exec_gpv (spro R) (k (fst ys)) (snd ys))"
    by (auto simp add: split_def)
  have 1: "dom tab \<subseteq> dom (snd ys)" "dom (snd ys) \<subseteq> insert x (dom tab)"
    using ys by (auto simp add: spro_def lzo_def split: option.split_asm)
  have 2: "dom (snd ys) \<subseteq> dom (snd y)" "finite (dom (snd y) - dom (snd ys))" "card (dom (snd y) - dom (snd ys)) \<le> c"
    using k[of "fst ys"] y unfolding padds_def by blast+
  have u: "dom (snd y) - dom tab \<subseteq> insert x (dom (snd y) - dom (snd ys))" using 1(2) by blast
  have fin: "finite (insert x (dom (snd y) - dom (snd ys)))" using 2(2) by simp
  have "card (dom (snd y) - dom tab) \<le> card (insert x (dom (snd y) - dom (snd ys)))"
    by (rule card_mono[OF fin u])
  also have "\<dots> \<le> Suc (card (dom (snd y) - dom (snd ys)))" using 2(2) by (simp add: card_insert_if)
  finally have cd: "card (dom (snd y) - dom tab) \<le> Suc c" using 2(3) by linarith
  show "dom tab \<subseteq> dom (snd y) \<and> finite (dom (snd y) - dom tab) \<and> card (dom (snd y) - dom tab) \<le> Suc c"
    using 1(1) 2(1) finite_subset[OF u fin] cd by blast
qed

lemma pjoin_dom_count:
  assumes J: "dom (pjoin h s t) \<subseteq> dom (pjoin h s' t') \<and> finite (dom (pjoin h s' t') - dom (pjoin h s t))
      \<and> card (dom (pjoin h s' t') - dom (pjoin h s t)) \<le> c"
  shows "dom t \<subseteq> dom t' \<and> (finite (dom t) \<longrightarrow> finite (dom t') \<and> card (dom t') \<le> card (dom t) + c)"
proof -
  have d: "dom t \<subseteq> dom t'"
  proof
    fix w assume "w \<in> dom t"
    then have "(h, w) \<in> dom (pjoin h s t)" by (auto simp add: pjoin_def dom_def)
    then have "(h, w) \<in> dom (pjoin h s' t')" using J by blast
    then show "w \<in> dom t'" by (auto simp add: pjoin_def dom_def)
  qed
  have sub: "Pair h ` (dom t' - dom t) \<subseteq> dom (pjoin h s' t') - dom (pjoin h s t)"
    by (auto simp add: pjoin_def dom_def)
  have inj: "inj_on (Pair h) (dom t' - dom t)" by (simp add: inj_on_def)
  have fj: "finite (dom (pjoin h s' t') - dom (pjoin h s t))" using J by blast
  have fin: "finite (dom t' - dom t)" by (rule finite_imageD[OF finite_subset[OF sub fj] inj])
  have "card (dom t' - dom t) = card (Pair h ` (dom t' - dom t))" by (simp add: card_image[OF inj])
  also have "\<dots> \<le> card (dom (pjoin h s' t') - dom (pjoin h s t))" by (rule card_mono[OF fj sub])
  finally have cd: "card (dom t' - dom t) \<le> c" using J by linarith
  show ?thesis
  proof (intro conjI impI)
    show "dom t \<subseteq> dom t'" by (rule d)
    assume f: "finite (dom t)"
    show "finite (dom t')" by (rule finite_subset[OF _ finite_UnI[OF f fin]]) blast
    have "card (dom t') \<le> card (dom t \<union> (dom t' - dom t))" by (rule card_mono[OF finite_UnI[OF f fin]]) blast
    also have "\<dots> \<le> card (dom t) + card (dom t' - dom t)" by (rule card_Un_le)
    finally show "card (dom t') \<le> card (dom t) + c" using cd by linarith
  qed
qed

text \<open>The converted program adds to the table of the oracle for h at most what the program
  adds to the table of \<open>spro\<close>.\<close>

lemma pwr_adds:
  fixes R :: "'h \<Rightarrow> 'y spmf" and F :: "'u \<Rightarrow> 'l" and H :: "('a, 'u + 'h \<times> 'x, 'l + 'y) gpv"
  assumes c: "padds R c (hin F H)"
  shows "adds (lzo (R h)) c (hin F (pwr h R H s))"
  unfolding adds_def
proof (intro allI impI)
  fix t y
  assume "y \<in> set_spmf (exec_gpv (lzo (R h)) (hin F (pwr h R H s)) t)"
  then obtain y' where y': "y' \<in> set_spmf (exec_gpv (por (hor F) (lzo (R h))) (pwr h R H s) ({}, t))"
    and yy: "y = (fst y', snd (snd y'))"
    unfolding exec_hin[where s = "{}"] by auto
  have "(fst (fst y'), fst (snd y'), pjoin h (snd (fst y')) (snd (snd y')))
      \<in> set_spmf (exec_gpv (por (hor F) (spro R)) H ({}, pjoin h s t))"
    unfolding pwr_exec_lzo[symmetric] using y' by (auto intro!: image_eqI[where x = y'])
  then have m: "(fst (fst y'), pjoin h (snd (fst y')) (snd (snd y')))
      \<in> set_spmf (exec_gpv (spro R) (hin F H) (pjoin h s t))"
    unfolding exec_hin[where s = "{}"]
    by (auto intro!: image_eqI[where x = "(fst (fst y'), fst (snd y'), pjoin h (snd (fst y')) (snd (snd y')))"])
  have J: "dom (pjoin h s t) \<subseteq> dom (pjoin h (snd (fst y')) (snd (snd y')))
      \<and> finite (dom (pjoin h (snd (fst y')) (snd (snd y'))) - dom (pjoin h s t))
      \<and> card (dom (pjoin h (snd (fst y')) (snd (snd y'))) - dom (pjoin h s t)) \<le> c"
    using c[unfolded padds_def, rule_format, OF m] by simp
  show "dom t \<subseteq> dom (snd y) \<and> (finite (dom t) \<longrightarrow> finite (dom (snd y)) \<and> card (dom (snd y)) \<le> card (dom t) + c)"
    unfolding yy snd_conv by (rule pjoin_dom_count[OF J])
qed

text \<open>The same count for a program with both oracles: for every hash function.\<close>

definition dq_le :: "('h \<Rightarrow> 'y spmf) \<Rightarrow> nat \<Rightarrow> ('a, 'u + 'h \<times> 'x, 'l + 'y) gpv \<Rightarrow> bool" where
  "dq_le R c H \<longleftrightarrow> (\<forall>F. padds R c (hin F H))"

lemma dq_le_Done [simp]: "dq_le R c (Done x)"
  by (simp add: dq_le_def padds_mono[OF padds_Done])

lemma dq_le_lift [simp]: "dq_le R c (lift_spmf p)"
  by (simp add: dq_le_def padds_mono[OF padds_lift])

lemma dq_le_mono: "dq_le R c H \<Longrightarrow> c \<le> d \<Longrightarrow> dq_le R d H"
  unfolding dq_le_def by (blast intro: padds_mono)

lemma dq_le_bind:
  assumes "dq_le R c H" "\<And>x. dq_le R d (K x)"
  shows "dq_le R (c + d) (bind_gpv H K)"
  using assms unfolding dq_le_def by (auto simp add: hin_bind intro!: padds_bind)

lemma dq_le_hash:
  assumes "\<And>r. dq_le R c (K r)"
  shows "dq_le R c (Pause (Inl x) K)"
  using assms unfolding dq_le_def by simp

lemma dq_le_query:
  assumes "\<And>r. dq_le R c (K r)"
  shows "dq_le R (Suc c) (Pause (Inr w) K)"
  using assms unfolding dq_le_def by (auto intro!: padds_query)

lemma dq_leD: "dq_le R c H \<Longrightarrow> padds R c (hin F H)"
  by (simp add: dq_le_def)

section \<open>One policy of a ticketed lane against the oracle for every shape\<close>

context ticket_hash
begin

abbreviation rhoP :: "unit formula \<Rightarrow> ((nat list \<Rightarrow> ('m \<Rightarrow> 'f) list) \<times> (nat list \<Rightarrow> 'coin) \<times> 'bk) spmf" where
  "rhoP \<equiv> rhoS coin_gen bk_gen"

lemma ll_rhoP: "lossless_spmf (rhoP sh)"
  by (simp add: rhoS_def lossless_rcoef lossless_sampf ll_coin ll_bk)

text \<open>The derivation oracle of the locale's policy is the lazily sampled oracle for its shape.\<close>

lemma rho_shp: "LG.P.rho_gen j = rhoP (shp pol)"
  unfolding LG.P.rho_gen_def rhoS_def
  by (simp add: TA.fm_def leaf_paths_map_formula rcoef_map_formula shp_def)

lemma ro_lzo: "LG.P.ro j = lzo (rhoP (shp pol))"
  by (intro ext) (simp add: LG.P.ro_def lzo_def rho_shp split: option.split)

lemma ro_at_lzo:
  "map_spmf (apsnd (\<lambda>t. t(x \<mapsto> \<rho>))) (LG.P.ro_at j x \<rho> t w) = lzo (rhoP (shp pol)) (t(x \<mapsto> \<rho>)) w"
proof (cases "w = x")
  case True
  then show ?thesis by (simp add: LG.P.ro_at_def lzo_def)
next
  case False
  have tw: "(t(w \<mapsto> y))(x \<mapsto> \<rho>) = (t(x \<mapsto> \<rho>))(w \<mapsto> y)" for y
    using False by (auto simp add: fun_eq_iff)
  show ?thesis using False
    by (cases "t w") (simp_all add: LG.P.ro_at_def ro_lzo lzo_def spmf.map_comp o_def tw)
qed

lemma ro_id_lzo: "map_spmf (apsnd id) (LG.P.ro j t w) = lzo (rhoP (shp pol)) (id t) w"
  by (simp add: ro_lzo)

text \<open>What a resolution spares, and what the game hands out, under names that do not mention
  the policy.\<close>

definition rok :: "nat \<Rightarrow> bool list \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "rok j oc S \<longleftrightarrow> length oc = length ot \<and> (oc = ot \<longrightarrow> \<not> S j)"

lemma rok_rel: "TA.S.rel_ok j oc S = rok j oc S"
  by (simp add: TA.S.rel_ok_def rok_def)

text \<open>Sealing to ticket j under the locale's policy: \<open>hseal\<close> of theory Tickets_Hash with the
  policy's shape in the derivation point.\<close>

definition gseal where
  "gseal j b tb ctx m0 m1 = Pause (Inl (tix j, undefined :: 'dd \<times> 'z)) (\<lambda>r. bind_gpv (lift_spmf (spmf_of_set UNIV)) (\<lambda>K.
     Pause (Inr (shp pol, K, digest (header (TA.fm j, hpkt j (projl r) tb ctx) ctx)))
       (\<lambda>\<rho>. Done (TA.S.enc_with j (hpkt j (projl r) tb ctx) ctx K (projr \<rho>) (if b then m0 else m1)))))"

lemma pwr_gseal: "pwr (shp pol) R (gseal j b tb ctx m0 m1) s = bind_gpv (hseal j b tb ctx m0 m1) (\<lambda>ct. Done (ct, s))"
  by (simp add: gseal_def hseal_def pwr_hash pwr_same pwr_bind pwr_lift bind_gpv_assoc bind_rpv_def)

lemma gseal_lossless: "lossless_gpv \<I>_full (gseal j b tb ctx m0 m1)"
  by (simp add: gseal_def)

lemma gseal_hcnt: "hcnt orc 1 (gseal j b tb ctx m0 m1)"
proof -
  have "hcnt orc (Suc (0 + 0)) (gseal j b tb ctx m0 m1)"
    unfolding gseal_def by (rule hcnt_hash, rule hcnt_bind[OF hcnt_lift], rule hcnt_query, simp)
  then show ?thesis by simp
qed

lemma gseal_dq: "dq_le R 1 (gseal j b tb ctx m0 m1)"
proof -
  have "dq_le R (0 + Suc 0) (gseal j b tb ctx m0 m1)"
    unfolding gseal_def by (rule dq_le_hash, rule dq_le_bind[OF dq_le_lift], rule dq_le_query, simp)
  then show ?thesis by simp
qed

text \<open>The single-challenge game as one program with both oracles: against the oracle of the
  policy (\<open>hsprog\<close>, which is \<open>sprog\<close> of theory Tickets_Multi) and against the oracle for every
  shape (\<open>gsprog\<close>).\<close>

definition hsbody where
  "hsbody b tb rl \<A>2 \<A>3 r = (case r of (j, ctx, m0, m1, st) \<Rightarrow>
     if j < 2 ^ bits then
       (if valid_msgs m0 m1
        then bind_gpv (hseal j b tb ctx m0 m1) (\<lambda>ct. bind_gpv (\<A>2 st ct) (\<lambda>r'.
          if rok j (fst r') (fst (snd r')) then \<A>3 (snd (snd r')) (rl (fst r') (fst (snd r'))) else Done False))
        else Fail)
     else Done False)"

definition hsprog where
  "hsprog b tb u rl \<A>1 \<A>2 \<A>3 = bind_gpv (\<A>1 tb u) (hsbody b tb rl \<A>2 \<A>3)"

definition gsbody where
  "gsbody b tb rl \<A>2 \<A>3 r = (case r of (j, ctx, m0, m1, st) \<Rightarrow>
     if j < 2 ^ bits then
       (if valid_msgs m0 m1
        then bind_gpv (gseal j b tb ctx m0 m1) (\<lambda>ct. bind_gpv (\<A>2 st ct) (\<lambda>r'.
          if rok j (fst r') (fst (snd r')) then \<A>3 (snd (snd r')) (rl (fst r') (fst (snd r'))) else Done False))
        else Fail)
     else Done False)"

definition gsprog where
  "gsprog b tb u rl \<A>1 \<A>2 \<A>3 = bind_gpv (\<A>1 tb u) (gsbody b tb rl \<A>2 \<A>3)"

lemma hin_hsprog:
  "hin F (hsprog b tb u rl \<A>1 \<A>2 \<A>3)
   = TA.sprog F b tb u rl (\<lambda>tb u. hin F (\<A>1 tb u)) (\<lambda>st ct. hin F (\<A>2 st ct)) (\<lambda>st r. hin F (\<A>3 st r))"
  by (simp add: hsprog_def hsbody_def TA.sprog_def TA.sbody_def[abs_def] split_def hin_bind hin_hseal rok_rel
      if_distrib[where f = "hin F"] cong: if_cong)

lemma hatk_exec:
  "hatk_game b \<A>1 \<A>2 \<A>3 = bind_spmf (spmf_of_set UNIV) (\<lambda>F. bind_spmf (iid (length mems) node_gen) (\<lambda>ss.
     map_spmf fst (exec_gpv (por (hor F) (LG.P.ro 0))
       (hsprog b (TA.tables F ss) (T.besides oth pl ot mems ss) (TA.S.rls ss) \<A>1 \<A>2 \<A>3) ({}, Map.empty))))"
  unfolding hatk_game_def TA.atk_gpv hin_hsprog[symmetric] exec_hin[where s = "{}"]
  by (simp add: spmf.map_comp o_def)

text \<open>A run of a game program: the tables, the rest of what the members publish and the
  releases come from the masters; the hash is F; the derivation oracle is \<open>spro\<close>.\<close>

definition prun where
  "prun F ss Q = map_spmf fst (exec_gpv (spro rhoP)
     (hin F (Q (TA.tables F ss) (T.besides oth pl ot mems ss) (TA.S.rls ss))) Map.empty)"

definition gatk_game where
  "gatk_game b \<A>1 \<A>2 \<A>3 = bind_spmf (spmf_of_set UNIV) (\<lambda>F. bind_spmf (iid (length mems) node_gen) (\<lambda>ss.
     prun F ss (\<lambda>tb u rl. gsprog b tb u rl \<A>1 \<A>2 \<A>3)))"

definition gatk_adv where
  "gatk_adv \<A>1 \<A>2 \<A>3 = \<bar>spmf (gatk_game True \<A>1 \<A>2 \<A>3) True - spmf (gatk_game False \<A>1 \<A>2 \<A>3) True\<bar>"

text \<open>The stages for the game of theory Tickets_Hash: each stage converted, the table of the
  other shapes carried in the state.\<close>

definition vw1 where
  "vw1 \<A>1 tb u = bind_gpv (pwr (shp pol) rhoP (\<A>1 tb u) Map.empty) (\<lambda>xs.
     Done (fst (fst xs), fst (snd (fst xs)), fst (snd (snd (fst xs))), fst (snd (snd (snd (fst xs)))),
       (snd (snd (snd (snd (fst xs)))), snd xs)))"

definition vw2 where
  "vw2 \<A>2 st ct = bind_gpv (pwr (shp pol) rhoP (\<A>2 (fst st) ct) (snd st)) (\<lambda>xs.
     Done (fst (fst xs), fst (snd (fst xs)), (snd (snd (fst xs)), snd xs)))"

definition vw3 where
  "vw3 \<A>3 st r = pwf (shp pol) rhoP (\<A>3 (fst st) r) (snd st)"

lemma pwf_gsbody:
  "pwf (shp pol) rhoP (gsbody b tb rl \<A>2 \<A>3 r) s
   = hsbody b tb rl (vw2 \<A>2) (vw3 \<A>3)
       (fst r, fst (snd r), fst (snd (snd r)), fst (snd (snd (snd r))), (snd (snd (snd (snd r))), s))"
  by (simp add: gsbody_def hsbody_def split_def pwf_bind pwf_if pwr_gseal vw2_def vw3_def bind_gpv_assoc
      cong: if_cong)

lemma pwf_gsprog:
  "pwf (shp pol) rhoP (gsprog b tb u rl \<A>1 \<A>2 \<A>3) Map.empty = hsprog b tb u rl (vw1 \<A>1) (vw2 \<A>2) (vw3 \<A>3)"
  by (simp add: gsprog_def hsprog_def pwf_bind pwf_gsbody vw1_def bind_gpv_assoc)

text \<open>The game against the oracle for every shape is the game of theory Tickets_Hash for the
  converted stages.\<close>

theorem gatk_hatk: "gatk_game b \<A>1 \<A>2 \<A>3 = hatk_game b (vw1 \<A>1) (vw2 \<A>2) (vw3 \<A>3)"
proof -
  have s: "map_spmf fst (exec_gpv (spro rhoP) (hin F Q) Map.empty)
      = map_spmf fst (exec_gpv (por (hor F) (LG.P.ro 0)) (pwf (shp pol) rhoP Q Map.empty) ({}, Map.empty))"
    for F :: "'tw \<times> 'dd \<times> 'z \<Rightarrow> 'l" and Q :: "(bool, ('tw \<times> 'dd \<times> 'z) + unit formula \<times> ('m \<Rightarrow> 'f) \<times> 'd, _) gpv"
  proof -
    have a: "exec_gpv (por (hor F) (spro rhoP)) Q ({}, Map.empty)
        = map_spmf (\<lambda>r. (fst (fst r), fst (snd r), pjoin (shp pol) (snd (fst r)) (snd (snd r))))
            (exec_gpv (por (hor F) (lzo (rhoP (shp pol)))) (pwr (shp pol) rhoP Q Map.empty) ({}, Map.empty))"
      using pwr_exec_lzo[where h = "shp pol" and R = rhoP and F = F and H = Q and s = Map.empty and hs = "{}" and t = Map.empty]
      by simp
    show ?thesis
      unfolding exec_hin[where s = "{}"] a pwf_def exec_gpv_map_gpv_id ro_lzo
      by (simp add: spmf.map_comp o_def)
  qed
  show ?thesis unfolding gatk_game_def prun_def hatk_exec by (simp only: s pwf_gsprog)
qed

text \<open>The premises of the theorems of Tickets_Hash, for the converted stages.\<close>

lemma vw1_lossless:
  assumes "\<And>tb u. lossless_gpv \<I>_full (\<A>1 tb u)"
  shows "lossless_gpv \<I>_full (vw1 \<A>1 tb u)"
  by (simp add: vw1_def lossless_pwr[OF assms ll_rhoP])

lemma vw2_lossless:
  assumes "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
  shows "lossless_gpv \<I>_full (vw2 \<A>2 st ct)"
  by (simp add: vw2_def lossless_pwr[OF assms ll_rhoP])

lemma vw3_lossless:
  assumes "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
  shows "lossless_gpv \<I>_full (vw3 \<A>3 st r)"
  by (simp add: vw3_def lossless_pwf[OF assms ll_rhoP])

lemma pwr_hq:
  assumes "hcnt (spro rhoP) c H"
  shows "hq_le c (bind_gpv (pwr (shp pol) rhoP H s) (\<lambda>xs. Done (f xs)))"
  unfolding hq_le_def
proof (intro conjI allI)
  have "hcnt (LG.P.ro 0) (c + 0) (bind_gpv (pwr (shp pol) rhoP H s) (\<lambda>xs. Done (f xs)))"
    by (rule hcnt_bind[OF pwr_hcnt[where R = rhoP and h = "shp pol" and g = id, OF ro_id_lzo assms]]) simp
  then show "hcnt (LG.P.ro 0) c (bind_gpv (pwr (shp pol) rhoP H s) (\<lambda>xs. Done (f xs)))" by simp
  fix x \<rho>
  have "hcnt (LG.P.ro_at 0 x \<rho>) (c + 0) (bind_gpv (pwr (shp pol) rhoP H s) (\<lambda>xs. Done (f xs)))"
    by (rule hcnt_bind[OF pwr_hcnt[where R = rhoP and h = "shp pol" and g = "\<lambda>t. t(x \<mapsto> \<rho>)", OF ro_at_lzo assms]]) simp
  then show "hcnt (LG.P.ro_at 0 x \<rho>) c (bind_gpv (pwr (shp pol) rhoP H s) (\<lambda>xs. Done (f xs)))" by simp
qed

lemma vw1_hq: "(\<And>tb u. hcnt (spro rhoP) c (\<A>1 tb u)) \<Longrightarrow> hq_le c (vw1 \<A>1 tb u)"
  unfolding vw1_def by (rule pwr_hq) simp

lemma vw2_hq: "(\<And>st ct. hcnt (spro rhoP) c (\<A>2 st ct)) \<Longrightarrow> hq_le c (vw2 \<A>2 st ct)"
  unfolding vw2_def by (rule pwr_hq) simp

lemma vw3_hq: "(\<And>st r. hcnt (spro rhoP) c (\<A>3 st r)) \<Longrightarrow> hq_le c (vw3 \<A>3 st r)"
  unfolding vw3_def pwf_def map_gpv_conv_bind[unfolded id_def[symmetric]] by (rule pwr_hq) simp

lemma pwr_ro_adds:
  assumes "dq_le rhoP c H"
  shows "adds (LG.P.ro 0) (c + 0) (hin F (bind_gpv (pwr (shp pol) rhoP H s) (\<lambda>xs. Done (f xs))))"
  unfolding hin_bind ro_lzo by (rule adds_bind[OF pwr_adds[OF dq_leD[OF assms]]]) (simp add: adds_Done)

lemma vw_hbud:
  assumes a1: "\<And>tb u. dq_le rhoP c1 (\<A>1 tb u)" and a2: "\<And>st ct. dq_le rhoP c2 (\<A>2 st ct)"
    and a3: "\<And>st r. dq_le rhoP c3 (\<A>3 st r)"
  shows "hbud (c1 + c2 + c3) (vw1 \<A>1) (vw2 \<A>2) (vw3 \<A>3)"
proof (rule hbud_adds[where ?c1.0 = "c1 + 0" and ?c2.0 = "c2 + 0" and ?c3.0 = "c3 + 0"])
  show "adds (LG.P.ro 0) (c1 + 0) (hin F (vw1 \<A>1 tb u))" for F tb u
    unfolding vw1_def by (rule pwr_ro_adds[OF a1])
  show "adds (LG.P.ro 0) (c2 + 0) (hin F (vw2 \<A>2 st ct))" for F st ct
    unfolding vw2_def by (rule pwr_ro_adds[OF a2])
  show "adds (LG.P.ro 0) (c3 + 0) (hin F (vw3 \<A>3 st r))" for F st r
    unfolding vw3_def pwf_def map_gpv_conv_bind[unfolded id_def[symmetric]] by (rule pwr_ro_adds[OF a3])
qed simp

text \<open>
  Ticket secrecy for one policy against the oracle for every shape, the ticket chosen by the
  adversary. Every stage is lossless; the stages leave at most h1, h2, h3 points in the hash
  log and c1, c2, c3 points in the derivation table. The bound is that of
  \<open>hticket_adaptive_secrecy\<close> for the converted stages.
\<close>

theorem gticket_adaptive_secrecy:
  assumes l1: "\<And>tb u. lossless_gpv \<I>_full (\<A>1 tb u)"
    and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and l3: "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
    and h1: "\<And>tb u. hcnt (spro rhoP) h1 (\<A>1 tb u)" and h2: "\<And>st ct. hcnt (spro rhoP) h2 (\<A>2 st ct)"
    and h3: "\<And>st r. hcnt (spro rhoP) h3 (\<A>3 st r)"
    and a1: "\<And>tb u. dq_le rhoP c1 (\<A>1 tb u)" and a2: "\<And>st ct. dq_le rhoP c2 (\<A>2 st ct)"
    and a3: "\<And>st r. dq_le rhoP c3 (\<A>3 st r)"
  shows "gatk_adv \<A>1 \<A>2 \<A>3
     \<le> (\<Sum>j<2 ^ bits. hbound j (c1 + c2 + c3) (h1 + h2 + h3) (vw1 \<A>1) (vw2 \<A>2) (vw3 \<A>3))"
proof -
  have "gatk_adv \<A>1 \<A>2 \<A>3 = hatk_adv (vw1 \<A>1) (vw2 \<A>2) (vw3 \<A>3)"
    by (simp add: gatk_adv_def hatk_adv_def gatk_hatk)
  also have "\<dots> \<le> (\<Sum>j<2 ^ bits. hbound j (c1 + c2 + c3) (h1 + h2 + h3) (vw1 \<A>1) (vw2 \<A>2) (vw3 \<A>3))"
    by (rule hticket_adaptive_secrecy[OF vw1_lossless[OF l1] vw2_lossless[OF l2] vw3_lossless[OF l3]
          vw1_hq[OF h1] vw2_hq[OF h2] vw3_hq[OF h3] vw_hbud[OF a1 a2 a3]])
  finally show ?thesis .
qed

end

section \<open>A policy per challenge\<close>

text \<open>
  Several challenge ciphertexts on one ticketed lane, each under a policy the adversary names
  with the challenge.

  \<open>pols\<close> is the list of the policies a sender may use: formulas over the members of the roster,
  of any shapes, none satisfied by the corrupted members. For every challenge the adversary
  names an index into the list, a ticket, a context and two messages, after it has seen the
  earlier ciphertexts; the challenge is sealed to the ticket's atoms under that policy, with the
  derivation point (shape of the policy, message key, header digest). Every stage queries the
  seed hash and the derivation oracle \<open>spro\<close>. Then the adversary names the lane's resolution and
  receives every honest member's release and kept state, as in theory Tickets_Multi.

  The theorem: the advantage is at most the sum, over the challenges, the policies of the list
  and the tickets, of the bound \<open>hbound\<close> of theory Tickets_Hash for that policy and ticket. The
  hybrid over the challenges is an equality of programs, and the runs of a single-challenge game
  are partitioned by the policy the adversary names; nothing is guessed. For each policy the
  game is the game of Tickets_Hash for stages that forward the queries of that policy's shape
  and answer the others from a table of their own (\<open>gatk_hatk\<close>).
\<close>

locale ticket_pols =
  FS: formula_sharing pt N + T: ggm node_gen G "pair_spmf d_gen (spmf_of_set (UNIV :: 'z set))" E
  for pt :: "nat \<Rightarrow> 'f::{field,finite}" and N :: nat
    and node_gen :: "'s spmf"
    and G :: "'s \<Rightarrow> 's \<times> 's"
    and d_gen :: "'dd::finite spmf"
    and E :: "'a \<Rightarrow> 's \<Rightarrow> 'dd \<times> 'z::finite"
  +
  fixes ekf :: "'dd \<Rightarrow> 'ek"
    and skf :: "'dd \<times> 'z \<Rightarrow> 'sk"
    and coin_gen :: "'coin spmf"
    and encaps_det :: "'ek \<Rightarrow> 'coin \<Rightarrow> 'kc \<times> 'k"
    and decaps :: "'sk \<Rightarrow> 'kc \<Rightarrow> 'k"
    and kem_key_gen :: "'k spmf"
    and pols :: "'mem formula list"
    and mems :: "'mem list"
    and cmems :: "'mem list"
    and tat :: "'mem \<Rightarrow> nat \<Rightarrow> 'a"
    and rkeys :: "'ctx \<Rightarrow> 'a \<Rightarrow> 'ek \<times> 'l::finite"
    and header :: "'a formula \<times> ('a \<Rightarrow> 'ek \<times> 'l) \<Rightarrow> 'ctx \<Rightarrow> 'hdr"
    and digest :: "'hdr \<Rightarrow> 'd"
    and mask :: "'k \<Rightarrow> 'd \<Rightarrow> nat list \<Rightarrow> ('m::finite \<Rightarrow> 'f) \<Rightarrow> 'w"
    and aead_enc :: "'bk \<Rightarrow> 'hdr \<times> ('kc \<times> 'w) list \<Rightarrow> 'msg \<Rightarrow> 'body"
    and bk_gen :: "'bk spmf"
    and valid_msgs :: "'msg \<Rightarrow> 'msg \<Rightarrow> bool"
    and pl :: "bool list"
    and ot :: "bool list"
    and bits :: nat
    and tix :: "nat \<Rightarrow> 'tw::finite"
    and oth :: "'mem \<Rightarrow> 's list \<Rightarrow> 's list \<Rightarrow> 'x"
  assumes pols_ne: "pols \<noteq> []"
    and wf_pols: "po \<in> set pols \<Longrightarrow> FS.wf po"
    and unauth_pols: "po \<in> set pols \<Longrightarrow> \<not> sat (set cmems) po"
    and pols_members: "po \<in> set pols \<Longrightarrow> l \<in> set (leaf_paths po) \<Longrightarrow> atom_at po l \<in> set mems \<union> set cmems"
    and tat_inj: "inj (\<lambda>i. tat i j)"
    and distinct_mems: "distinct mems"
    and ll_node: "lossless_spmf node_gen"
    and ll_d: "lossless_spmf d_gen"
    and ll_coin: "lossless_spmf coin_gen"
    and ll_key: "lossless_spmf kem_key_gen"
    and ll_bk: "lossless_spmf bk_gen"
    and hdr_roster: "(\<And>i. i \<in> set mems \<union> set cmems \<Longrightarrow> Pf (tat i j) = Pf' (tat i j))
        \<Longrightarrow> header (fmla, Pf) ctx = header (fmla, Pf') ctx"
begin

text \<open>The policy with index p (an index outside the list is never used by the games).\<close>

definition polf :: "nat \<Rightarrow> 'mem formula" where
  "polf p = (if p < length pols then pols ! p else hd pols)"

lemma polf_in: "polf p \<in> set pols"
  by (simp add: polf_def pols_ne)

end

sublocale ticket_pols \<subseteq> TH: ticket_hash pt N node_gen G d_gen E ekf skf coin_gen encaps_det decaps kem_key_gen
    "polf p" mems cmems tat rkeys header digest mask aead_enc bk_gen valid_msgs pl ot bits tix oth
  for p
proof unfold_locales
  show "FS.wf (polf p)" by (rule wf_pols[OF polf_in])
  show "\<not> sat (set cmems) (polf p)" by (rule unauth_pols[OF polf_in])
  show "atom_at (polf p) l \<in> set mems \<union> set cmems" if "l \<in> set (leaf_paths (polf p))" for l
    by (rule pols_members[OF polf_in that])
  show "header (fmla, Pf) ctx = header (fmla, Pf') ctx"
    if "\<And>i. i \<in> set mems \<union> set cmems \<Longrightarrow> Pf (tat i j) = Pf' (tat i j)" for Pf Pf' j fmla ctx
    by (rule hdr_roster[where j = j]) (rule that)
qed (rule tat_inj distinct_mems ll_node ll_d ll_coin ll_key ll_bk)+

context ticket_pols
begin

abbreviation rhoQ :: "unit formula \<Rightarrow> ((nat list \<Rightarrow> ('m \<Rightarrow> 'f) list) \<times> (nat list \<Rightarrow> 'coin) \<times> 'bk) spmf" where
  "rhoQ \<equiv> rhoS coin_gen bk_gen"

subsection \<open>The games\<close>

text \<open>One challenge inside a longer run: seal request r (policy index, ticket, context, two
  messages, state) with the bit \<open>bs i\<close> and continue with k, or stop with \<open>bad\<close> if the index or
  the ticket is outside its range or the messages are not a valid pair.\<close>

definition pstep where
  "pstep bs tb i js r k bad = (case r of (p, j, ctx, m0, m1, st) \<Rightarrow>
     if p < length pols \<and> j < 2 ^ bits \<and> valid_msgs m0 m1
     then bind_gpv (TH.gseal p j (bs i) tb ctx m0 m1) (k (j # js) st) else bad)"

lemma pstep_tuple:
  "pstep bs tb i js (p, j, ctx, m0, m1, st) k bad = (if p < length pols \<and> j < 2 ^ bits \<and> valid_msgs m0 m1
     then bind_gpv (TH.gseal p j (bs i) tb ctx m0 m1) (k (j # js) st) else bad)"
  by (simp add: pstep_def)

lemma pstep_cong_bs:
  assumes "bs i = bs' i" "\<And>js st. k js st = k' js st"
  shows "pstep bs tb i js r k bad = pstep bs' tb i js r k' bad"
proof -
  obtain p j ctx m0 m1 st where r: "r = (p, j, ctx, m0, m1, st)" by (cases r)
  show ?thesis unfolding r by (simp add: pstep_tuple assms)
qed

primrec paft where
  "paft 0 bs tb \<A>c fin bad i js st ct = fin js st ct"
| "paft (Suc n) bs tb \<A>c fin bad i js st ct
     = bind_gpv (\<A>c st ct) (\<lambda>r. pstep bs tb (Suc i) js r (paft n bs tb \<A>c fin bad (Suc i)) bad)"

definition pfinA where
  "pfinA rl \<A>2 \<A>3 js st ct = bind_gpv (\<A>2 st ct) (\<lambda>r.
     if (\<forall>j\<in>set js. TH.rok j (fst r) (fst (snd r))) then \<A>3 (snd (snd r)) (rl (fst r) (fst (snd r))) else Done False)"

definition pmprog where
  "pmprog bs n tb u rl \<A>1 \<A>c \<A>2 \<A>3 = bind_gpv (\<A>1 tb u) (\<lambda>r.
     pstep bs tb 0 [] r (paft n bs tb \<A>c (pfinA rl \<A>2 \<A>3) (Done False) 0) (Done False))"

text \<open>The game with n + 1 challenges; challenge i is sealed to the left message if \<open>bs i\<close>.\<close>

definition pmatk_game where
  "pmatk_game bs n \<A>1 \<A>c \<A>2 \<A>3 = bind_spmf (spmf_of_set UNIV) (\<lambda>F. bind_spmf (iid (length mems) node_gen) (\<lambda>ss.
     TH.prun F ss (\<lambda>tb u rl. pmprog bs n tb u rl \<A>1 \<A>c \<A>2 \<A>3)))"

definition pmatk_adv where
  "pmatk_adv n \<A>1 \<A>c \<A>2 \<A>3 = \<bar>spmf (pmatk_game (\<lambda>_. True) n \<A>1 \<A>c \<A>2 \<A>3) True
     - spmf (pmatk_game (\<lambda>_. False) n \<A>1 \<A>c \<A>2 \<A>3) True\<bar>"

text \<open>The game with one challenge: the adversary names the policy and the ticket.\<close>

definition psbody where
  "psbody b tb rl \<A>2 \<A>3 r = (if fst r < length pols then TH.gsbody (fst r) b tb rl \<A>2 \<A>3 (snd r) else Done False)"

definition psprog where
  "psprog b tb u rl \<A>1 \<A>2 \<A>3 = bind_gpv (\<A>1 tb u) (psbody b tb rl \<A>2 \<A>3)"

definition patk_game where
  "patk_game b \<A>1 \<A>2 \<A>3 = bind_spmf (spmf_of_set UNIV) (\<lambda>F. bind_spmf (iid (length mems) node_gen) (\<lambda>ss.
     TH.prun F ss (\<lambda>tb u rl. psprog b tb u rl \<A>1 \<A>2 \<A>3)))"

definition patk_adv where
  "patk_adv \<A>1 \<A>2 \<A>3 = \<bar>spmf (patk_game True \<A>1 \<A>2 \<A>3) True - spmf (patk_game False \<A>1 \<A>2 \<A>3) True\<bar>"

subsection \<open>The reduction for challenge k\<close>

primrec padv where
  "padv 0 bs tb \<A>c i js r = Done (Some (js, r))"
| "padv (Suc m) bs tb \<A>c i js r
     = pstep bs tb i js r (\<lambda>js' st ct. bind_gpv (\<A>c st ct) (padv m bs tb \<A>c (Suc i) js')) (Done None)"

text \<open>A request that the single-challenge game answers with a loss.\<close>

definition pdead where
  "pdead tb = (length pols, (2::nat) ^ bits, undefined, undefined, undefined, (tb, ([]::nat list), undefined))"

definition pkreq where
  "pkreq tb x = (case x of None \<Rightarrow> pdead tb
     | Some (js, r) \<Rightarrow> (case r of (p, j, ctx, m0, m1, st) \<Rightarrow>
         if valid_msgs m0 m1 then (p, j, ctx, m0, m1, (tb, js, st)) else pdead tb))"

definition pB1 where
  "pB1 k bs \<A>1 \<A>c tb u = bind_gpv (\<A>1 tb u) (\<lambda>r. bind_gpv (padv k bs tb \<A>c 0 [] r) (\<lambda>x. Done (pkreq tb x)))"

definition pfin2 where
  "pfin2 \<A>2 js st ct = bind_gpv (\<A>2 st ct) (\<lambda>r.
     Done (fst r, fst (snd r), ((\<forall>j\<in>set js. TH.rok j (fst r) (fst (snd r))), snd (snd r))))"

definition pbad2 where
  "pbad2 = Done (([]::bool list), (\<lambda>_::nat. False), (False, undefined))"

definition pB2 where
  "pB2 m k bs \<A>c \<A>2 s ct = (case s of (tb, js, st) \<Rightarrow> paft m bs tb \<A>c (pfin2 \<A>2) pbad2 k js st ct)"

definition pB3 where
  "pB3 \<A>3 s rel = (case s of (flag, st2) \<Rightarrow> if flag then \<A>3 st2 rel else Done False)"

definition ppost where
  "ppost j rl \<A>3 r = (if TH.rok j (fst r) (fst (snd r)) then pB3 \<A>3 (snd (snd r)) (rl (fst r) (fst (snd r))) else Done False)"

lemma pstep_bind:
  "bind_gpv (pstep bs tb i js r k bad) K = pstep bs tb i js r (\<lambda>js' st ct. bind_gpv (k js' st ct) K) (bind_gpv bad K)"
proof -
  obtain p j ctx m0 m1 st where r: "r = (p, j, ctx, m0, m1, st)" by (cases r)
  show ?thesis unfolding r by (simp add: pstep_tuple bind_gpv_assoc)
qed

lemma paft_Suc:
  "paft (Suc n) bs tb \<A>c fin bad i
   = (\<lambda>js st ct. bind_gpv (\<A>c st ct) (\<lambda>r. pstep bs tb (Suc i) js r (paft n bs tb \<A>c fin bad (Suc i)) bad))"
  by (intro ext) simp

lemma pstep_split:
  assumes "i' = i + m"
  shows "pstep bs tb i js r (paft (m + n') bs tb \<A>c fin bad i) bad
   = bind_gpv (padv m bs tb \<A>c i js r) (\<lambda>x. case x of None \<Rightarrow> bad
       | Some (js', r') \<Rightarrow> pstep bs tb i' js' r' (paft n' bs tb \<A>c fin bad i') bad)"
  using assms
proof (induction m arbitrary: i js r)
  case 0
  then show ?case by simp
next
  case (Suc m)
  have i': "i' = Suc i + m" using Suc.prems by simp
  have "pstep bs tb i js r (paft (Suc m + n') bs tb \<A>c fin bad i) bad
      = pstep bs tb i js r (\<lambda>js' st ct. bind_gpv (\<A>c st ct) (\<lambda>r'. bind_gpv (padv m bs tb \<A>c (Suc i) js' r')
          (\<lambda>x. case x of None \<Rightarrow> bad
            | Some (js'', r'') \<Rightarrow> pstep bs tb i' js'' r'' (paft n' bs tb \<A>c fin bad i') bad))) bad"
    by (simp only: add_Suc paft_Suc Suc.IH[OF i'])
  also have "\<dots> = bind_gpv (padv (Suc m) bs tb \<A>c i js r) (\<lambda>x. case x of None \<Rightarrow> bad
       | Some (js', r') \<Rightarrow> pstep bs tb i' js' r' (paft n' bs tb \<A>c fin bad i') bad)"
    by (simp add: pstep_bind bind_gpv_assoc)
  finally show ?case .
qed

lemma pstep_split0:
  "pstep bs tb 0 js r (paft (m + n') bs tb \<A>c fin bad 0) bad
   = bind_gpv (padv m bs tb \<A>c 0 js r) (\<lambda>x. case x of None \<Rightarrow> bad
       | Some (js', r') \<Rightarrow> pstep bs tb m js' r' (paft n' bs tb \<A>c fin bad m) bad)"
  by (rule pstep_split) simp

lemma paft_tail:
  "paft m bs tb \<A>c (pfinA rl \<A>2 \<A>3) (Done False) i (js1 @ jk # js0) st ct
   = bind_gpv (paft m bs tb \<A>c (pfin2 \<A>2) pbad2 i (js1 @ js0) st ct) (ppost jk rl \<A>3)"
proof (induction m arbitrary: i js1 st ct)
  case 0
  have e: "(\<lambda>r. if (\<forall>j\<in>set (js1 @ jk # js0). TH.rok j (fst r) (fst (snd r)))
          then \<A>3 (snd (snd r)) (rl (fst r) (fst (snd r))) else Done False)
      = (\<lambda>r. ppost jk rl \<A>3 (fst r, fst (snd r), ((\<forall>j\<in>set (js1 @ js0). TH.rok j (fst r) (fst (snd r))), snd (snd r))))"
    by (rule ext) (auto simp add: ppost_def pB3_def)
  show ?case by (simp only: paft.simps pfinA_def pfin2_def bind_gpv_assoc Done_bind_gpv e)
next
  case (Suc m)
  have ih: "paft m bs tb \<A>c (pfinA rl \<A>2 \<A>3) (Done False) (Suc i) (j # js1 @ jk # js0) st'
      = (\<lambda>ct'. bind_gpv (paft m bs tb \<A>c (pfin2 \<A>2) pbad2 (Suc i) (j # js1 @ js0) st' ct') (ppost jk rl \<A>3))" for j st'
    by (rule ext) (use Suc.IH[of "Suc i" "j # js1"] in simp)
  have bp: "bind_gpv pbad2 (ppost jk rl \<A>3) = Done False" by (simp add: pbad2_def ppost_def pB3_def)
  have e: "pstep bs tb (Suc i) (js1 @ jk # js0) r (paft m bs tb \<A>c (pfinA rl \<A>2 \<A>3) (Done False) (Suc i)) (Done False)
      = bind_gpv (pstep bs tb (Suc i) (js1 @ js0) r (paft m bs tb \<A>c (pfin2 \<A>2) pbad2 (Suc i)) pbad2) (ppost jk rl \<A>3)" for r
  proof -
    obtain p j ctx m0 m1 st' where r: "r = (p, j, ctx, m0, m1, st')" by (cases r)
    show ?thesis unfolding r by (simp add: pstep_tuple ih bp bind_gpv_assoc)
  qed
  show ?case by (simp only: paft.simps bind_gpv_assoc e)
qed

lemma padv_cong:
  assumes "\<And>i'. i \<le> i' \<Longrightarrow> i' < i + m \<Longrightarrow> bs i' = bs' i'"
  shows "padv m bs tb \<A>c i js r = padv m bs' tb \<A>c i js r"
  using assms
proof (induction m arbitrary: i js r)
  case 0
  show ?case by simp
next
  case (Suc m)
  have b: "bs i = bs' i" by (rule Suc.prems) simp_all
  have r: "padv m bs tb \<A>c (Suc i) js' = padv m bs' tb \<A>c (Suc i) js'" for js'
    by (rule ext, rule Suc.IH) (rule Suc.prems, simp_all)
  show ?case unfolding padv.simps by (rule pstep_cong_bs[where bs=bs and bs'=bs' and i=i, OF b]) (simp add: r)
qed

lemma paft_cong:
  assumes "\<And>i'. i < i' \<Longrightarrow> i' \<le> i + n \<Longrightarrow> bs i' = bs' i'"
  shows "paft n bs tb \<A>c fin bad i = paft n bs' tb \<A>c fin bad i"
  using assms
proof (induction n arbitrary: i)
  case 0
  show ?case by (intro ext) simp
next
  case (Suc n)
  have b: "bs (Suc i) = bs' (Suc i)" by (rule Suc.prems) simp_all
  have r: "paft n bs tb \<A>c fin bad (Suc i) = paft n bs' tb \<A>c fin bad (Suc i)"
    by (rule Suc.IH) (rule Suc.prems, simp_all)
  have s: "pstep bs tb (Suc i) js r k bad = pstep bs' tb (Suc i) js r k bad" for js r k
    by (rule pstep_cong_bs[where bs=bs and bs'=bs' and i="Suc i", OF b]) simp
  show ?case by (intro ext) (simp add: r s)
qed

text \<open>The run with n + 1 challenges whose challenge k carries the bit b is the single-challenge
  game for the reduction, as an equality of programs.\<close>

lemma phyb_prog:
  assumes kn: "k \<le> n"
  shows "pmprog (bs(k := b)) n tb u rl \<A>1 \<A>c \<A>2 \<A>3
     = psprog b tb u rl (pB1 k bs \<A>1 \<A>c) (pB2 (n - k) k bs \<A>c \<A>2) (pB3 \<A>3)"
proof -
  define n' where "n' = n - k"
  have n: "n = k + n'" using kn by (simp add: n'_def)
  let ?bs = "bs(k := b)"
  let ?mid = "\<lambda>x. case x of None \<Rightarrow> Done False
      | Some (js, r') \<Rightarrow> (case r' of (p, j, ctx, m0, m1, st) \<Rightarrow>
          if p < length pols \<and> j < 2 ^ bits \<and> valid_msgs m0 m1
          then bind_gpv (TH.gseal p j b tb ctx m0 m1)
            (\<lambda>ct. bind_gpv (paft n' bs tb \<A>c (pfin2 \<A>2) pbad2 k js st ct) (ppost j rl \<A>3))
          else Done False)"
  have a1: "padv k ?bs tb \<A>c 0 [] r = padv k bs tb \<A>c 0 [] r" for r by (rule padv_cong) simp
  have a2: "paft n' ?bs tb \<A>c fin bad k = paft n' bs tb \<A>c fin bad k" for fin bad by (rule paft_cong) simp
  have t0: "paft n' bs tb \<A>c (pfinA rl \<A>2 \<A>3) (Done False) k (j # js) st
      = (\<lambda>ct. bind_gpv (paft n' bs tb \<A>c (pfin2 \<A>2) pbad2 k js st ct) (ppost j rl \<A>3))" for j js st
    by (rule ext) (use paft_tail[where ?js1.0="[]"] in simp)
  have st: "pstep ?bs tb k js r' (paft n' bs tb \<A>c (pfinA rl \<A>2 \<A>3) (Done False) k) (Done False) = ?mid (Some (js, r'))" for js r'
  proof -
    obtain p j ctx m0 m1 st' where r: "r' = (p, j, ctx, m0, m1, st')" by (cases r')
    show ?thesis unfolding r by (simp add: pstep_tuple t0)
  qed
  have m: "(case x of None \<Rightarrow> Done False
      | Some (js', r') \<Rightarrow> pstep ?bs tb k js' r' (paft n' ?bs tb \<A>c (pfinA rl \<A>2 \<A>3) (Done False) k) (Done False)) = ?mid x" for x
  proof (cases x)
    case None
    then show ?thesis by simp
  next
    case (Some a)
    obtain js' r' where a: "a = (js', r')" by (cases a)
    have "pstep ?bs tb k js' r' (paft n' ?bs tb \<A>c (pfinA rl \<A>2 \<A>3) (Done False) k) (Done False) = ?mid (Some (js', r'))"
      by (simp only: a2 st)
    then show ?thesis unfolding Some a by simp
  qed
  have L: "pmprog ?bs n tb u rl \<A>1 \<A>c \<A>2 \<A>3 = bind_gpv (\<A>1 tb u) (\<lambda>r. bind_gpv (padv k bs tb \<A>c 0 [] r) ?mid)"
    unfolding pmprog_def n by (simp only: pstep_split0 a1 m)
  have pt: "psbody b tb rl (pB2 n' k bs \<A>c \<A>2) (pB3 \<A>3) (pkreq tb x) = ?mid x" for x
  proof (cases x)
    case None
    then show ?thesis by (simp add: pkreq_def pdead_def psbody_def)
  next
    case (Some a)
    obtain js p j ctx m0 m1 st where a: "a = (js, p, j, ctx, m0, m1, st)" by (cases a) auto
    show ?thesis unfolding Some a
      by (simp add: pkreq_def pdead_def psbody_def TH.gsbody_def pB2_def ppost_def[abs_def])
  qed
  have R: "psprog b tb u rl (pB1 k bs \<A>1 \<A>c) (pB2 n' k bs \<A>c \<A>2) (pB3 \<A>3)
      = bind_gpv (\<A>1 tb u) (\<lambda>r. bind_gpv (padv k bs tb \<A>c 0 [] r) ?mid)"
    by (simp only: psprog_def pB1_def bind_gpv_assoc Done_bind_gpv pt)
  show ?thesis unfolding n'_def[symmetric] by (simp only: L R)
qed

lemma phyb_game:
  assumes "k \<le> n"
  shows "pmatk_game (bs(k := b)) n \<A>1 \<A>c \<A>2 \<A>3
     = patk_game b (pB1 k bs \<A>1 \<A>c) (pB2 (n - k) k bs \<A>c \<A>2) (pB3 \<A>3)"
  by (simp only: pmatk_game_def patk_game_def phyb_prog[OF assms])

lemma pmprog_cong:
  assumes "\<And>i. i \<le> n \<Longrightarrow> bs i = bs' i"
  shows "pmprog bs n tb u rl \<A>1 \<A>c \<A>2 \<A>3 = pmprog bs' n tb u rl \<A>1 \<A>c \<A>2 \<A>3"
proof -
  have a: "paft n bs tb \<A>c fin bad 0 = paft n bs' tb \<A>c fin bad 0" for fin bad
    by (rule paft_cong) (rule assms, simp)
  have b: "bs 0 = bs' 0" by (rule assms) simp
  have s: "pstep bs tb 0 js r k bad = pstep bs' tb 0 js r k bad" for js r k bad
    by (rule pstep_cong_bs[where bs=bs and bs'=bs' and i=0, OF b]) simp
  show ?thesis by (simp add: pmprog_def a s)
qed

lemma pmatk_cong:
  assumes "\<And>i. i \<le> n \<Longrightarrow> bs i = bs' i"
  shows "pmatk_game bs n \<A>1 \<A>c \<A>2 \<A>3 = pmatk_game bs' n \<A>1 \<A>c \<A>2 \<A>3"
proof -
  have e: "pmprog bs n tb u rl \<A>1 \<A>c \<A>2 \<A>3 = pmprog bs' n tb u rl \<A>1 \<A>c \<A>2 \<A>3" for tb u rl
    by (rule pmprog_cong) (rule assms)
  show ?thesis by (simp only: pmatk_game_def e)
qed

text \<open>The hybrid over the challenges.\<close>

theorem pmulti_hybrid:
  "pmatk_adv n \<A>1 \<A>c \<A>2 \<A>3
   \<le> (\<Sum>k<Suc n. patk_adv (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (pB3 \<A>3))"
proof -
  let ?H = "\<lambda>k. spmf (pmatk_game (\<lambda>i. i < k) n \<A>1 \<A>c \<A>2 \<A>3) True"
  have top: "pmatk_game (\<lambda>_. True) n \<A>1 \<A>c \<A>2 \<A>3 = pmatk_game (\<lambda>i. i < Suc n) n \<A>1 \<A>c \<A>2 \<A>3"
    by (rule pmatk_cong) simp
  have bot: "pmatk_game (\<lambda>_. False) n \<A>1 \<A>c \<A>2 \<A>3 = pmatk_game (\<lambda>i. i < 0) n \<A>1 \<A>c \<A>2 \<A>3" by simp
  have stp: "\<bar>?H k - ?H (Suc k)\<bar>
      = patk_adv (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (pB3 \<A>3)" if "k \<le> n" for k
  proof -
    have u1: "(\<lambda>i. i < k)(k := True) = (\<lambda>i. i < Suc k)" by (auto simp add: fun_eq_iff)
    have u0: "(\<lambda>i. i < k)(k := False) = (\<lambda>i. i < k)" by (auto simp add: fun_eq_iff)
    have "pmatk_game ((\<lambda>i. i < k)(k := True)) n \<A>1 \<A>c \<A>2 \<A>3
        = patk_game True (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (pB3 \<A>3)"
      by (rule phyb_game[OF that])
    then have s: "?H (Suc k) = spmf (patk_game True (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (pB3 \<A>3)) True"
      by (simp only: u1)
    have "pmatk_game ((\<lambda>i. i < k)(k := False)) n \<A>1 \<A>c \<A>2 \<A>3
        = patk_game False (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (pB3 \<A>3)"
      by (rule phyb_game[OF that])
    then have z: "?H k = spmf (patk_game False (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (pB3 \<A>3)) True"
      by (simp only: u0)
    show ?thesis unfolding s z patk_adv_def by (rule abs_minus_commute)
  qed
  have "pmatk_adv n \<A>1 \<A>c \<A>2 \<A>3 = \<bar>?H (Suc n) - ?H 0\<bar>"
    by (simp only: pmatk_adv_def top bot)
  also have "\<dots> = \<bar>?H 0 - ?H (Suc n)\<bar>" by (rule abs_minus_commute)
  also have "\<dots> \<le> (\<Sum>k<Suc n. \<bar>?H k - ?H (Suc k)\<bar>)" by (rule telescope_abs)
  also have "\<dots> = (\<Sum>k<Suc n. patk_adv (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (pB3 \<A>3))"
    by (rule sum.cong[OF refl], rule stp) simp
  finally show ?thesis .
qed

subsection \<open>The sum over the policies\<close>

text \<open>The adversary for policy p: it plays on if the request names p, and otherwise hands in a
  request that is a loss.\<close>

definition gdead where
  "gdead = ((2::nat) ^ bits, undefined, undefined, undefined, undefined)"

definition onp where
  "onp p \<A>1 tb u = bind_gpv (\<A>1 tb u) (\<lambda>r. Done (if fst r = p then snd r else gdead))"

lemma run_psbody:
  "map_spmf fst (exec_gpv orc (hin Fh (psbody b tb rl \<A>2 \<A>3 r)) tab)
   = (if fst r < length pols then map_spmf fst (exec_gpv orc (hin Fh (TH.gsbody (fst r) b tb rl \<A>2 \<A>3 (snd r))) tab)
      else return_spmf False)"
  by (simp add: psbody_def)

lemma run_gdead:
  "map_spmf fst (exec_gpv orc (hin Fh (TH.gsbody p b tb rl \<A>2 \<A>3 (if c then r else gdead))) tab)
   = (if c then map_spmf fst (exec_gpv orc (hin Fh (TH.gsbody p b tb rl \<A>2 \<A>3 r)) tab) else return_spmf False)"
  by (simp add: TH.gsbody_def gdead_def)

lemma psplit_run:
  "spmf (map_spmf fst (exec_gpv orc (hin Fh (psprog b tb u rl \<A>1 \<A>2 \<A>3)) Map.empty)) True
   = (\<Sum>p<length pols. spmf (map_spmf fst (exec_gpv orc (hin Fh (TH.gsprog p b tb u rl (onp p \<A>1) \<A>2 \<A>3)) Map.empty)) True)"
proof -
  have L: "map_spmf fst (exec_gpv orc (hin Fh (psprog b tb u rl \<A>1 \<A>2 \<A>3)) Map.empty)
      = bind_spmf (exec_gpv orc (hin Fh (\<A>1 tb u)) Map.empty) (\<lambda>z. if fst (fst z) < length pols
          then map_spmf fst (exec_gpv orc (hin Fh (TH.gsbody (fst (fst z)) b tb rl \<A>2 \<A>3 (snd (fst z)))) (snd z))
          else return_spmf False)"
    by (simp add: psprog_def hin_bind exec_gpv_bind map_spmf_bind_spmf o_def split_def run_psbody)
  have Rp: "map_spmf fst (exec_gpv orc (hin Fh (TH.gsprog p b tb u rl (onp p \<A>1) \<A>2 \<A>3)) Map.empty)
      = bind_spmf (exec_gpv orc (hin Fh (\<A>1 tb u)) Map.empty) (\<lambda>z. if fst (fst z) = p
          then map_spmf fst (exec_gpv orc (hin Fh (TH.gsbody p b tb rl \<A>2 \<A>3 (snd (fst z)))) (snd z))
          else return_spmf False)" for p
    by (simp add: TH.gsprog_def onp_def hin_bind exec_gpv_bind map_spmf_bind_spmf o_def split_def run_gdead)
  show ?thesis unfolding L Rp
    by (rule spmf_bind_split_index[where idx = "\<lambda>z. fst (fst z)"
          and F = "\<lambda>p z. map_spmf fst (exec_gpv orc (hin Fh (TH.gsbody p b tb rl \<A>2 \<A>3 (snd (fst z)))) (snd z))"])
qed

theorem psplit:
  "spmf (patk_game b \<A>1 \<A>2 \<A>3) True = (\<Sum>p<length pols. spmf (TH.gatk_game p b (onp p \<A>1) \<A>2 \<A>3) True)"
  unfolding patk_game_def TH.gatk_game_def TH.prun_def
  by (rule spmf_bind_sum, rule spmf_bind_sum, rule psplit_run)

subsection \<open>The premises of the single-policy theorem, for the reductions\<close>

lemma pstep_lossless:
  assumes "\<And>js st ct. lossless_gpv \<I>_full (k js st ct)" "lossless_gpv \<I>_full bad"
  shows "lossless_gpv \<I>_full (pstep bs tb i js r k bad)"
  by (auto simp add: pstep_def TH.gseal_lossless assms split: prod.split)

lemma padv_lossless:
  assumes "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
  shows "lossless_gpv \<I>_full (padv m bs tb \<A>c i js r)"
proof (induction m arbitrary: i js r)
  case 0
  show ?case by simp
next
  case (Suc m)
  have "lossless_gpv \<I>_full (bind_gpv (\<A>c st ct) (padv m bs tb \<A>c (Suc i) js'))" for js' st ct
    by (simp add: assms Suc.IH)
  then show ?case unfolding padv.simps by (intro pstep_lossless) simp_all
qed

lemma paft_lossless:
  assumes "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)" "\<And>js st ct. lossless_gpv \<I>_full (fin js st ct)"
    "lossless_gpv \<I>_full bad"
  shows "lossless_gpv \<I>_full (paft n bs tb \<A>c fin bad i js st ct)"
proof (induction n arbitrary: i js st ct)
  case 0
  show ?case by (simp add: assms(2))
next
  case (Suc n)
  have "lossless_gpv \<I>_full (pstep bs tb (Suc i) js r (paft n bs tb \<A>c fin bad (Suc i)) bad)" for r
    by (rule pstep_lossless) (rule Suc.IH, rule assms(3))
  then show ?case by (simp add: assms(1))
qed

lemma pB1_lossless:
  assumes "\<And>tb u. lossless_gpv \<I>_full (\<A>1 tb u)" "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
  shows "lossless_gpv \<I>_full (pB1 k bs \<A>1 \<A>c tb u)"
  by (simp add: pB1_def assms padv_lossless)

lemma pB2_lossless:
  assumes "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)" "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
  shows "lossless_gpv \<I>_full (pB2 m k bs \<A>c \<A>2 s ct)"
proof -
  obtain tb js st where s: "s = (tb, js, st)" by (cases s)
  show ?thesis unfolding s pB2_def prod.case
    by (rule paft_lossless) (simp_all add: assms pfin2_def pbad2_def)
qed

lemma pB3_lossless:
  assumes "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
  shows "lossless_gpv \<I>_full (pB3 \<A>3 s r)"
  by (auto simp add: pB3_def assms split: prod.split)

lemma onp_lossless:
  assumes "\<And>tb u. lossless_gpv \<I>_full (\<A>1 tb u)"
  shows "lossless_gpv \<I>_full (onp p \<A>1 tb u)"
  by (simp add: onp_def assms)

text \<open>Hash queries.\<close>

lemma pstep_hcnt:
  assumes k: "\<And>js st ct. hcnt orc c (k js st ct)" and bad: "hcnt orc 0 bad"
  shows "hcnt orc (Suc c) (pstep bs tb i js r k bad)"
proof -
  obtain p j ctx m0 m1 st where r: "r = (p, j, ctx, m0, m1, st)" by (cases r)
  have "hcnt orc (1 + c) (bind_gpv (TH.gseal p j (bs i) tb ctx m0 m1) (k (j # js) st))"
    by (rule hcnt_bind) (rule TH.gseal_hcnt, rule k)
  moreover have "hcnt orc (Suc c) bad" by (rule hcnt_mono[OF bad]) simp
  ultimately show ?thesis unfolding r by (simp add: pstep_def)
qed

lemma padv_hcnt:
  assumes c: "\<And>st ct. hcnt orc hc (\<A>c st ct)"
  shows "hcnt orc (m * Suc hc) (padv m bs tb \<A>c i js r)"
proof (induction m arbitrary: i js r)
  case 0
  show ?case by simp
next
  case (Suc m)
  have h: "hcnt orc (hc + m * Suc hc) (bind_gpv (\<A>c st ct) (padv m bs tb \<A>c (Suc i) js'))" for js' st ct
    by (rule hcnt_bind) (rule c, rule Suc.IH)
  have "hcnt orc (Suc (hc + m * Suc hc))
      (pstep bs tb i js r (\<lambda>js' st ct. bind_gpv (\<A>c st ct) (padv m bs tb \<A>c (Suc i) js')) (Done None))"
    by (rule pstep_hcnt) (rule h, simp)
  moreover have "Suc m * Suc hc = Suc (hc + m * Suc hc)" by simp
  ultimately show ?case by (simp only: padv.simps)
qed

lemma paft_hcnt:
  assumes c: "\<And>st ct. hcnt orc hc (\<A>c st ct)"
    and f: "\<And>js st ct. hcnt orc cf (fin js st ct)" and b: "hcnt orc 0 bad"
  shows "hcnt orc (n * Suc hc + cf) (paft n bs tb \<A>c fin bad i js st ct)"
proof (induction n arbitrary: i js st ct)
  case 0
  show ?case by (simp add: f)
next
  case (Suc n)
  have h: "hcnt orc (Suc (n * Suc hc + cf)) (pstep bs tb (Suc i) js r (paft n bs tb \<A>c fin bad (Suc i)) bad)" for r
    by (rule pstep_hcnt) (rule Suc.IH, rule b)
  have "hcnt orc (hc + Suc (n * Suc hc + cf))
      (bind_gpv (\<A>c st ct) (\<lambda>r. pstep bs tb (Suc i) js r (paft n bs tb \<A>c fin bad (Suc i)) bad))"
    by (rule hcnt_bind) (rule c, rule h)
  then show ?case by (simp add: algebra_simps)
qed

lemma pB1_hcnt:
  assumes "\<And>tb u. hcnt orc h1 (\<A>1 tb u)" "\<And>st ct. hcnt orc hc (\<A>c st ct)"
  shows "hcnt orc (h1 + k * Suc hc) (pB1 k bs \<A>1 \<A>c tb u)"
proof -
  have "hcnt orc (h1 + (k * Suc hc + 0)) (pB1 k bs \<A>1 \<A>c tb u)"
    unfolding pB1_def
    by (rule hcnt_bind, rule assms(1), rule hcnt_bind, rule padv_hcnt, rule assms(2), simp)
  then show ?thesis by simp
qed

lemma pB2_hcnt:
  assumes "\<And>st ct. hcnt orc hc (\<A>c st ct)" "\<And>st ct. hcnt orc h2 (\<A>2 st ct)"
  shows "hcnt orc (m * Suc hc + h2) (pB2 m k bs \<A>c \<A>2 s ct)"
proof -
  obtain tb js st where s: "s = (tb, js, st)" by (cases s)
  have f: "hcnt orc (h2 + 0) (pfin2 \<A>2 js st ct)" for js st ct
    unfolding pfin2_def by (rule hcnt_bind) (rule assms(2), simp)
  have "hcnt orc (m * Suc hc + (h2 + 0)) (paft m bs tb \<A>c (pfin2 \<A>2) pbad2 k js st ct)"
    by (rule paft_hcnt[OF assms(1) f]) (simp add: pbad2_def)
  then show ?thesis unfolding s pB2_def prod.case by simp
qed

lemma pB3_hcnt:
  assumes "\<And>st r. hcnt orc h3 (\<A>3 st r)"
  shows "hcnt orc h3 (pB3 \<A>3 s r)"
proof -
  obtain flag st2 where s: "s = (flag, st2)" by (cases s)
  show ?thesis unfolding s pB3_def prod.case by (cases flag) (simp_all add: assms)
qed

lemma onp_hcnt:
  assumes "\<And>tb u. hcnt orc c (\<A>1 tb u)"
  shows "hcnt orc c (onp p \<A>1 tb u)"
proof -
  have "hcnt orc (c + 0) (onp p \<A>1 tb u)" unfolding onp_def by (rule hcnt_bind) (rule assms, simp)
  then show ?thesis by simp
qed

text \<open>Derivation points.\<close>

lemma pstep_dq:
  assumes k: "\<And>js st ct. dq_le R c (k js st ct)" and bad: "dq_le R 0 bad"
  shows "dq_le R (Suc c) (pstep bs tb i js r k bad)"
proof -
  obtain p j ctx m0 m1 st where r: "r = (p, j, ctx, m0, m1, st)" by (cases r)
  have "dq_le R (1 + c) (bind_gpv (TH.gseal p j (bs i) tb ctx m0 m1) (k (j # js) st))"
    by (rule dq_le_bind) (rule TH.gseal_dq, rule k)
  moreover have "dq_le R (Suc c) bad" by (rule dq_le_mono[OF bad]) simp
  ultimately show ?thesis unfolding r by (simp add: pstep_def)
qed

lemma padv_dq:
  assumes c: "\<And>st ct. dq_le R qc (\<A>c st ct)"
  shows "dq_le R (m * Suc qc) (padv m bs tb \<A>c i js r)"
proof (induction m arbitrary: i js r)
  case 0
  show ?case by simp
next
  case (Suc m)
  have h: "dq_le R (qc + m * Suc qc) (bind_gpv (\<A>c st ct) (padv m bs tb \<A>c (Suc i) js'))" for js' st ct
    by (rule dq_le_bind) (rule c, rule Suc.IH)
  have "dq_le R (Suc (qc + m * Suc qc))
      (pstep bs tb i js r (\<lambda>js' st ct. bind_gpv (\<A>c st ct) (padv m bs tb \<A>c (Suc i) js')) (Done None))"
    by (rule pstep_dq) (rule h, simp)
  moreover have "Suc m * Suc qc = Suc (qc + m * Suc qc)" by simp
  ultimately show ?case by (simp only: padv.simps)
qed

lemma paft_dq:
  assumes c: "\<And>st ct. dq_le R qc (\<A>c st ct)"
    and f: "\<And>js st ct. dq_le R cf (fin js st ct)" and b: "dq_le R 0 bad"
  shows "dq_le R (n * Suc qc + cf) (paft n bs tb \<A>c fin bad i js st ct)"
proof (induction n arbitrary: i js st ct)
  case 0
  show ?case by (simp add: f)
next
  case (Suc n)
  have h: "dq_le R (Suc (n * Suc qc + cf)) (pstep bs tb (Suc i) js r (paft n bs tb \<A>c fin bad (Suc i)) bad)" for r
    by (rule pstep_dq) (rule Suc.IH, rule b)
  have "dq_le R (qc + Suc (n * Suc qc + cf))
      (bind_gpv (\<A>c st ct) (\<lambda>r. pstep bs tb (Suc i) js r (paft n bs tb \<A>c fin bad (Suc i)) bad))"
    by (rule dq_le_bind) (rule c, rule h)
  then show ?case by (simp add: algebra_simps)
qed

lemma pB1_dq:
  assumes "\<And>tb u. dq_le R q1 (\<A>1 tb u)" "\<And>st ct. dq_le R qc (\<A>c st ct)"
  shows "dq_le R (q1 + k * Suc qc) (pB1 k bs \<A>1 \<A>c tb u)"
proof -
  have "dq_le R (q1 + (k * Suc qc + 0)) (pB1 k bs \<A>1 \<A>c tb u)"
    unfolding pB1_def
    by (rule dq_le_bind, rule assms(1), rule dq_le_bind, rule padv_dq, rule assms(2), simp)
  then show ?thesis by simp
qed

lemma pB2_dq:
  assumes "\<And>st ct. dq_le R qc (\<A>c st ct)" "\<And>st ct. dq_le R q2 (\<A>2 st ct)"
  shows "dq_le R (m * Suc qc + q2) (pB2 m k bs \<A>c \<A>2 s ct)"
proof -
  obtain tb js st where s: "s = (tb, js, st)" by (cases s)
  have f: "dq_le R (q2 + 0) (pfin2 \<A>2 js st ct)" for js st ct
    unfolding pfin2_def by (rule dq_le_bind) (rule assms(2), simp)
  have "dq_le R (m * Suc qc + (q2 + 0)) (paft m bs tb \<A>c (pfin2 \<A>2) pbad2 k js st ct)"
    by (rule paft_dq[OF assms(1) f]) (simp add: pbad2_def)
  then show ?thesis unfolding s pB2_def prod.case by simp
qed

lemma pB3_dq:
  assumes "\<And>st r. dq_le R q3 (\<A>3 st r)"
  shows "dq_le R q3 (pB3 \<A>3 s r)"
proof -
  obtain flag st2 where s: "s = (flag, st2)" by (cases s)
  show ?thesis unfolding s pB3_def prod.case by (cases flag) (simp_all add: assms)
qed

lemma onp_dq:
  assumes "\<And>tb u. dq_le R c (\<A>1 tb u)"
  shows "dq_le R c (onp p \<A>1 tb u)"
proof -
  have "dq_le R (c + 0) (onp p \<A>1 tb u)" unfolding onp_def by (rule dq_le_bind) (rule assms, simp)
  then show ?thesis by simp
qed

subsection \<open>The theorem\<close>

text \<open>The single-challenge game: the sum over the policies of the list, each term the bound of
  \<open>gticket_adaptive_secrecy\<close> for that policy.\<close>

theorem ticket_policy_single:
  assumes l1: "\<And>tb u. lossless_gpv \<I>_full (\<A>1 tb u)"
    and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and l3: "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
    and h1: "\<And>tb u. hcnt (spro rhoQ) h1 (\<A>1 tb u)" and h2: "\<And>st ct. hcnt (spro rhoQ) h2 (\<A>2 st ct)"
    and h3: "\<And>st r. hcnt (spro rhoQ) h3 (\<A>3 st r)"
    and a1: "\<And>tb u. dq_le rhoQ c1 (\<A>1 tb u)" and a2: "\<And>st ct. dq_le rhoQ c2 (\<A>2 st ct)"
    and a3: "\<And>st r. dq_le rhoQ c3 (\<A>3 st r)"
  shows "patk_adv \<A>1 \<A>2 \<A>3
     \<le> (\<Sum>p<length pols. \<Sum>j<2 ^ bits. TH.hbound p j (c1 + c2 + c3) (h1 + h2 + h3)
           (TH.vw1 p (onp p \<A>1)) (TH.vw2 p \<A>2) (TH.vw3 p \<A>3))"
proof -
  have "patk_adv \<A>1 \<A>2 \<A>3
      = \<bar>\<Sum>p<length pols. (spmf (TH.gatk_game p True (onp p \<A>1) \<A>2 \<A>3) True - spmf (TH.gatk_game p False (onp p \<A>1) \<A>2 \<A>3) True)\<bar>"
    by (simp add: patk_adv_def psplit sum_subtractf)
  also have "\<dots> \<le> (\<Sum>p<length pols. \<bar>spmf (TH.gatk_game p True (onp p \<A>1) \<A>2 \<A>3) True - spmf (TH.gatk_game p False (onp p \<A>1) \<A>2 \<A>3) True\<bar>)"
    by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>p<length pols. \<Sum>j<2 ^ bits. TH.hbound p j (c1 + c2 + c3) (h1 + h2 + h3)
           (TH.vw1 p (onp p \<A>1)) (TH.vw2 p \<A>2) (TH.vw3 p \<A>3))"
  proof (rule sum_mono)
    fix p
    have "TH.gatk_adv p (onp p \<A>1) \<A>2 \<A>3
        \<le> (\<Sum>j<2 ^ bits. TH.hbound p j (c1 + c2 + c3) (h1 + h2 + h3) (TH.vw1 p (onp p \<A>1)) (TH.vw2 p \<A>2) (TH.vw3 p \<A>3))"
      by (rule TH.gticket_adaptive_secrecy[OF onp_lossless[OF l1] l2 l3 onp_hcnt[OF h1] h2 h3 onp_dq[OF a1] a2 a3])
    then show "\<bar>spmf (TH.gatk_game p True (onp p \<A>1) \<A>2 \<A>3) True - spmf (TH.gatk_game p False (onp p \<A>1) \<A>2 \<A>3) True\<bar>
        \<le> (\<Sum>j<2 ^ bits. TH.hbound p j (c1 + c2 + c3) (h1 + h2 + h3) (TH.vw1 p (onp p \<A>1)) (TH.vw2 p \<A>2) (TH.vw3 p \<A>3))"
      by (simp add: TH.gatk_adv_def)
  qed
  finally show ?thesis .
qed

text \<open>
  Ticket secrecy for n + 1 challenge ciphertexts, each under a policy of the list named by the
  adversary with the challenge. Every stage is lossless. Stage 1 leaves at most h1 points in
  the hash log and q1 points in the derivation table, each later request hc and qc, the
  resolution h2 and q2, the guess h3 and q3. The bound is \<open>hbound\<close> of theory Tickets_Hash, once
  per challenge, policy and ticket.
\<close>

theorem ticket_policy_secrecy:
  assumes l1: "\<And>tb u. lossless_gpv \<I>_full (\<A>1 tb u)"
    and lc: "\<And>st ct. lossless_gpv \<I>_full (\<A>c st ct)"
    and l2: "\<And>st ct. lossless_gpv \<I>_full (\<A>2 st ct)"
    and l3: "\<And>st r. lossless_gpv \<I>_full (\<A>3 st r)"
    and h1: "\<And>tb u. hcnt (spro rhoQ) h1 (\<A>1 tb u)" and hc: "\<And>st ct. hcnt (spro rhoQ) hc (\<A>c st ct)"
    and h2: "\<And>st ct. hcnt (spro rhoQ) h2 (\<A>2 st ct)" and h3: "\<And>st r. hcnt (spro rhoQ) h3 (\<A>3 st r)"
    and a1: "\<And>tb u. dq_le rhoQ q1 (\<A>1 tb u)" and ac: "\<And>st ct. dq_le rhoQ qc (\<A>c st ct)"
    and a2: "\<And>st ct. dq_le rhoQ q2 (\<A>2 st ct)" and a3: "\<And>st r. dq_le rhoQ q3 (\<A>3 st r)"
  shows "pmatk_adv n \<A>1 \<A>c \<A>2 \<A>3
   \<le> (\<Sum>k<Suc n. \<Sum>p<length pols. \<Sum>j<2 ^ bits.
         TH.hbound p j (q1 + n * Suc qc + q2 + q3) (h1 + n * Suc hc + h2 + h3)
           (TH.vw1 p (onp p (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c))) (TH.vw2 p (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2)) (TH.vw3 p (pB3 \<A>3)))"
proof -
  have "pmatk_adv n \<A>1 \<A>c \<A>2 \<A>3
      \<le> (\<Sum>k<Suc n. patk_adv (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (pB3 \<A>3))"
    by (rule pmulti_hybrid)
  also have "\<dots> \<le> (\<Sum>k<Suc n. \<Sum>p<length pols. \<Sum>j<2 ^ bits.
         TH.hbound p j (q1 + n * Suc qc + q2 + q3) (h1 + n * Suc hc + h2 + h3)
           (TH.vw1 p (onp p (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c))) (TH.vw2 p (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2)) (TH.vw3 p (pB3 \<A>3)))"
  proof (rule sum_mono)
    fix k assume "k \<in> {..<Suc n}"
    then have kn: "k \<le> n" by simp
    have "k * Suc hc + (n - k) * Suc hc = n * Suc hc" using kn by (simp add: add_mult_distrib[symmetric])
    then have eh: "(h1 + k * Suc hc) + ((n - k) * Suc hc + h2) + h3 = h1 + n * Suc hc + h2 + h3" by simp
    have "k * Suc qc + (n - k) * Suc qc = n * Suc qc" using kn by (simp add: add_mult_distrib[symmetric])
    then have eq: "(q1 + k * Suc qc) + ((n - k) * Suc qc + q2) + q3 = q1 + n * Suc qc + q2 + q3" by simp
    have "patk_adv (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (pB3 \<A>3)
        \<le> (\<Sum>p<length pols. \<Sum>j<2 ^ bits.
             TH.hbound p j ((q1 + k * Suc qc) + ((n - k) * Suc qc + q2) + q3) ((h1 + k * Suc hc) + ((n - k) * Suc hc + h2) + h3)
               (TH.vw1 p (onp p (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c))) (TH.vw2 p (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2)) (TH.vw3 p (pB3 \<A>3)))"
      by (rule ticket_policy_single[OF pB1_lossless[OF l1 lc] pB2_lossless[OF lc l2] pB3_lossless[OF l3]
            pB1_hcnt[OF h1 hc] pB2_hcnt[OF hc h2] pB3_hcnt[OF h3] pB1_dq[OF a1 ac] pB2_dq[OF ac a2] pB3_dq[OF a3]])
    then show "patk_adv (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c) (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2) (pB3 \<A>3)
        \<le> (\<Sum>p<length pols. \<Sum>j<2 ^ bits.
             TH.hbound p j (q1 + n * Suc qc + q2 + q3) (h1 + n * Suc hc + h2 + h3)
               (TH.vw1 p (onp p (pB1 k (\<lambda>i. i < k) \<A>1 \<A>c))) (TH.vw2 p (pB2 (n - k) k (\<lambda>i. i < k) \<A>c \<A>2)) (TH.vw3 p (pB3 \<A>3)))"
      by (simp only: eh eq)
  qed
  finally show ?thesis .
qed

text \<open>The premises hold for the stages that ask nothing; a program with at most c hash queries
  meets the hash premise (\<open>hcnt_bounded\<close>).\<close>

lemma policy_premises_met:
  "lossless_gpv \<I>_full (Done x :: ('r, 'o, 'i) gpv)" "hcnt orc 0 (Done y)" "dq_le R 0 (Done w)"
  by simp_all

end

end
