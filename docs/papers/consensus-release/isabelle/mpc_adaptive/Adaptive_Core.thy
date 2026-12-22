theory Adaptive_Core
  imports Threshold_MLKEM_Release.MLKEM_Keygen
begin

text \<open>
  Key generation by a protocol, against an adversary that corrupts parties adaptively, with
  secure erasures, composed with the release game of \<open>Threshold_Release\<close>.

  A session has two parts. Up to and including its checks it can be aborted and re-run, and
  nothing is erased. Then every party erases everything except the share it keeps, and only
  after that the opening round publishes the public key. This theory is about the second
  part and is independent of how the first part works: it takes the first part as a randomness
  space with a view function (locale \<open>adaptive_keygen\<close>) and one distributional fact about it,
  stated for a fixed set of corrupted parties. From that it derives that the protocol game with
  adaptive corruptions is the release game run by an explicit simulator.

  The simulator runs the first part honestly, with randomness of its own, and switches to the
  ideal key at the opening. Corruptions before the opening are answered with the true state of
  that honest run. Corruptions after it are answered with the kept share only, which is the
  share of the ideal functionality moved by a translation that the simulator can compute.
\<close>

section \<open>Choices that depend on views\<close>

text \<open>
  An adversary that decides step by step: at index \<open>\<iota>\<close> (for corruption, the set corrupted so
  far) it sees the view \<open>vw \<iota>\<close> and either stops or picks an action that moves the index up.
\<close>

primrec arun :: "('v \<Rightarrow> 'a option) \<Rightarrow> ('i \<Rightarrow> 'a \<Rightarrow> 'i option) \<Rightarrow> nat \<Rightarrow> 'i \<Rightarrow> ('i \<Rightarrow> 'v) \<Rightarrow> 'i" where
  "arun \<sigma> step 0 \<iota> vw = \<iota>"
| "arun \<sigma> step (Suc k) \<iota> vw = (case \<sigma> (vw \<iota>) of None \<Rightarrow> \<iota>
     | Some a \<Rightarrow> (case step \<iota> a of None \<Rightarrow> \<iota> | Some \<iota>' \<Rightarrow> arun \<sigma> step k \<iota>' vw))"

locale aindex =
  fixes le :: "'i \<Rightarrow> 'i \<Rightarrow> bool" and step :: "'i \<Rightarrow> 'a \<Rightarrow> 'i option"
  assumes le_refl: "le \<iota> \<iota>"
    and le_trans: "le a b \<Longrightarrow> le b c \<Longrightarrow> le a c"
    and step_inc: "step \<iota> x = Some \<iota>' \<Longrightarrow> le \<iota> \<iota>'"
begin

lemma arun_ge: "le \<iota> (arun \<sigma> step k \<iota> vw)"
proof (induction k arbitrary: \<iota>)
  case 0 show ?case by (simp add: le_refl)
next
  case (Suc k)
  show ?case
  proof (cases "\<sigma> (vw \<iota>)")
    case None then show ?thesis by (simp add: le_refl)
  next
    case sa: (Some a)
    show ?thesis
    proof (cases "step \<iota> a")
      case None with sa show ?thesis by (simp add: le_refl)
    next
      case st: (Some \<iota>')
      have "le \<iota> \<iota>'" using st by (rule step_inc)
      moreover have "le \<iota>' (arun \<sigma> step k \<iota>' vw)" by (rule Suc.IH)
      ultimately have "le \<iota> (arun \<sigma> step k \<iota>' vw)" by (rule le_trans)
      then show ?thesis using sa st by simp
    qed
  qed
qed

text \<open>The run is decided by the views below its own outcome.\<close>

lemma arun_coincide:
  assumes agree: "\<And>\<iota>. le \<iota> \<iota>s \<Longrightarrow> vw \<iota> = vw' \<iota>"
    and fin: "arun \<sigma> step k \<iota> vw = \<iota>s"
  shows "arun \<sigma> step k \<iota> vw' = \<iota>s"
  using fin
proof (induction k arbitrary: \<iota>)
  case 0 then show ?case by simp
next
  case (Suc k)
  have "le \<iota> \<iota>s" using arun_ge[of \<iota> \<sigma> "Suc k" vw] Suc.prems by simp
  then have same: "vw \<iota> = vw' \<iota>" by (rule agree)
  show ?case
  proof (cases "\<sigma> (vw \<iota>)")
    case None
    then show ?thesis using Suc.prems same by simp
  next
    case sa: (Some a)
    show ?thesis
    proof (cases "step \<iota> a")
      case None
      then show ?thesis using Suc.prems same sa by simp
    next
      case st: (Some \<iota>')
      have "arun \<sigma> step k \<iota>' vw = \<iota>s" using Suc.prems sa st by simp
      then have "arun \<sigma> step k \<iota>' vw' = \<iota>s" by (rule Suc.IH)
      then show ?thesis using same sa st by simp
    qed
  qed
qed

end

section \<open>Splitting a bind by a function with finitely many values\<close>

lemma spmf_bind_split:
  fixes p :: "'r spmf" and f :: "'r \<Rightarrow> 'x spmf"
  assumes fin: "finite J" and IJ: "\<And>r. I r \<in> J"
  shows "spmf (p \<bind> f) x = (\<Sum>\<iota>\<in>J. spmf (p \<bind> (\<lambda>r. if I r = \<iota> then f r else return_pmf None)) x)"
proof -
  have "spmf (p \<bind> f) x = (\<integral>r. spmf (f r) x \<partial>measure_spmf p)" by (simp add: spmf_bind)
  also have "\<dots> = (\<integral>r. (\<Sum>\<iota>\<in>J. spmf (if I r = \<iota> then f r else return_pmf None) x) \<partial>measure_spmf p)"
  proof (rule Bochner_Integration.integral_cong[OF refl])
    fix r
    have "(\<Sum>\<iota>\<in>J. spmf (if I r = \<iota> then f r else return_pmf None) x) = (\<Sum>\<iota>\<in>J. if \<iota> = I r then spmf (f r) x else 0)"
      by (rule sum.cong) auto
    also have "\<dots> = spmf (f r) x" using fin IJ[of r] by simp
    finally show "spmf (f r) x = (\<Sum>\<iota>\<in>J. spmf (if I r = \<iota> then f r else return_pmf None) x)" by simp
  qed
  also have "\<dots> = (\<Sum>\<iota>\<in>J. \<integral>r. spmf (if I r = \<iota> then f r else return_pmf None) x \<partial>measure_spmf p)"
    by (rule Bochner_Integration.integral_sum)
       (rule measure_spmf.integrable_const_bound[where B=1]; auto simp add: pmf_le_1)
  also have "\<dots> = (\<Sum>\<iota>\<in>J. spmf (p \<bind> (\<lambda>r. if I r = \<iota> then f r else return_pmf None)) x)"
    by (simp add: spmf_bind)
  finally show ?thesis .
qed

lemma bind_spmf_split_finite:
  fixes p :: "'r spmf" and q :: "'s spmf" and f :: "'r \<Rightarrow> 'x spmf" and g :: "'s \<Rightarrow> 'x spmf"
  assumes fin: "finite J" and IJ: "\<And>r. I r \<in> J" and I'J: "\<And>s. I' s \<in> J"
    and eq: "\<And>\<iota>. \<iota> \<in> J \<Longrightarrow> p \<bind> (\<lambda>r. if I r = \<iota> then f r else return_pmf None)
                         = q \<bind> (\<lambda>s. if I' s = \<iota> then g s else return_pmf None)"
  shows "p \<bind> f = q \<bind> g"
proof (rule spmf_eqI)
  fix x
  have "spmf (p \<bind> f) x = (\<Sum>\<iota>\<in>J. spmf (p \<bind> (\<lambda>r. if I r = \<iota> then f r else return_pmf None)) x)"
    by (rule spmf_bind_split[OF fin IJ])
  also have "\<dots> = (\<Sum>\<iota>\<in>J. spmf (q \<bind> (\<lambda>s. if I' s = \<iota> then g s else return_pmf None)) x)"
    by (rule sum.cong[OF refl]) (simp only: eq)
  also have "\<dots> = spmf (q \<bind> g) x"
    by (rule spmf_bind_split[OF fin I'J, symmetric])
  finally show "spmf (p \<bind> f) x = spmf (q \<bind> g) x" .
qed

context aindex
begin

text \<open>
  From an identity for every fixed index to the identity for the index the adversary reaches.
  \<open>view\<close>, \<open>post\<close> describe one experiment and \<open>view'\<close>, \<open>post'\<close> the other; both may depend on
  the index reached. A view at a lower
  index is a function (\<open>res\<close>) of the view at a higher one, in both experiments.
\<close>

lemma adaptive_from_static:
  fixes \<mu> :: "'r spmf" and \<mu>' :: "'q spmf" and view :: "'i \<Rightarrow> 'r \<Rightarrow> 'v" and view' :: "'i \<Rightarrow> 'q \<Rightarrow> 'v"
    and post :: "'i \<Rightarrow> 'r \<Rightarrow> 'p" and post' :: "'i \<Rightarrow> 'q \<Rightarrow> 'p" and res :: "'i \<Rightarrow> 'v \<Rightarrow> 'v"
    and \<sigma> :: "'v \<Rightarrow> 'a option"
  assumes fin: "finite J" and inJ: "\<And>vw. arun \<sigma> step k \<iota>0 vw \<in> J"
    and res: "\<And>\<iota> \<iota>' r. le \<iota> \<iota>' \<Longrightarrow> view \<iota> r = res \<iota> (view \<iota>' r)"
    and res': "\<And>\<iota> \<iota>' q. le \<iota> \<iota>' \<Longrightarrow> view' \<iota> q = res \<iota> (view' \<iota>' q)"
    and static: "\<And>\<iota>. \<iota> \<in> J \<Longrightarrow> map_spmf (\<lambda>r. (view \<iota> r, post \<iota> r)) \<mu> = map_spmf (\<lambda>q. (view' \<iota> q, post' \<iota> q)) \<mu>'"
  shows "map_spmf (\<lambda>r. let \<iota> = arun \<sigma> step k \<iota>0 (\<lambda>\<iota>. view \<iota> r) in (\<iota>, view \<iota> r, post \<iota> r)) \<mu>
       = map_spmf (\<lambda>q. let \<iota> = arun \<sigma> step k \<iota>0 (\<lambda>\<iota>. view' \<iota> q) in (\<iota>, view' \<iota> q, post' \<iota> q)) \<mu>'"
proof -
  define I where "I r = arun \<sigma> step k \<iota>0 (\<lambda>\<iota>. view \<iota> r)" for r
  define I' where "I' q = arun \<sigma> step k \<iota>0 (\<lambda>\<iota>. view' \<iota> q)" for q
  define Dp where "Dp \<iota> v \<longleftrightarrow> arun \<sigma> step k \<iota>0 (\<lambda>\<iota>'. res \<iota>' v) = \<iota>" for \<iota> v
  have gen: "arun \<sigma> step k \<iota>0 vwf = \<iota> \<longleftrightarrow> Dp \<iota> (vwf \<iota>)"
    if r: "\<And>\<iota>' \<iota>''. le \<iota>' \<iota>'' \<Longrightarrow> vwf \<iota>' = res \<iota>' (vwf \<iota>'')" for vwf :: "'i \<Rightarrow> 'v" and \<iota>
  proof
    assume a: "arun \<sigma> step k \<iota>0 vwf = \<iota>"
    have "arun \<sigma> step k \<iota>0 (\<lambda>\<iota>'. res \<iota>' (vwf \<iota>)) = \<iota>"
      by (rule arun_coincide[where vw=vwf, OF _ a]) (rule r)
    then show "Dp \<iota> (vwf \<iota>)" by (simp add: Dp_def)
  next
    assume "Dp \<iota> (vwf \<iota>)"
    then have a: "arun \<sigma> step k \<iota>0 (\<lambda>\<iota>'. res \<iota>' (vwf \<iota>)) = \<iota>" by (simp add: Dp_def)
    show "arun \<sigma> step k \<iota>0 vwf = \<iota>"
      by (rule arun_coincide[where vw="\<lambda>\<iota>'. res \<iota>' (vwf \<iota>)", OF _ a]) (rule r[symmetric])
  qed
  have evI: "I r = \<iota> \<longleftrightarrow> Dp \<iota> (view \<iota> r)" for r \<iota>
    unfolding I_def by (rule gen[where vwf="\<lambda>\<iota>. view \<iota> r"]) (rule res)
  have evI': "I' q = \<iota> \<longleftrightarrow> Dp \<iota> (view' \<iota> q)" for q \<iota>
    unfolding I'_def by (rule gen[where vwf="\<lambda>\<iota>. view' \<iota> q"]) (rule res')
  have per: "\<mu> \<bind> (\<lambda>r. if I r = \<iota> then return_spmf (I r, view (I r) r, post (I r) r) else return_pmf None)
           = \<mu>' \<bind> (\<lambda>q. if I' q = \<iota> then return_spmf (I' q, view' (I' q) q, post' (I' q) q) else return_pmf None)"
    if \<iota>: "\<iota> \<in> J" for \<iota>
  proof -
    define kk where "kk = (\<lambda>(v :: 'v, p :: 'p). if Dp \<iota> v then return_spmf (\<iota>, v, p) else return_pmf None)"
    have a: "(if I r = \<iota> then return_spmf (I r, view (I r) r, post (I r) r) else return_pmf None) = kk (view \<iota> r, post \<iota> r)" for r
      using evI[of r \<iota>] by (cases "I r = \<iota>") (simp_all add: kk_def)
    have b: "(if I' q = \<iota> then return_spmf (I' q, view' (I' q) q, post' (I' q) q) else return_pmf None)
        = kk (view' \<iota> q, post' \<iota> q)" for q
      using evI'[of q \<iota>] by (cases "I' q = \<iota>") (simp_all add: kk_def)
    have "\<mu> \<bind> (\<lambda>r. if I r = \<iota> then return_spmf (I r, view (I r) r, post (I r) r) else return_pmf None)
        = \<mu> \<bind> (\<lambda>r. kk (view \<iota> r, post \<iota> r))" by (simp only: a)
    also have "\<dots> = map_spmf (\<lambda>r. (view \<iota> r, post \<iota> r)) \<mu> \<bind> kk" by (simp add: bind_map_spmf o_def)
    also have "\<dots> = map_spmf (\<lambda>q. (view' \<iota> q, post' \<iota> q)) \<mu>' \<bind> kk" by (simp only: static[OF \<iota>])
    also have "\<dots> = \<mu>' \<bind> (\<lambda>q. kk (view' \<iota> q, post' \<iota> q))" by (simp add: bind_map_spmf o_def)
    also have "\<dots> = \<mu>' \<bind> (\<lambda>q. if I' q = \<iota> then return_spmf (I' q, view' (I' q) q, post' (I' q) q) else return_pmf None)"
      by (simp only: b)
    finally show ?thesis .
  qed
  have "\<mu> \<bind> (\<lambda>r. return_spmf (I r, view (I r) r, post (I r) r)) = \<mu>' \<bind> (\<lambda>q. return_spmf (I' q, view' (I' q) q, post' (I' q) q))"
  proof (rule bind_spmf_split_finite[where I=I and I'=I' and J=J])
    show "finite J" by (rule fin)
    show "I r \<in> J" for r by (simp add: I_def inJ)
    show "I' q \<in> J" for q by (simp add: I'_def inJ)
    fix \<iota> assume "\<iota> \<in> J"
    then show "\<mu> \<bind> (\<lambda>r. if I r = \<iota> then return_spmf (I r, view (I r) r, post (I r) r) else return_pmf None)
           = \<mu>' \<bind> (\<lambda>q. if I' q = \<iota> then return_spmf (I' q, view' (I' q) q, post' (I' q) q) else return_pmf None)"
      by (rule per)
  qed
  then show ?thesis by (simp add: map_spmf_conv_bind_spmf I_def I'_def Let_def)
qed

end

section \<open>Corruption as an index\<close>

definition cstep :: "nat \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat set option" where
  "cstep n d C j = (if j < n \<and> j \<notin> C \<and> card C < d then Some (insert j C) else None)"

definition csets :: "nat \<Rightarrow> nat \<Rightarrow> nat set set" where
  "csets n d = {C. C \<subseteq> {..<n} \<and> card C \<le> d}"

interpretation cidx: aindex "(\<subseteq>)" "cstep n d" for n d
  by unfold_locales (auto simp add: cstep_def split: if_split_asm)

lemma finite_csets: "finite (csets n d)"
  by (simp add: csets_def)

lemma arun_csets: "C \<in> csets n d \<Longrightarrow> arun \<sigma> (cstep n d) k C vw \<in> csets n d"
proof (induction k arbitrary: C)
  case 0 then show ?case by simp
next
  case (Suc k)
  have step: "C' \<in> csets n d" if "cstep n d C j = Some C'" for j C'
  proof -
    from that have j: "j < n" "j \<notin> C" "card C < d" "C' = insert j C"
      by (auto simp add: cstep_def split: if_split_asm)
    have "finite C" using Suc.prems by (auto simp add: csets_def intro: finite_subset)
    then have "card C' = Suc (card C)" using j by simp
    then show ?thesis using j Suc.prems by (auto simp add: csets_def)
  qed
  show ?case using Suc.prems by (auto split: option.split intro: Suc.IH step)
qed

section \<open>Pieces of the simulator\<close>

text \<open>Ask a list of queries and collect the answers in a table.\<close>

primrec ask_all :: "'q list \<Rightarrow> ('q \<rightharpoonup> 'r) \<Rightarrow> (('q \<rightharpoonup> 'r) \<Rightarrow> ('a, 'q, 'r) gpv) \<Rightarrow> ('a, 'q, 'r) gpv" where
  "ask_all [] T k = k T"
| "ask_all (q # qs) T k = Pause q (\<lambda>a. ask_all qs (T(q \<mapsto> a)) k)"

lemma exec_ask_all:
  assumes "\<And>q. q \<in> set qs \<Longrightarrow> orc s q = return_spmf (ans q, s)"
  shows "exec_gpv orc (ask_all qs T k) s = exec_gpv orc (k (\<lambda>q. if q \<in> set qs then Some (ans q) else T q)) s"
  using assms
proof (induction qs arbitrary: T)
  case Nil then show ?case by simp
next
  case (Cons q qs)
  have t: "(\<lambda>q'. if q' \<in> set qs then Some (ans q') else (T(q \<mapsto> ans q)) q')
      = (\<lambda>q'. if q' \<in> set (q # qs) then Some (ans q') else T q')"
    by (auto simp add: fun_eq_iff)
  have "exec_gpv orc (ask_all (q # qs) T k) s = exec_gpv orc (ask_all qs (T(q \<mapsto> ans q)) k) s"
    using Cons.prems[of q] by simp
  also have "\<dots> = exec_gpv orc (k (\<lambda>q'. if q' \<in> set qs then Some (ans q') else (T(q \<mapsto> ans q)) q')) s"
    by (rule Cons.IH) (simp add: Cons.prems)
  finally show ?case by (simp only: t)
qed

text \<open>Three lists of one length, read by index.\<close>

lemma map_zip3_nth:
  assumes "length rs = k" "length ks = k" "length xs = k"
  shows "map F (zip rs (zip ks xs)) = map (\<lambda>i. F (rs ! i, ks ! i, xs ! i)) [0..<k]"
  using assms by (intro nth_equalityI) simp_all

lemma map_the_map_of_zip:
  assumes "distinct ss" "length ks = length ss"
  shows "map (\<lambda>s. the (map_of (zip ss ks) s)) ss = ks"
  using assms by (intro nth_equalityI) (simp_all add: map_of_zip_nth)

lemma iid_unzip:
  "iid k (pair_spmf A B) = map_spmf (\<lambda>(as, bs). zip as bs) (pair_spmf (iid k A) (iid k B))"
proof -
  have "map_spmf (\<lambda>(as, bs). zip as bs) (pair_spmf (iid k A) (iid k B))
      = map_spmf (\<lambda>(as, bs). zip as bs) (map_spmf (\<lambda>zs. (map fst zs, map snd zs)) (iid k (pair_spmf A B)))"
    by (simp only: iid_pair)
  also have "\<dots> = iid k (pair_spmf A B)" by (simp add: spmf.map_comp o_def zip_map_fst_snd)
  finally show ?thesis by simp
qed

section \<open>The interface of the part of a session before the opening\<close>

text \<open>
  \<open>pgen\<close> samples what is public before a session starts (for ML-KEM the matrix seed), and
  \<open>pub\<close> reads it off the public key. \<open>\<mu>\<close> is the randomness of all parties in one session, up
  to and including the checks. \<open>view C r\<close> is everything the parties in C hold and everything
  public at that point: nothing has been erased yet, so a party corrupted there gives up its
  whole state. \<open>kp\<close> is the key pair the session produces, \<open>ssh\<close> the share a party keeps after
  erasing, \<open>opn\<close> what the opening round publishes.

  The simulator has randomness \<open>aux\<close> of its own, publishes \<open>sopn\<close> in the opening round, and
  shows \<open>tr C w g j v\<close> where the ideal functionality holds the share v for party j. Here w
  gives the shares the corrupted parties hold in the simulator's run and g those the
  functionality holds for them; \<open>tr_local\<close> says nothing else of the functionality's sharing is
  used.

  \<open>pre_open_static\<close> is the one fact a session design has to provide. It is about a fixed set
  C of at most d parties and involves no interaction: the view of C before the opening,
  together with the opening, the key and all kept shares, is distributed as the view of C in
  an independent run, together with the simulated opening, a fresh key of the ideal
  functionality and its translated shares.
\<close>

locale adaptive_keygen = threshold_release keygen encaps decaps kem_key_gen n d share slot_list
  for keygen :: "('ek \<times> 'dk) spmf"
    and encaps :: "'ek \<Rightarrow> ('c \<times> 'k) spmf"
    and decaps :: "'ek \<Rightarrow> 'dk \<Rightarrow> 'c \<Rightarrow> 'k option"
    and kem_key_gen :: "'k spmf"
    and n d :: nat
    and share :: "'dk \<Rightarrow> 'sh list spmf"
    and slot_list :: "'slot list" +
  fixes pgen :: "'pub spmf"
    and pub :: "'ek \<Rightarrow> 'pub"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and kp :: "'pub \<Rightarrow> 'r \<Rightarrow> 'ek \<times> 'dk"
    and ssh :: "'pub \<Rightarrow> 'r \<Rightarrow> nat \<Rightarrow> 'sh"
    and opn :: "'pub \<Rightarrow> 'r \<Rightarrow> 'o"
    and aux :: "'x spmf"
    and sopn :: "nat set \<Rightarrow> 'r \<Rightarrow> 'ek \<Rightarrow> 'x \<Rightarrow> 'o"
    and tr :: "nat set \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> (nat \<Rightarrow> 'sh) \<Rightarrow> nat \<Rightarrow> 'sh \<Rightarrow> 'sh"
  assumes view_res: "C \<subseteq> C' \<Longrightarrow> view C r = res C (view C' r)"
    and tr_local: "(\<And>j. j \<in> C \<Longrightarrow> g j = g' j) \<Longrightarrow> tr C w g = tr C w g'"
    and pre_open_static: "\<lbrakk> C \<subseteq> {..<n}; card C \<le> d \<rbrakk> \<Longrightarrow>
       map_spmf (\<lambda>(\<pi>, r). (\<pi>, view C r, opn \<pi> r, kp \<pi> r, map (ssh \<pi> r) [0..<n])) (pair_spmf pgen \<mu>)
     = map_spmf (\<lambda>(r, (ek, dk, sh), x). (pub ek, view C r, sopn C r ek x, (ek, dk),
            map (\<lambda>j. tr C (ssh (pub ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n]))
         (pair_spmf \<mu> (pair_spmf key_and_shares aux))"
begin

subsection \<open>The protocol game\<close>

text \<open>
  The pool: one session per slot. Before any opening the adversary corrupts parties one at a
  time, each choice depending on what the parties corrupted so far have seen in every session
  (\<open>\<sigma>\<close>). Then all sessions open, and the adversary continues as in the release game, where a
  further corruption gives it the kept shares of that party and nothing else.
\<close>

definition pview :: "nat set \<Rightarrow> ('pub \<times> 'r) list \<Rightarrow> ('pub \<times> 'v) list" where
  "pview C zs = map (\<lambda>(\<pi>, r). (\<pi>, view C r)) zs"

definition pres :: "nat set \<Rightarrow> ('pub \<times> 'v) list \<Rightarrow> ('pub \<times> 'v) list" where
  "pres C vs = map (\<lambda>(\<pi>, v). (\<pi>, res C v)) vs"

definition opns :: "('pub \<times> 'r) list \<Rightarrow> 'o list" where
  "opns zs = map (\<lambda>(\<pi>, r). opn \<pi> r) zs"

definition Kreal :: "('pub \<times> 'r) list \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list))" where
  "Kreal zs = map_of (zip slot_list (map (\<lambda>(\<pi>, r). (fst (kp \<pi> r), snd (kp \<pi> r), map (ssh \<pi> r) [0..<n])) zs))"

definition corr :: "(('pub \<times> 'v) list \<Rightarrow> nat option) \<Rightarrow> ('pub \<times> 'r) list \<Rightarrow> nat set" where
  "corr \<sigma> zs = arun \<sigma> (cstep n d) d {} (\<lambda>C. pview C zs)"

type_synonym ('pub', 'v', 'o', 'slot', 'c', 'ek', 'dk', 'sh', 'k') stage2 =
  "nat set \<Rightarrow> ('pub' \<times> 'v') list \<Rightarrow> 'o' list \<Rightarrow> (bool, ('slot', 'c') rquery, ('ek', 'dk', 'sh', 'c', 'k') ranswer) gpv"

definition real_game :: "bool \<Rightarrow> (('pub \<times> 'v) list \<Rightarrow> nat option)
    \<Rightarrow> ('pub, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) stage2 \<Rightarrow> bool spmf" where
  "real_game b \<sigma> \<A> = do {
     zs \<leftarrow> iid (length slot_list) (pair_spmf pgen \<mu>);
     let C = corr \<sigma> zs;
     (b', _) \<leftarrow> exec_gpv (game_oracle b None False (Kreal zs)) (\<A> C (pview C zs) (opns zs))
                  (rinit\<lparr>rcorrupted := C\<rparr>, Map.empty);
     return_spmf b' }"

definition real_adv :: "(('pub \<times> 'v) list \<Rightarrow> nat option)
    \<Rightarrow> ('pub, 'v, 'o, 'slot, 'c, 'ek, 'dk, 'sh, 'k) stage2 \<Rightarrow> real" where
  "real_adv \<sigma> \<A> = \<bar>spmf (real_game True \<sigma> \<A>) True - spmf (real_game False \<sigma> \<A>) True\<bar>"

subsection \<open>The pool, for a fixed corrupted set\<close>

definition pview' :: "nat set \<Rightarrow> ('r \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x) list \<Rightarrow> ('pub \<times> 'v) list" where
  "pview' C ws = map (\<lambda>(r, (ek, dk, sh), x). (pub ek, view C r)) ws"

definition opns' :: "nat set \<Rightarrow> ('r \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x) list \<Rightarrow> 'o list" where
  "opns' C ws = map (\<lambda>(r, (ek, dk, sh), x). sopn C r ek x) ws"

definition Ksim :: "nat set \<Rightarrow> ('r \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x) list \<Rightarrow> ('slot \<rightharpoonup> ('ek \<times> 'dk \<times> 'sh list))" where
  "Ksim C ws = map_of (zip slot_list (map (\<lambda>(r, (ek, dk, sh), x).
      (ek, dk, map (\<lambda>j. tr C (ssh (pub ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n])) ws))"

lemma pool_static:
  assumes C: "C \<subseteq> {..<n}" "card C \<le> d"
  shows "map_spmf (\<lambda>zs. (pview C zs, opns zs, Kreal zs)) (iid k (pair_spmf pgen \<mu>))
       = map_spmf (\<lambda>ws. (pview' C ws, opns' C ws, Ksim C ws)) (iid k (pair_spmf \<mu> (pair_spmf key_and_shares aux)))"
proof -
  define L where "L = (\<lambda>(\<pi> :: 'pub, r :: 'r). (\<pi>, view C r, opn \<pi> r, kp \<pi> r, map (ssh \<pi> r) [0..<n]))"
  define G where "G = (\<lambda>(r :: 'r, (ek :: 'ek, dk :: 'dk, sh :: 'sh list), x :: 'x). (pub ek, view C r, sopn C r ek x, (ek, dk),
            map (\<lambda>j. tr C (ssh (pub ek) r) (\<lambda>i. sh ! i) j (sh ! j)) [0..<n]))"
  define H where "H = (\<lambda>ts :: ('pub \<times> 'v \<times> 'o \<times> ('ek \<times> 'dk) \<times> 'sh list) list.
      (map (\<lambda>t. (fst t, fst (snd t))) ts, map (\<lambda>t. fst (snd (snd t))) ts,
       map_of (zip slot_list (map (\<lambda>t. (fst (fst (snd (snd (snd t)))), snd (fst (snd (snd (snd t)))), snd (snd (snd (snd t))))) ts))))"
  have LG: "map_spmf L (pair_spmf pgen \<mu>) = map_spmf G (pair_spmf \<mu> (pair_spmf key_and_shares aux))"
    unfolding L_def G_def by (rule pre_open_static[OF C])
  have l: "(\<lambda>zs. (pview C zs, opns zs, Kreal zs)) = (\<lambda>zs. H (map L zs))"
    by (rule ext) (simp add: H_def L_def pview_def opns_def Kreal_def split_def o_def)
  have g: "(\<lambda>ws. (pview' C ws, opns' C ws, Ksim C ws)) = (\<lambda>ws. H (map G ws))"
    by (rule ext) (simp add: H_def G_def pview'_def opns'_def Ksim_def split_def o_def)
  have "map_spmf (\<lambda>zs. H (map L zs)) (iid k (pair_spmf pgen \<mu>)) = map_spmf H (iid k (map_spmf L (pair_spmf pgen \<mu>)))"
    by (simp add: iid_map[symmetric] spmf.map_comp o_def)
  also have "\<dots> = map_spmf H (iid k (map_spmf G (pair_spmf \<mu> (pair_spmf key_and_shares aux))))" by (simp only: LG)
  also have "\<dots> = map_spmf (\<lambda>ws. H (map G ws)) (iid k (pair_spmf \<mu> (pair_spmf key_and_shares aux)))"
    by (simp add: iid_map[symmetric] spmf.map_comp o_def)
  finally show ?thesis by (simp only: l g)
qed

definition corr' :: "(('pub \<times> 'v) list \<Rightarrow> nat option) \<Rightarrow> ('r \<times> ('ek \<times> 'dk \<times> 'sh list) \<times> 'x) list \<Rightarrow> nat set" where
  "corr' \<sigma> ws = arun \<sigma> (cstep n d) d {} (\<lambda>C. pview' C ws)"

lemma corr_csets: "corr \<sigma> zs \<in> csets n d" "corr' \<sigma> ws \<in> csets n d"
  unfolding corr_def corr'_def by (rule arun_csets, simp add: csets_def)+

text \<open>The pool for the set the adversary reaches.\<close>

lemma pool_adaptive:
  "map_spmf (\<lambda>zs. let C = corr \<sigma> zs in (C, pview C zs, opns zs, Kreal zs)) (iid k (pair_spmf pgen \<mu>))
 = map_spmf (\<lambda>ws. let C = corr' \<sigma> ws in (C, pview' C ws, opns' C ws, Ksim C ws))
     (iid k (pair_spmf \<mu> (pair_spmf key_and_shares aux)))"
  unfolding corr_def corr'_def
proof (rule cidx.adaptive_from_static[where J="csets n d" and res=pres
        and post="\<lambda>_ zs. (opns zs, Kreal zs)" and post'="\<lambda>C ws. (opns' C ws, Ksim C ws)"])
  show "finite (csets n d)" by (rule finite_csets)
  show "arun \<sigma> (cstep n d) d {} vw \<in> csets n d" for vw :: "nat set \<Rightarrow> ('pub \<times> 'v) list"
    by (rule arun_csets) (simp add: csets_def)
  show "pview C zs = pres C (pview C' zs)" if "C \<subseteq> C'" for C C' zs
    using view_res[OF that] by (simp add: pview_def pres_def split_def o_def)
  show "pview' C ws = pres C (pview' C' ws)" if "C \<subseteq> C'" for C C' ws
    using view_res[OF that] by (simp add: pview'_def pres_def split_def o_def)
  show "map_spmf (\<lambda>zs. (pview C zs, opns zs, Kreal zs)) (iid k (pair_spmf pgen \<mu>))
      = map_spmf (\<lambda>ws. (pview' C ws, opns' C ws, Ksim C ws)) (iid k (pair_spmf \<mu> (pair_spmf key_and_shares aux)))"
    if "C \<in> csets n d" for C
    using that by (intro pool_static) (simp_all add: csets_def)
qed

end

section \<open>Sessions that yield several keys\<close>

text \<open>
  A packed session yields one key per slot of a sharing, l keys per chunk, and the pool takes
  that many slots from every session. The statement of \<open>pool_static\<close> for such sessions
  follows from the statement about one session in the same way: if what one session gives
  (the view of the fixed set, its opening, and its list of table entries) is distributed as
  what the simulation gives, then so are the lists of views and openings and the table over
  the slots, in which session i fills the entries of its own slots.

  This is the pool for a fixed corrupted set only. The simulator of \<open>Adaptive_Sim\<close> reads
  session i for slot i (\<open>pv\<close>, \<open>os\<close>, \<open>simf\<close>, \<open>by_index\<close>); for sessions of several keys
  it has to read session i div l, and that part is not done.
\<close>

lemma chunk_pool_static:
  fixes real :: "'z \<Rightarrow> 'v \<times> 'o \<times> 'e list" and ideal :: "'w \<Rightarrow> 'v \<times> 'o \<times> 'e list"
    and slots :: "'slot list"
  assumes one: "map_spmf real p = map_spmf ideal q"
  shows "map_spmf (\<lambda>zs. (map (\<lambda>z. fst (real z)) zs, map (\<lambda>z. fst (snd (real z))) zs,
                       map_of (zip slots (concat (map (\<lambda>z. snd (snd (real z))) zs))))) (iid k p)
       = map_spmf (\<lambda>ws. (map (\<lambda>w. fst (ideal w)) ws, map (\<lambda>w. fst (snd (ideal w))) ws,
                       map_of (zip slots (concat (map (\<lambda>w. snd (snd (ideal w))) ws))))) (iid k q)"
proof -
  define H where "H = (\<lambda>ts :: ('v \<times> 'o \<times> 'e list) list.
      (map fst ts, map (\<lambda>t. fst (snd t)) ts, map_of (zip slots (concat (map (\<lambda>t. snd (snd t)) ts)))))"
  have "map_spmf (\<lambda>zs. (map (\<lambda>z. fst (real z)) zs, map (\<lambda>z. fst (snd (real z))) zs,
                       map_of (zip slots (concat (map (\<lambda>z. snd (snd (real z))) zs))))) (iid k p)
      = map_spmf H (map_spmf (map real) (iid k p))"
    by (simp add: spmf.map_comp o_def H_def)
  also have "\<dots> = map_spmf H (iid k (map_spmf real p))" by (simp only: iid_map)
  also have "\<dots> = map_spmf H (iid k (map_spmf ideal q))" by (simp only: one)
  also have "\<dots> = map_spmf H (map_spmf (map ideal) (iid k q))" by (simp only: iid_map)
  also have "\<dots> = map_spmf (\<lambda>ws. (map (\<lambda>w. fst (ideal w)) ws, map (\<lambda>w. fst (snd (ideal w))) ws,
                       map_of (zip slots (concat (map (\<lambda>w. snd (snd (ideal w))) ws))))) (iid k q)"
    by (simp add: spmf.map_comp o_def H_def)
  finally show ?thesis .
qed

end
