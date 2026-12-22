theory Session_Pool
  imports Active_Checks
begin

text \<open>
  The part of \<open>Attempts\<close> that does not depend on what a session hands to the release game.

  A pool of S sessions, each with up to \<open>\<kappa> + 1\<close> attempts, against an adversary that corrupts
  parties and aborts attempts adaptively before the opening, exactly as in \<open>Attempts\<close>. What an
  attempt hands on if its verdict is \<open>ok\<close> is a value \<open>hand \<pi> r\<close> of an arbitrary type: one key
  with its kept shares and its opening in \<open>Attempts\<close>, and a list of several keys with their
  kept shares and one opening for a session that yields several keys (\<open>Chunk_Keygen\<close>). The
  simulation has an ideal object \<open>ideal\<close> per session (the ideal keys and the simulator's own
  randomness) and hands on \<open>shand C r w\<close>.

  \<open>pool_adaptive\<close>: the index the adversary reaches, its views, and what the current attempts
  hand on have the same joint law in the two experiments. Every game that is a function of
  these three (\<open>pool_game\<close>) is therefore the same in both. \<open>session_leak_ext\<close> and
  \<open>session_active\<close> are \<open>Leak_Ext\<close> and \<open>Active_Checks\<close> at this level, so that they hold for
  every such game at once.
\<close>

section \<open>Lists of lists\<close>

definition chop :: "nat \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> 'a list list" where
  "chop l k xs = map (\<lambda>i. take l (drop (i * l) xs)) [0..<k]"

lemma length_chop [simp]: "length (chop l k xs) = k"
  by (simp add: chop_def)

lemma chop_nth: "i < k \<Longrightarrow> chop l k xs ! i = take l (drop (i * l) xs)"
  by (simp add: chop_def)

lemma chop_Suc_append:
  assumes "length a = l"
  shows "chop l (Suc k) (a @ b) = a # chop l k b"
proof -
  have "chop l (Suc k) (a @ b) = take l (a @ b) # map (\<lambda>i. take l (drop (Suc i * l) (a @ b))) [0..<k]"
    unfolding chop_def by (simp add: map_upt_Suc del: upt_Suc)
  also have "map (\<lambda>i. take l (drop (Suc i * l) (a @ b))) [0..<k] = chop l k b"
    unfolding chop_def by (rule map_cong[OF refl]) (simp add: assms)
  finally show ?thesis using assms by simp
qed

lemma iid_chop: "iid k (iid l q) = map_spmf (chop l k) (iid (k * l) q)"
proof (induction k)
  case 0 show ?case by (simp add: chop_def)
next
  case (Suc k)
  have "map_spmf (chop l (Suc k)) (iid (Suc k * l) q)
      = iid l q \<bind> (\<lambda>a. iid (k * l) q \<bind> (\<lambda>b. return_spmf (chop l (Suc k) (a @ b))))"
    by (simp add: iid_append map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = iid l q \<bind> (\<lambda>a. iid (k * l) q \<bind> (\<lambda>b. return_spmf (a # chop l k b)))"
    by (rule bind_spmf_cong[OF refl]) (simp add: chop_Suc_append[OF set_iid_length])
  also have "\<dots> = iid l q \<bind> (\<lambda>a. map_spmf (chop l k) (iid (k * l) q) \<bind> (\<lambda>bs. return_spmf (a # bs)))"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = iid (Suc k) (iid l q)" by (simp only: Suc.IH[symmetric] iid.simps)
  finally show ?case by simp
qed

lemma concat_map_upt:
  assumes "0 < l"
  shows "concat (map (\<lambda>i. map (f i) [0..<l]) [0..<k]) = map (\<lambda>j. f (j div l) (j mod l)) [0..<k * l]"
proof (induction k)
  case 0 show ?case by simp
next
  case (Suc k)
  have a: "[0..<Suc k * l] = [0..<k * l] @ map (\<lambda>u. u + k * l) [0..<l]"
    unfolding map_add_upt using upt_add_eq_append[of 0 "k * l" l] by (simp add: add.commute)
  have b: "map (\<lambda>j. f (j div l) (j mod l)) (map (\<lambda>u. u + k * l) [0..<l]) = map (f k) [0..<l]"
    unfolding map_map o_def by (rule map_cong[OF refl]) (use assms in simp)
  show ?case unfolding a map_append b using Suc.IH by simp
qed

section \<open>Definitions\<close>

locale session_defs =
  fixes n d S \<kappa> :: nat and C0 :: "nat set"
    and pgen :: "'pub spmf"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'r \<Rightarrow> bool"
    and hand :: "'pub \<Rightarrow> 'r \<Rightarrow> 'p"
    and ideal :: "'i spmf"
    and ipub :: "'i \<Rightarrow> 'pub"
    and shand :: "nat set \<Rightarrow> 'r \<Rightarrow> 'i \<Rightarrow> 'p"
begin

text \<open>One session, seen by the set C when a attempts have been aborted: the public seed, the
  aborted attempts in full, and the view of C in the current attempt.\<close>

definition sview :: "nat set \<Rightarrow> nat \<Rightarrow> 'pub \<Rightarrow> 'r list \<Rightarrow> 'pub \<times> 'r list \<times> 'v" where
  "sview C a \<pi> rs = (\<pi>, take a rs, view C (natt rs a))"

definition sres :: "nat set \<Rightarrow> nat \<Rightarrow> 'pub \<times> 'r list \<times> 'v \<Rightarrow> 'pub \<times> 'r list \<times> 'v" where
  "sres C a t = (fst t, take a (fst (snd t)),
       if a < length (fst (snd t)) then view C (fst (snd t) ! a) else res C (snd (snd t)))"

definition spost :: "'pub \<Rightarrow> 'r \<Rightarrow> 'p option" where
  "spost \<pi> r = (if ok r then Some (hand \<pi> r) else None)"

definition spost' :: "nat set \<Rightarrow> 'r \<Rightarrow> 'i \<Rightarrow> 'p option" where
  "spost' C r w = (if ok r then Some (shand C r w) else None)"

definition att :: "('pub \<times> 'r list) spmf" where
  "att = pair_spmf pgen (iid (Suc \<kappa>) \<mu>)"

definition att' :: "('r list \<times> 'i) spmf" where
  "att' = pair_spmf (iid (Suc \<kappa>) \<mu>) ideal"

definition pview :: "aidx \<Rightarrow> ('pub \<times> 'r list) list \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list" where
  "pview \<iota> zs = map (\<lambda>i. sview (fst \<iota>) (snd \<iota> i) (fst (zs ! i)) (snd (zs ! i))) [0..<S]"

definition pres :: "aidx \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list" where
  "pres \<iota> vs = map (\<lambda>i. sres (fst \<iota>) (snd \<iota> i) (vs ! i)) [0..<S]"

definition pposts :: "aidx \<Rightarrow> ('pub \<times> 'r list) list \<Rightarrow> 'p option list" where
  "pposts \<iota> zs = map (\<lambda>i. spost (fst (zs ! i)) (natt (snd (zs ! i)) (snd \<iota> i))) [0..<S]"

definition pview' :: "aidx \<Rightarrow> ('r list \<times> 'i) list \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list" where
  "pview' \<iota> ws = map (\<lambda>i. sview (fst \<iota>) (snd \<iota> i) (ipub (snd (ws ! i))) (fst (ws ! i))) [0..<S]"

definition pposts' :: "aidx \<Rightarrow> ('r list \<times> 'i) list \<Rightarrow> 'p option list" where
  "pposts' \<iota> ws = map (\<lambda>i. spost' (fst \<iota>) (natt (fst (ws ! i)) (snd \<iota> i)) (snd (ws ! i))) [0..<S]"

definition aidx0 :: aidx where "aidx0 = (C0, \<lambda>_. 0)"

definition corr :: "(('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option) \<Rightarrow> ('pub \<times> 'r list) list \<Rightarrow> aidx" where
  "corr \<sigma> zs = arun \<sigma> (astep n d S \<kappa>) (d + S * \<kappa>) aidx0 (\<lambda>\<iota>. pview \<iota> zs)"

definition corr' :: "(('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option) \<Rightarrow> ('r list \<times> 'i) list \<Rightarrow> aidx" where
  "corr' \<sigma> ws = arun \<sigma> (astep n d S \<kappa>) (d + S * \<kappa>) aidx0 (\<lambda>\<iota>. pview' \<iota> ws)"

text \<open>A game on the pool: any function B of the index reached, the views there, and what the
  current attempts hand on.\<close>

definition pool_game :: "(aidx \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list \<Rightarrow> 'p option list \<Rightarrow> 'a spmf)
    \<Rightarrow> (('pub \<times> 'r list \<times> 'v) list \<Rightarrow> amove option) \<Rightarrow> 'a spmf" where
  "pool_game B \<sigma> = iid S att \<bind> (\<lambda>zs. let \<iota> = corr \<sigma> zs in B \<iota> (pview \<iota> zs) (pposts \<iota> zs))"

end

section \<open>The pool, for the index the adversary reaches\<close>

locale session_pool = session_defs n d S \<kappa> C0 pgen \<mu> view res ok hand ideal ipub shand
  for n d S \<kappa> :: nat and C0 :: "nat set"
    and pgen :: "'pub spmf"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'r \<Rightarrow> bool"
    and hand :: "'pub \<Rightarrow> 'r \<Rightarrow> 'p"
    and ideal :: "'i spmf"
    and ipub :: "'i \<Rightarrow> 'pub"
    and shand :: "nat set \<Rightarrow> 'r \<Rightarrow> 'i \<Rightarrow> 'p" +
  assumes view_res: "C \<subseteq> C' \<Longrightarrow> view C r = res C (view C' r)"
    and lossless_mu: "lossless_spmf \<mu>"
    and C0_ok: "C0 \<subseteq> {..<n}" "card C0 \<le> d"
    and pre_open: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d \<rbrakk> \<Longrightarrow>
       map_spmf (\<lambda>z. (fst z, view C (snd z), if ok (snd z) then Some (hand (fst z) (snd z)) else None)) (pair_spmf pgen \<mu>)
     = map_spmf (\<lambda>w. (ipub (snd w), view C (fst w), if ok (fst w) then Some (shand C (fst w) (snd w)) else None))
         (pair_spmf \<mu> ideal)"
begin

lemma pre_open_post:
  assumes "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d"
  shows "map_spmf (\<lambda>z. (fst z, view C (snd z), spost (fst z) (snd z))) (pair_spmf pgen \<mu>)
       = map_spmf (\<lambda>w. (ipub (snd w), view C (fst w), spost' C (fst w) (snd w))) (pair_spmf \<mu> ideal)"
  unfolding spost_def spost'_def by (rule pre_open[OF assms])

lemma aidx0_asets: "aidx0 \<in> asets n d S \<kappa> C0"
  using C0_ok by (simp add: aidx0_def asets_def)

lemma sview_res:
  assumes "C \<subseteq> C'" "a \<le> a'"
  shows "sview C a \<pi> rs = sres C a (sview C' a' \<pi> rs)"
proof -
  have t: "take a (take a' rs) = take a rs" using assms(2) by (simp add: min_def)
  have v: "(if a < length (take a' rs) then view C (take a' rs ! a) else res C (view C' (natt rs a'))) = view C (natt rs a)"
  proof (cases "a < length (take a' rs)")
    case True
    then have "a < a'" "a < length rs" by simp_all
    then show ?thesis using True by (simp add: natt_nth)
  next
    case False
    have e1: "natt rs a' = natt rs a"
    proof (cases "a' \<le> length rs")
      case True
      then have "a = a'" using False assms(2) by simp
      then show ?thesis by simp
    next
      case f: False
      then have L: "length rs \<le> a" using False by simp
      have m1: "min a (length rs - 1) = length rs - 1" using L by arith
      have m2: "min a' (length rs - 1) = length rs - 1" using f by arith
      show ?thesis by (simp only: natt_def m1 m2)
    qed
    show ?thesis unfolding if_not_P[OF False] e1 by (rule view_res[OF assms(1), symmetric])
  qed
  show ?thesis unfolding sview_def sres_def fst_conv snd_conv t v by (rule refl)
qed

lemma pres_map:
  assumes "ale \<iota> \<iota>'"
  shows "pres \<iota> (map (\<lambda>i. sview (fst \<iota>') (snd \<iota>' i) (P i) (R i)) [0..<S])
       = map (\<lambda>i. sview (fst \<iota>) (snd \<iota> i) (P i) (R i)) [0..<S]"
  unfolding pres_def
proof (rule map_cong[OF refl])
  fix i assume "i \<in> set [0..<S]"
  then have i: "i < S" by simp
  have e: "sview (fst \<iota>) (snd \<iota> i) (P i) (R i) = sres (fst \<iota>) (snd \<iota> i) (sview (fst \<iota>') (snd \<iota>' i) (P i) (R i))"
    by (rule sview_res) (use assms in \<open>simp_all add: ale_def\<close>)
  show "sres (fst \<iota>) (snd \<iota> i) (map (\<lambda>i. sview (fst \<iota>') (snd \<iota>' i) (P i) (R i)) [0..<S] ! i)
      = sview (fst \<iota>) (snd \<iota> i) (P i) (R i)"
    using i by (simp add: e)
qed

lemma slot_static:
  assumes C: "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" and a: "a \<le> \<kappa>"
  shows "map_spmf (\<lambda>z. (sview C a (fst z) (snd z), spost (fst z) (natt (snd z) a))) att
       = map_spmf (\<lambda>w. (sview C a (ipub (snd w)) (fst w), spost' C (natt (fst w) a) (snd w))) att'"
proof -
  let ?D = "iid (Suc \<kappa>) \<mu>"
  have sp: "map_spmf (\<lambda>rs. (take a rs, rs ! a)) ?D = pair_spmf (iid a \<mu>) \<mu>"
    by (rule iid_split_at[OF lossless_mu]) (use a in simp)
  have nat: "natt rs a = rs ! a" if "rs \<in> set_spmf ?D" for rs
    using set_iid_length[OF that] a by (simp add: natt_nth)
  have "map_spmf (\<lambda>z. (sview C a (fst z) (snd z), spost (fst z) (natt (snd z) a))) att
      = map_spmf (\<lambda>t. ((fst t, fst (snd t), view C (snd (snd t))), spost (fst t) (snd (snd t))))
          (pair_spmf pgen (map_spmf (\<lambda>rs. (take a rs, rs ! a)) ?D))"
    unfolding att_def pair_map_spmf2 spmf.map_comp
    by (rule map_spmf_cong[OF refl]) (auto simp add: sview_def nat)
  also have "\<dots> = iid a \<mu> \<bind> (\<lambda>disc. map_spmf (\<lambda>t. ((fst t, disc, fst (snd t)), snd (snd t)))
        (map_spmf (\<lambda>z. (fst z, view C (snd z), spost (fst z) (snd z))) (pair_spmf pgen \<mu>)))"
    unfolding sp pair_split_left by (simp add: spmf.map_comp o_def)
  also have "\<dots> = iid a \<mu> \<bind> (\<lambda>disc. map_spmf (\<lambda>t. ((fst t, disc, fst (snd t)), snd (snd t)))
        (map_spmf (\<lambda>w. (ipub (snd w), view C (fst w), spost' C (fst w) (snd w))) (pair_spmf \<mu> ideal)))"
    by (simp only: pre_open_post[OF C])
  also have "\<dots> = map_spmf (\<lambda>t. ((ipub (snd t), fst (fst t), view C (snd (fst t))), spost' C (snd (fst t)) (snd t)))
        (pair_spmf (map_spmf (\<lambda>rs. (take a rs, rs ! a)) ?D) ideal)"
    unfolding sp pair_split_right by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (\<lambda>w. (sview C a (ipub (snd w)) (fst w), spost' C (natt (fst w) a) (snd w))) att'"
    unfolding att'_def pair_map_spmf1 spmf.map_comp
    by (rule map_spmf_cong[OF refl]) (auto simp add: sview_def nat)
  finally show ?thesis .
qed

lemma pool_static:
  assumes \<iota>: "\<iota> \<in> asets n d S \<kappa> C0"
  shows "map_spmf (\<lambda>zs. (pview \<iota> zs, pposts \<iota> zs)) (iid S att)
       = map_spmf (\<lambda>ws. (pview' \<iota> ws, pposts' \<iota> ws)) (iid S att')"
proof -
  define f where "f = (\<lambda>(i :: nat) (z :: 'pub \<times> 'r list).
      (sview (fst \<iota>) (snd \<iota> i) (fst z) (snd z), spost (fst z) (natt (snd z) (snd \<iota> i))))"
  define g where "g = (\<lambda>(i :: nat) (w :: 'r list \<times> 'i).
      (sview (fst \<iota>) (snd \<iota> i) (ipub (snd w)) (fst w), spost' (fst \<iota>) (natt (fst w) (snd \<iota> i)) (snd w)))"
  have fg: "map_spmf (f i) att = map_spmf (g i) att'" for i
    unfolding f_def g_def by (rule slot_static) (use \<iota> in \<open>simp_all add: asets_def\<close>)
  have U: "map_spmf (\<lambda>zs. map (\<lambda>i. f i (zs ! i)) [0..<S]) (iid S att)
      = map_spmf (\<lambda>ws. map (\<lambda>i. g i (ws ! i)) [0..<S]) (iid S att')"
    by (rule iid_map_pos) (rule fg)
  have l: "(\<lambda>zs. (pview \<iota> zs, pposts \<iota> zs)) = (\<lambda>zs. (\<lambda>L. (map fst L, map snd L)) (map (\<lambda>i. f i (zs ! i)) [0..<S]))"
    by (rule ext) (simp add: pview_def pposts_def f_def o_def)
  have r: "(\<lambda>ws. (pview' \<iota> ws, pposts' \<iota> ws)) = (\<lambda>ws. (\<lambda>L. (map fst L, map snd L)) (map (\<lambda>i. g i (ws ! i)) [0..<S]))"
    by (rule ext) (simp add: pview'_def pposts'_def g_def o_def)
  have "map_spmf (\<lambda>zs. (\<lambda>L. (map fst L, map snd L)) (map (\<lambda>i. f i (zs ! i)) [0..<S])) (iid S att)
      = map_spmf (\<lambda>L. (map fst L, map snd L)) (map_spmf (\<lambda>zs. map (\<lambda>i. f i (zs ! i)) [0..<S]) (iid S att))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (\<lambda>L. (map fst L, map snd L)) (map_spmf (\<lambda>ws. map (\<lambda>i. g i (ws ! i)) [0..<S]) (iid S att'))"
    by (simp only: U)
  also have "\<dots> = map_spmf (\<lambda>ws. (\<lambda>L. (map fst L, map snd L)) (map (\<lambda>i. g i (ws ! i)) [0..<S])) (iid S att')"
    by (simp add: spmf.map_comp o_def)
  finally show ?thesis unfolding l r .
qed

theorem pool_adaptive:
  "map_spmf (\<lambda>zs. let \<iota> = corr \<sigma> zs in (\<iota>, pview \<iota> zs, pposts \<iota> zs)) (iid S att)
 = map_spmf (\<lambda>ws. let \<iota> = corr' \<sigma> ws in (\<iota>, pview' \<iota> ws, pposts' \<iota> ws)) (iid S att')"
  unfolding corr_def corr'_def
proof (rule aidx.adaptive_from_static[where J="asets n d S \<kappa> C0" and res=pres])
  show "finite (asets n d S \<kappa> C0)" by (rule finite_asets)
  show "arun \<sigma> (astep n d S \<kappa>) (d + S * \<kappa>) aidx0 vw \<in> asets n d S \<kappa> C0" for vw :: "aidx \<Rightarrow> ('pub \<times> 'r list \<times> 'v) list"
    by (rule arun_asets) (rule aidx0_asets)
  show "pview \<iota> zs = pres \<iota> (pview \<iota>' zs)" if "ale \<iota> \<iota>'" for \<iota> \<iota>' zs
    using pres_map[OF that, of "\<lambda>i. fst (zs ! i)" "\<lambda>i. snd (zs ! i)"] by (simp add: pview_def)
  show "pview' \<iota> ws = pres \<iota> (pview' \<iota>' ws)" if "ale \<iota> \<iota>'" for \<iota> \<iota>' ws
    using pres_map[OF that, of "\<lambda>i. ipub (snd (ws ! i))" "\<lambda>i. fst (ws ! i)"] by (simp add: pview'_def)
  show "map_spmf (\<lambda>zs. (pview \<iota> zs, pposts \<iota> zs)) (iid S att)
      = map_spmf (\<lambda>ws. (pview' \<iota> ws, pposts' \<iota> ws)) (iid S att')"
    if "\<iota> \<in> asets n d S \<kappa> C0" for \<iota>
    using that by (rule pool_static)
qed

text \<open>Every game on the pool is the same game on the simulated pool.\<close>

theorem pool_game_ideal:
  "pool_game B \<sigma> = iid S att' \<bind> (\<lambda>ws. let \<iota> = corr' \<sigma> ws in B \<iota> (pview' \<iota> ws) (pposts' \<iota> ws))"
proof -
  have "pool_game B \<sigma>
      = map_spmf (\<lambda>zs. let \<iota> = corr \<sigma> zs in (\<iota>, pview \<iota> zs, pposts \<iota> zs)) (iid S att)
        \<bind> (\<lambda>t. B (fst t) (fst (snd t)) (snd (snd t)))"
    by (simp add: pool_game_def bind_map_spmf o_def Let_def)
  also have "\<dots> = map_spmf (\<lambda>ws. let \<iota> = corr' \<sigma> ws in (\<iota>, pview' \<iota> ws, pposts' \<iota> ws)) (iid S att')
        \<bind> (\<lambda>t. B (fst t) (fst (snd t)) (snd (snd t)))"
    by (simp only: pool_adaptive)
  also have "\<dots> = iid S att' \<bind> (\<lambda>ws. let \<iota> = corr' \<sigma> ws in B \<iota> (pview' \<iota> ws) (pposts' \<iota> ws))"
    by (simp add: bind_map_spmf o_def Let_def)
  finally show ?thesis .
qed

end

section \<open>More state for a corrupted party\<close>

text \<open>
  \<open>Leak_Ext\<close> for a pool of sessions: the randomness \<open>\<mu>'\<close> is larger and the view \<open>view' C\<close>
  contains more; \<open>proj\<close> reads off the randomness of the base session, which alone determines
  what the session hands on. The obligation \<open>ext\<close> is the one of \<open>leak_ext\<close>, word for word.
\<close>

locale session_leak_ext = base: session_pool n d S \<kappa> C0 pgen \<mu> view res ok hand ideal ipub shand
  for n d S \<kappa> :: nat and C0 :: "nat set"
    and pgen :: "'pub spmf"
    and \<mu> :: "'r spmf"
    and view :: "nat set \<Rightarrow> 'r \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'r \<Rightarrow> bool"
    and hand :: "'pub \<Rightarrow> 'r \<Rightarrow> 'p"
    and ideal :: "'i spmf"
    and ipub :: "'i \<Rightarrow> 'pub"
    and shand :: "nat set \<Rightarrow> 'r \<Rightarrow> 'i \<Rightarrow> 'p" +
  fixes \<mu>' :: "'r2 spmf"
    and view' :: "nat set \<Rightarrow> 'r2 \<Rightarrow> 'v2"
    and res' :: "nat set \<Rightarrow> 'v2 \<Rightarrow> 'v2"
    and proj :: "'r2 \<Rightarrow> 'r"
    and ok' :: "'r2 \<Rightarrow> bool"
    and lk :: "'e spmf"
    and G :: "nat set \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'v2"
    and oke :: "'e \<Rightarrow> bool"
  assumes view'_res: "C \<subseteq> C' \<Longrightarrow> view' C r' = res' C (view' C' r')"
    and lossless_mu': "lossless_spmf \<mu>'"
    and ext: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d \<rbrakk> \<Longrightarrow>
       map_spmf (\<lambda>r'. (view' C r', if ok' r' then Some (proj r') else None)) \<mu>'
     = map_spmf (\<lambda>t. (G C (view C (fst t)) (snd t), if oke (snd t) \<and> ok (fst t) then Some (fst t) else None))
         (pair_spmf \<mu> lk)"

sublocale session_leak_ext \<subseteq> ext: session_pool n d S \<kappa> C0 pgen \<mu>' view' res' ok'
    "\<lambda>\<pi> r'. hand \<pi> (proj r')" ideal ipub "\<lambda>C r'. shand C (proj r')"
proof
  show "view' C r = res' C (view' C' r)" if "C \<subseteq> C'" for C C' r using that by (rule view'_res)
  show "lossless_spmf \<mu>'" by (rule lossless_mu')
  show "C0 \<subseteq> {..<n}" "card C0 \<le> d" by (rule base.C0_ok)+
  show "map_spmf (\<lambda>z. (fst z, view' C (snd z), if ok' (snd z) then Some (hand (fst z) (proj (snd z))) else None)) (pair_spmf pgen \<mu>')
     = map_spmf (\<lambda>w. (ipub (snd w), view' C (fst w), if ok' (fst w) then Some (shand C (proj (fst w)) (snd w)) else None))
         (pair_spmf \<mu>' ideal)"
    if C: "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C
  proof -
    define po where "po r' = (if ok' r' then Some (proj r') else None)" for r'
    define pq where "pq t = (if oke (snd t) \<and> ok (fst t) then Some (fst t) else None)" for t :: "'r \<times> 'e"
    define bs where "bs e \<pi> r = (if oke e then base.spost \<pi> r else None)" for e \<pi> r
    define bs' where "bs' e r ka = (if oke e then base.spost' C r ka else None)" for e r and ka :: 'i
    define cpx where "cpx r' ka = (if ok' r' then Some (shand C (proj r') ka) else None)" for r' and ka :: 'i
    note ext' = ext[OF C, folded po_def pq_def]
    have sp: "(if ok' r' then Some (hand \<pi> (proj r')) else None) = map_option (hand \<pi>) (po r')" for \<pi> r'
      by (simp add: po_def)
    have sp': "cpx r' ka = map_option (\<lambda>r. shand C r ka) (po r')" for r' ka
      by (simp add: cpx_def po_def)
    have q: "map_option (hand \<pi>) (pq (r, e)) = bs e \<pi> r" for \<pi> r e
      by (simp add: base.spost_def pq_def bs_def)
    have q': "map_option (\<lambda>r. shand C r ka) (pq (r, e)) = bs' e r ka" for r e ka
      by (simp add: base.spost'_def pq_def bs'_def)

    have "map_spmf (\<lambda>z. (fst z, view' C (snd z), if ok' (snd z) then Some (hand (fst z) (proj (snd z))) else None)) (pair_spmf pgen \<mu>')
        = pgen \<bind> (\<lambda>\<pi>. map_spmf (\<lambda>vo. (\<pi>, fst vo, map_option (hand \<pi>) (snd vo)))
            (map_spmf (\<lambda>r'. (view' C r', po r')) \<mu>'))"
      by (simp add: sp pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = pgen \<bind> (\<lambda>\<pi>. map_spmf (\<lambda>vo. (\<pi>, fst vo, map_option (hand \<pi>) (snd vo)))
            (map_spmf (\<lambda>t. (G C (view C (fst t)) (snd t), pq t)) (pair_spmf \<mu> lk)))"
      by (simp only: ext')
    also have "\<dots> = pgen \<bind> (\<lambda>\<pi>. \<mu> \<bind> (\<lambda>r. lk \<bind> (\<lambda>e. return_spmf (\<pi>, G C (view C r) e, bs e \<pi> r))))"
      by (simp add: q pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = lk \<bind> (\<lambda>e. pgen \<bind> (\<lambda>\<pi>. \<mu> \<bind> (\<lambda>r. return_spmf (\<pi>, G C (view C r) e, bs e \<pi> r))))"
      by (rule bind3_rot)
    also have "\<dots> = lk \<bind> (\<lambda>e. map_spmf (\<lambda>t. (fst t, G C (fst (snd t)) e, if oke e then snd (snd t) else None))
            (map_spmf (\<lambda>z. (fst z, view C (snd z), base.spost (fst z) (snd z))) (pair_spmf pgen \<mu>)))"
    proof (rule bind_spmf_cong[OF refl])
      fix e
      show "pgen \<bind> (\<lambda>\<pi>. \<mu> \<bind> (\<lambda>r. return_spmf (\<pi>, G C (view C r) e, bs e \<pi> r)))
          = map_spmf (\<lambda>t. (fst t, G C (fst (snd t)) e, if oke e then snd (snd t) else None))
            (map_spmf (\<lambda>z. (fst z, view C (snd z), base.spost (fst z) (snd z))) (pair_spmf pgen \<mu>))"
        by (cases "oke e") (simp_all add: bs_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    qed
    also have "\<dots> = lk \<bind> (\<lambda>e. map_spmf (\<lambda>t. (fst t, G C (fst (snd t)) e, if oke e then snd (snd t) else None))
            (map_spmf (\<lambda>w. (ipub (snd w), view C (fst w), base.spost' C (fst w) (snd w))) (pair_spmf \<mu> ideal)))"
      by (simp only: base.pre_open_post[OF C])
    also have "\<dots> = lk \<bind> (\<lambda>e. \<mu> \<bind> (\<lambda>r. ideal \<bind> (\<lambda>ka. return_spmf (ipub ka, G C (view C r) e, bs' e r ka))))"
    proof (rule bind_spmf_cong[OF refl])
      fix e
      show "map_spmf (\<lambda>t. (fst t, G C (fst (snd t)) e, if oke e then snd (snd t) else None))
            (map_spmf (\<lambda>w. (ipub (snd w), view C (fst w), base.spost' C (fst w) (snd w))) (pair_spmf \<mu> ideal))
          = \<mu> \<bind> (\<lambda>r. ideal \<bind> (\<lambda>ka. return_spmf (ipub ka, G C (view C r) e, bs' e r ka)))"
        by (cases "oke e") (simp_all add: bs'_def pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    qed
    also have "\<dots> = ideal \<bind> (\<lambda>ka. \<mu> \<bind> (\<lambda>r. lk \<bind> (\<lambda>e. return_spmf (ipub ka, G C (view C r) e, bs' e r ka))))"
    proof -
      have "ideal \<bind> (\<lambda>ka. \<mu> \<bind> (\<lambda>r. lk \<bind> (\<lambda>e. return_spmf (ipub ka, G C (view C r) e, bs' e r ka))))
          = lk \<bind> (\<lambda>e. ideal \<bind> (\<lambda>ka. \<mu> \<bind> (\<lambda>r. return_spmf (ipub ka, G C (view C r) e, bs' e r ka))))"
        by (rule bind3_rot)
      also have "\<dots> = lk \<bind> (\<lambda>e. \<mu> \<bind> (\<lambda>r. ideal \<bind> (\<lambda>ka. return_spmf (ipub ka, G C (view C r) e, bs' e r ka))))"
        by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
      finally show ?thesis by (rule sym)
    qed
    also have "\<dots> = ideal \<bind> (\<lambda>ka. map_spmf (\<lambda>vo. (ipub ka, fst vo, map_option (\<lambda>r. shand C r ka) (snd vo)))
            (map_spmf (\<lambda>t. (G C (view C (fst t)) (snd t), pq t)) (pair_spmf \<mu> lk)))"
      by (simp add: q' pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = ideal \<bind> (\<lambda>ka. map_spmf (\<lambda>vo. (ipub ka, fst vo, map_option (\<lambda>r. shand C r ka) (snd vo)))
            (map_spmf (\<lambda>r'. (view' C r', po r')) \<mu>'))"
      by (simp only: ext')
    also have "\<dots> = ideal \<bind> (\<lambda>ka. \<mu>' \<bind> (\<lambda>r'. return_spmf (ipub ka, view' C r', cpx r' ka)))"
      by (simp add: sp' map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = \<mu>' \<bind> (\<lambda>r'. ideal \<bind> (\<lambda>ka. return_spmf (ipub ka, view' C r', cpx r' ka)))"
      by (rule bind_commute_spmf)
    also have "\<dots> = map_spmf (\<lambda>w. (ipub (snd w), view' C (fst w), cpx (fst w) (snd w))) (pair_spmf \<mu>' ideal)"
      by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    finally show ?thesis by (simp only: cpx_def)
  qed
qed

section \<open>Parties that send wrong messages before the opening\<close>

text \<open>
  \<open>Active_Checks\<close> for a pool of sessions; the text there describes the parameters. The exact
  game (an attempt with an invalid deviation always fails) satisfies \<open>session_pool\<close>, and every
  game on the pool differs between the protocol's verdict and the exact one by at most \<open>\<epsilon>\<close> per
  attempt of every session.
\<close>

locale session_active = base: session_pool n d S \<kappa> C0 pgen "pair_spmf \<mu>h coin" view res ok hand ideal ipub shand
  for n d S \<kappa> :: nat and C0 :: "nat set"
    and pgen :: "'pub spmf"
    and \<mu>h :: "'h spmf"
    and coin :: "'g spmf"
    and view :: "nat set \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'v"
    and res :: "nat set \<Rightarrow> 'v \<Rightarrow> 'v"
    and ok :: "'h \<times> 'g \<Rightarrow> bool"
    and hand :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'p"
    and ideal :: "'i spmf"
    and ipub :: "'i \<Rightarrow> 'pub"
    and shand :: "nat set \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'i \<Rightarrow> 'p" +
  fixes pre :: "'h \<Rightarrow> 'w"
    and prev :: "'v \<Rightarrow> 'w"
    and \<Delta> :: "'w \<Rightarrow> 'dv"
    and valid :: "'dv \<Rightarrow> bool"
    and sh :: "'dv \<Rightarrow> 'h \<Rightarrow> 'h"
    and act :: "'dv \<Rightarrow> 'w \<Rightarrow> 'w"
    and dview :: "'dv \<Rightarrow> nat set \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'u"
    and dres :: "nat set \<Rightarrow> 'u \<Rightarrow> 'u"
    and dhand :: "'dv \<Rightarrow> 'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'p"
    and pass :: "'dv \<Rightarrow> 'h \<Rightarrow> 'g \<Rightarrow> bool"
    and \<epsilon> :: real
  assumes fin_pre: "finite (range pre)"
    and pre_view: "\<lbrakk> C0 \<subseteq> C; C \<subseteq> {..<n}; card C \<le> d \<rbrakk> \<Longrightarrow> prev (view C (h, \<gamma>)) = pre h"
    and sh_inv: "valid \<delta> \<Longrightarrow> map_spmf (sh \<delta>) \<mu>h = \<mu>h"
    and pre_sh: "valid \<delta> \<Longrightarrow> h \<in> set_spmf \<mu>h \<Longrightarrow> pre (sh \<delta> h) = act \<delta> (pre h)"
    and act_inj: "valid \<delta> \<Longrightarrow> inj (act \<delta>)"
    and dview_res: "C \<subseteq> C' \<Longrightarrow> dview \<delta> C z = dres C (dview \<delta> C' z)"
    and sound: "\<not> valid \<delta> \<Longrightarrow> measure (measure_spmf coin) {\<gamma>. pass \<delta> h \<gamma>} \<le> \<epsilon>"
    and eps_nonneg: "0 \<le> \<epsilon>"
begin

definition Zc :: "('h \<times> 'g) spmf" where "Zc = pair_spmf \<mu>h coin"

definition dv :: "'h \<times> 'g \<Rightarrow> 'dv" where "dv z = \<Delta> (pre (fst z))"

definition eff :: "'h \<times> 'g \<Rightarrow> 'h \<times> 'g" where "eff z = (sh (dv z) (fst z), snd z)"

definition aview :: "nat set \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'w \<times> ('v + 'u)" where
  "aview C z = (pre (fst z), if valid (dv z) then Inl (view C (eff z)) else Inr (dview (dv z) C z))"

definition ares :: "nat set \<Rightarrow> 'w \<times> ('v + 'u) \<Rightarrow> 'w \<times> ('v + 'u)" where
  "ares C t = (fst t, case snd t of Inl v \<Rightarrow> Inl (res C v) | Inr u \<Rightarrow> Inr (dres C u))"

definition okx :: "'h \<times> 'g \<Rightarrow> bool" where
  "okx z \<longleftrightarrow> valid (dv z) \<and> ok (eff z)"

definition okr :: "'h \<times> 'g \<Rightarrow> bool" where
  "okr z \<longleftrightarrow> (if valid (dv z) then ok (eff z) else pass (dv z) (fst z) (snd z))"

definition badz :: "'h \<times> 'g \<Rightarrow> bool" where
  "badz z \<longleftrightarrow> \<not> valid (dv z) \<and> pass (dv z) (fst z) (snd z)"

definition handr :: "'pub \<Rightarrow> 'h \<times> 'g \<Rightarrow> 'p" where
  "handr \<pi> z = (if valid (dv z) then hand \<pi> (eff z) else dhand (dv z) \<pi> z)"

lemma lossless_Zc: "lossless_spmf Zc"
  unfolding Zc_def by (rule base.lossless_mu)

lemma pub_marginal:
  "map_spmf (\<lambda>s. (ipub (snd s), fst s)) (pair_spmf Zc ideal) = pair_spmf pgen Zc"
proof -
  note e = base.pre_open_post[OF subset_refl base.C0_ok, folded Zc_def]
  have l: "map_spmf fst (map_spmf (\<lambda>z. (fst z, view C0 (snd z), base.spost (fst z) (snd z))) (pair_spmf pgen Zc)) = pgen"
    by (simp add: spmf.map_comp o_def lossless_Zc lossless_weight_spmfD)
  have r: "map_spmf fst (map_spmf (\<lambda>w. (ipub (snd w), view C0 (fst w), base.spost' C0 (fst w) (snd w))) (pair_spmf Zc ideal))
      = map_spmf ipub ideal"
  proof -
    have "map_spmf (\<lambda>w. ipub (snd w)) (pair_spmf Zc ideal) = bind_spmf Zc (\<lambda>_. map_spmf ipub ideal)"
      by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
    also have "\<dots> = map_spmf ipub ideal"
      by (simp add: bind_spmf_const lossless_Zc lossless_weight_spmfD)
    finally show ?thesis by (simp add: spmf.map_comp o_def)
  qed
  from arg_cong[where f="map_spmf fst", OF e]
  have pg: "pgen = map_spmf ipub ideal" unfolding l r .
  have "map_spmf (\<lambda>s. (ipub (snd s), fst s)) (pair_spmf Zc ideal)
      = Zc \<bind> (\<lambda>z. map_spmf (\<lambda>\<pi>. (\<pi>, z)) (map_spmf ipub ideal))"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = Zc \<bind> (\<lambda>z. map_spmf (\<lambda>\<pi>. (\<pi>, z)) pgen)" by (simp only: pg[symmetric])
  also have "\<dots> = bind_spmf pgen (\<lambda>\<pi>. bind_spmf Zc (\<lambda>z. return_spmf (\<pi>, z)))"
    unfolding map_spmf_conv_bind_spmf by (rule bind_commute_spmf)
  also have "\<dots> = pair_spmf pgen Zc" by (simp add: pair_spmf_alt_def)
  finally show ?thesis .
qed

end

text \<open>The exact game satisfies the interface.\<close>

sublocale session_active \<subseteq> ex: session_pool n d S \<kappa> C0 pgen "pair_spmf \<mu>h coin" aview ares okx
    "\<lambda>\<pi> z. hand \<pi> (eff z)" ideal ipub "\<lambda>C z. shand C (eff z)"
proof
  show "aview C z = ares C (aview C' z)" if "C \<subseteq> C'" for C C' z
    by (simp add: aview_def ares_def base.view_res[OF that] dview_res[OF that])
  show "lossless_spmf (pair_spmf \<mu>h coin)" by (rule base.lossless_mu)
  show "C0 \<subseteq> {..<n}" "card C0 \<le> d" by (rule base.C0_ok)+
  show "map_spmf (\<lambda>z. (fst z, aview C (snd z), if okx (snd z) then Some (hand (fst z) (eff (snd z))) else None))
           (pair_spmf pgen (pair_spmf \<mu>h coin))
     = map_spmf (\<lambda>w. (ipub (snd w), aview C (fst w), if okx (fst w) then Some (shand C (eff (fst w)) (snd w)) else None))
         (pair_spmf (pair_spmf \<mu>h coin) ideal)"
    if C: "C0 \<subseteq> C" "C \<subseteq> {..<n}" "card C \<le> d" for C
  proof -
    let ?L = "\<lambda>t :: 'pub \<times> ('h \<times> 'g). (fst t, aview C (snd t), if okx (snd t) then Some (hand (fst t) (eff (snd t))) else None)"
    let ?R = "\<lambda>s :: ('h \<times> 'g) \<times> 'i.
        (ipub (snd s), aview C (fst s), if okx (fst s) then Some (shand C (eff (fst s)) (snd s)) else None)"
    note base_eq = base.pre_open_post[OF C, folded Zc_def]
    have "pair_spmf pgen Zc \<bind> (\<lambda>t. return_spmf (?L t)) = pair_spmf Zc ideal \<bind> (\<lambda>s. return_spmf (?R s))"
    proof (rule bind_spmf_split_finite[where J="range pre" and I="\<lambda>t. pre (fst (snd t))" and I'="\<lambda>s. pre (fst (fst s))"])
      show "finite (range pre)" by (rule fin_pre)
      show "pre (fst (snd t)) \<in> range pre" for t :: "'pub \<times> ('h \<times> 'g)" by simp
      show "pre (fst (fst s)) \<in> range pre" for s :: "('h \<times> 'g) \<times> 'i" by simp
      fix w assume "w \<in> range pre"
      show "pair_spmf pgen Zc \<bind> (\<lambda>t. if pre (fst (snd t)) = w then return_spmf (?L t) else return_pmf None)
          = pair_spmf Zc ideal \<bind> (\<lambda>s. if pre (fst (fst s)) = w then return_spmf (?R s) else return_pmf None)"
      proof (cases "valid (\<Delta> w)")
        case True
        define T where "T z = (sh (\<Delta> w) (fst z), snd z)" for z :: "'h \<times> 'g"
        define kk where "kk t = (if prev (fst (snd t)) = act (\<Delta> w) w
            then return_spmf (fst t, (w, (Inl (fst (snd t)) :: 'v + 'u)), snd (snd t)) else return_pmf None)"
          for t :: "'pub \<times> 'v \<times> 'p option"
        have Sap: "T = apfst (sh (\<Delta> w))" by (auto simp add: T_def fun_eq_iff)
        have SZ: "map_spmf T Zc = Zc"
          unfolding Sap Zc_def pair_map_spmf1[symmetric] by (simp only: sh_inv[OF True])
        have iff: "prev (view C (T z)) = act (\<Delta> w) w \<longleftrightarrow> pre (fst z) = w" if z: "z \<in> set_spmf Zc" for z
        proof -
          have "fst z \<in> set_spmf \<mu>h" using z by (auto simp add: Zc_def)
          then have "prev (view C (T z)) = act (\<Delta> w) (pre (fst z))"
            using pre_view[OF C, of "sh (\<Delta> w) (fst z)" "snd z"] pre_sh[OF True, of "fst z"] by (simp add: T_def)
          then show ?thesis by (simp add: inj_eq[OF act_inj[OF True]])
        qed
        have ef: "eff z = T z" if "pre (fst z) = w" for z
          using that by (simp add: eff_def dv_def T_def)
        have ox: "okx z \<longleftrightarrow> ok (T z)" if "pre (fst z) = w" for z
          using that True by (simp add: okx_def dv_def ef[OF that])
        have av: "aview C z = (w, Inl (view C (T z)))" if "pre (fst z) = w" for z
          using that True by (simp add: aview_def dv_def ef[OF that])
        have ptL: "(if pre (fst z) = w then return_spmf (?L (\<pi>, z)) else return_pmf None)
            = kk (\<pi>, view C (T z), base.spost \<pi> (T z))" if z: "z \<in> set_spmf Zc" for \<pi> z
        proof (cases "pre (fst z) = w")
          case e: True
          have sp: "(if okx z then Some (hand \<pi> (eff z)) else None) = base.spost \<pi> (T z)"
            unfolding base.spost_def ef[OF e] ox[OF e] by (rule refl)
          show ?thesis using iff[OF z] e by (simp add: kk_def av[OF e] ef[OF e] ox[OF e] base.spost_def base.spost'_def)
        next
          case False
          then show ?thesis using iff[OF z] by (simp add: kk_def)
        qed
        have ptR: "(if pre (fst z) = w then return_spmf (?R (z, ka)) else return_pmf None)
            = kk (ipub ka, view C (T z), base.spost' C (T z) ka)" if z: "z \<in> set_spmf Zc" for z ka
        proof (cases "pre (fst z) = w")
          case e: True
          have sp: "(if okx z then Some (shand C (eff z) ka) else None) = base.spost' C (T z) ka"
            unfolding base.spost'_def ef[OF e] ox[OF e] by (rule refl)
          show ?thesis using iff[OF z] e by (simp add: kk_def av[OF e] ef[OF e] ox[OF e] base.spost_def base.spost'_def)
        next
          case False
          then show ?thesis using iff[OF z] by (simp add: kk_def)
        qed
        have "pair_spmf pgen Zc \<bind> (\<lambda>t. if pre (fst (snd t)) = w then return_spmf (?L t) else return_pmf None)
            = pair_spmf pgen Zc \<bind> (\<lambda>t. kk (fst t, view C (T (snd t)), base.spost (fst t) (T (snd t))))"
        proof (rule bind_spmf_cong[OF refl])
          fix t assume "t \<in> set_spmf (pair_spmf pgen Zc)"
          then have zt: "snd t \<in> set_spmf Zc" by auto
          obtain \<pi> z where t: "t = (\<pi>, z)" by (cases t)
          show "(if pre (fst (snd t)) = w then return_spmf (?L t) else return_pmf None)
              = kk (fst t, view C (T (snd t)), base.spost (fst t) (T (snd t)))"
            unfolding t using ptL[of z \<pi>] zt by (simp add: t)
        qed
        also have "\<dots> = map_spmf (\<lambda>t. (fst t, view C (snd t), base.spost (fst t) (snd t))) (pair_spmf pgen (map_spmf T Zc)) \<bind> kk"
          by (simp add: pair_map_spmf2 bind_map_spmf o_def)
        also have "\<dots> = map_spmf (\<lambda>s. (ipub (snd s), view C (fst s), base.spost' C (fst s) (snd s)))
              (pair_spmf (map_spmf T Zc) ideal) \<bind> kk"
          unfolding SZ by (simp only: base_eq)
        also have "\<dots> = pair_spmf Zc ideal \<bind> (\<lambda>s. kk (ipub (snd s), view C (T (fst s)), base.spost' C (T (fst s)) (snd s)))"
          by (simp add: pair_map_spmf1 bind_map_spmf o_def)
        also have "\<dots> = pair_spmf Zc ideal \<bind> (\<lambda>s. if pre (fst (fst s)) = w then return_spmf (?R s) else return_pmf None)"
        proof (rule bind_spmf_cong[OF refl])
          fix s assume "s \<in> set_spmf (pair_spmf Zc ideal)"
          then have zs: "fst s \<in> set_spmf Zc" by auto
          obtain z ka where s: "s = (z, ka)" by (cases s)
          show "kk (ipub (snd s), view C (T (fst s)), base.spost' C (T (fst s)) (snd s))
              = (if pre (fst (fst s)) = w then return_spmf (?R s) else return_pmf None)"
            unfolding s using ptR[of z ka] zs by (simp add: s)
        qed
        finally show ?thesis .
      next
        case False
        define kk2 where "kk2 t = (if pre (fst (snd t)) = w
            then return_spmf (fst t, (w, (Inr (dview (\<Delta> w) C (snd t)) :: 'v + 'u)), (None :: 'p option))
            else return_pmf None)"
          for t :: "'pub \<times> ('h \<times> 'g)"
        have "pair_spmf pgen Zc \<bind> (\<lambda>t. if pre (fst (snd t)) = w then return_spmf (?L t) else return_pmf None)
            = pair_spmf pgen Zc \<bind> kk2"
          by (rule bind_spmf_cong[OF refl]) (use False in \<open>auto simp add: kk2_def aview_def okx_def dv_def\<close>)
        also have "\<dots> = map_spmf (\<lambda>s. (ipub (snd s), fst s)) (pair_spmf Zc ideal) \<bind> kk2"
          by (simp only: pub_marginal)
        also have "\<dots> = pair_spmf Zc ideal \<bind> (\<lambda>s. kk2 (ipub (snd s), fst s))"
          by (simp add: bind_map_spmf o_def)
        also have "\<dots> = pair_spmf Zc ideal \<bind> (\<lambda>s. if pre (fst (fst s)) = w then return_spmf (?R s) else return_pmf None)"
          by (rule bind_spmf_cong[OF refl]) (use False in \<open>auto simp add: kk2_def aview_def okx_def dv_def\<close>)
        finally show ?thesis .
      qed
    qed
    then show ?thesis by (simp add: map_spmf_conv_bind_spmf Zc_def)
  qed
qed

text \<open>The protocol's pool: the same attempts and views, with the real check as the verdict and
  with what an attempt hands on after it passed with an error.\<close>

sublocale session_active \<subseteq> rl: session_defs n d S \<kappa> C0 pgen "pair_spmf \<mu>h coin" aview ares okr handr
    ideal ipub "\<lambda>C z. shand C (eff z)" .

context session_active
begin

lemma spost_agree: "\<not> badz z \<Longrightarrow> rl.spost \<pi> z = ex.spost \<pi> z"
  by (auto simp add: rl.spost_def ex.spost_def okr_def okx_def badz_def handr_def)

lemma pposts_agree:
  assumes zs: "zs \<in> set_spmf (iid S rl.att)"
    and nb: "\<not> (\<exists>t\<in>set zs. \<exists>z\<in>set (snd t). badz z)"
  shows "rl.pposts \<iota> zs = ex.pposts \<iota> zs"
  unfolding rl.pposts_def ex.pposts_def
proof (rule map_cong[OF refl])
  fix i assume "i \<in> set [0..<S]"
  then have i: "i < length zs" using set_iid_length[OF zs] by simp
  then have m: "zs ! i \<in> set zs" by (rule nth_mem)
  then have "zs ! i \<in> set_spmf rl.att" using zs by (rule set_iid_set[rotated])
  then have "snd (zs ! i) \<in> set_spmf (iid (Suc \<kappa>) (pair_spmf \<mu>h coin))" by (auto simp add: rl.att_def)
  then have "length (snd (zs ! i)) = Suc \<kappa>" by (rule set_iid_length)
  then have "snd (zs ! i) \<noteq> []" by auto
  then have "natt (snd (zs ! i)) (snd \<iota> i) \<in> set (snd (zs ! i))" by (rule natt_mem)
  then have "\<not> badz (natt (snd (zs ! i)) (snd \<iota> i))" using nb m by blast
  then show "rl.spost (fst (zs ! i)) (natt (snd (zs ! i)) (snd \<iota> i)) = ex.spost (fst (zs ! i)) (natt (snd (zs ! i)) (snd \<iota> i))"
    by (rule spost_agree)
qed

lemma bad_bound:
  "measure (measure_spmf (iid S rl.att)) {zs. \<exists>t\<in>set zs. \<exists>z\<in>set (snd t). badz z}
   \<le> real S * (real (Suc \<kappa>) * \<epsilon>)"
proof -
  have "measure (measure_spmf (pair_spmf \<mu>h coin)) {z. (\<lambda>h \<gamma>. \<not> valid (\<Delta> (pre h)) \<and> pass (\<Delta> (pre h)) h \<gamma>) (fst z) (snd z)} \<le> \<epsilon>"
  proof (rule pair_dep_bound)
    fix h assume "h \<in> set_spmf \<mu>h"
    show "measure (measure_spmf coin) {\<gamma>. \<not> valid (\<Delta> (pre h)) \<and> pass (\<Delta> (pre h)) h \<gamma>} \<le> \<epsilon>"
    proof (cases "valid (\<Delta> (pre h))")
      case True then show ?thesis using eps_nonneg by simp
    next
      case False then show ?thesis using sound[OF False, of h] by simp
    qed
  qed (rule eps_nonneg)
  then have z: "measure (measure_spmf (pair_spmf \<mu>h coin)) {z. badz z} \<le> \<epsilon>" by (simp add: badz_def dv_def)
  have "measure (measure_spmf rl.att) {t. (\<lambda>rs. \<exists>z\<in>set rs. badz z) (snd t)}
      \<le> measure (measure_spmf (iid (Suc \<kappa>) (pair_spmf \<mu>h coin))) {rs. \<exists>z\<in>set rs. badz z}"
    unfolding rl.att_def by (rule pair_snd_bound)
  also have "\<dots> \<le> real (Suc \<kappa>) * measure (measure_spmf (pair_spmf \<mu>h coin)) {z. badz z}" by (rule iid_union_bound)
  also have "\<dots> \<le> real (Suc \<kappa>) * \<epsilon>" using z by (simp add: mult_left_mono)
  finally have a: "measure (measure_spmf rl.att) {t. \<exists>z\<in>set (snd t). badz z} \<le> real (Suc \<kappa>) * \<epsilon>" .
  have "measure (measure_spmf (iid S rl.att)) {zs. \<exists>t\<in>set zs. (\<lambda>t. \<exists>z\<in>set (snd t). badz z) t}
      \<le> real S * measure (measure_spmf rl.att) {t. \<exists>z\<in>set (snd t). badz z}"
    by (rule iid_union_bound)
  also have "\<dots> \<le> real S * (real (Suc \<kappa>) * \<epsilon>)" using a by (simp add: mult_left_mono)
  finally show ?thesis .
qed

text \<open>Every game on the pool is close to the same game on the exact pool: they differ only
  when an attempt with an invalid deviation passes.\<close>

theorem pool_close:
  "\<bar>spmf (rl.pool_game B \<sigma>) x - spmf (ex.pool_game B \<sigma>) x\<bar> \<le> real S * (real (Suc \<kappa>) * \<epsilon>)"
proof -
  let ?p = "iid S rl.att"
  have r: "rl.pool_game B \<sigma> = ?p \<bind> (\<lambda>zs. let \<iota> = rl.corr \<sigma> zs in B \<iota> (rl.pview \<iota> zs) (rl.pposts \<iota> zs))"
    by (rule rl.pool_game_def)
  have e: "ex.pool_game B \<sigma> = ?p \<bind> (\<lambda>zs. let \<iota> = rl.corr \<sigma> zs in B \<iota> (rl.pview \<iota> zs) (ex.pposts \<iota> zs))"
    by (rule ex.pool_game_def)
  have "\<bar>spmf (rl.pool_game B \<sigma>) x - spmf (ex.pool_game B \<sigma>) x\<bar>
      \<le> measure (measure_spmf ?p) {zs. \<exists>t\<in>set zs. \<exists>z\<in>set (snd t). badz z}"
    unfolding r e
  proof (rule spmf_bind_until_bad)
    fix zs assume zs: "zs \<in> set_spmf ?p" and nb: "\<not> (\<exists>t\<in>set zs. \<exists>z\<in>set (snd t). badz z)"
    show "(let \<iota> = rl.corr \<sigma> zs in B \<iota> (rl.pview \<iota> zs) (rl.pposts \<iota> zs))
        = (let \<iota> = rl.corr \<sigma> zs in B \<iota> (rl.pview \<iota> zs) (ex.pposts \<iota> zs))"
      by (simp add: pposts_agree[OF zs nb])
  qed
  then show ?thesis using bad_bound by simp
qed

end

end
