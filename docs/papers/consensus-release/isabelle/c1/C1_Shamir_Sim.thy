theory C1_Shamir_Sim
  imports "Threshold_MLKEM_Release.Shamir" "HOL-Library.Function_Algebras"
begin

text \<open>
  Shamir simulation lifted through the public linear maps of C1 v2 (theorem.md, Hyb2).

  The ring. q is 1 modulo 2d, so R_q = Z_q[X]/(X^d + 1) is isomorphic to the product of d copies
  of the field Z_q (the NTT). An element of R_q is modelled as a function from a finite index
  type 'm to the field 'f, with pointwise operations (theory \<open>Function_Algebras\<close>); that
  isomorphism is not proved here. A degree-d sharing of s over the points xs is the sharing of
  theory \<open>Shamir\<close>: one random polynomial per coordinate.

  The statement. Take independent sharings of the long-term secrets s', s and of the pool masks
  p0, p1, p3. What an adversary holding the validators js sees over the life of the pool is
  \<^item> its own five shares;
  \<^item> every validator's vk_i = s'_i + a s_i, \<omega>_i = p0_i + a p1_i + h p3_i and
    \<zeta>_i = (p0_i + s'_i c0, p1_i + s_i c0, p3_i).
  Theorem \<open>pool_view_from_aggregates\<close>: this view is distributed exactly as a function of four
  fresh sharings of the aggregates b' = s' + a s, w = p0 + a p1 + h p3, z1 = p1 + s c0, z3 = p3
  and of uniform values for the adversary's shares of s. Theorem \<open>shamir_share_simulated\<close>: a
  fresh sharing is a function of its secret and of d uniform shares. So the view depends on the
  five secrets only through (b', w, z1, z3), for any c0, in particular for c0 = Decomp0(t - w).
\<close>

section \<open>Sharings are linear\<close>

definition cadd :: "'a::plus list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "cadd cs ks = map2 (+) cs ks"

definition cscale :: "'a::times \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "cscale c cs = map ((*) c) cs"

lemma length_cadd [simp]: "length (cadd cs ks) = min (length cs) (length ks)"
  by (simp add: cadd_def)

lemma length_cscale [simp]: "length (cscale c cs) = length cs"
  by (simp add: cscale_def)

lemma poly_Poly_add:
  fixes x :: "'f::comm_ring_1"
  assumes "length as = length bs"
  shows "poly (Poly (map2 (+) as bs)) x = poly (Poly as) x + poly (Poly bs) x"
  using assms by (induction as bs rule: list_induct2) (simp_all add: algebra_simps)

lemma poly_Poly_scale:
  fixes x :: "'f::comm_ring_1"
  shows "poly (Poly (map ((*) c) as)) x = c * poly (Poly as) x"
  by (induction as) (simp_all add: algebra_simps)

lemma shamir_eval_add:
  fixes s s' :: "'m \<Rightarrow> 'f::field"
  assumes "length cs = length ks"
  shows "shamir_eval (s + s') (cadd cs ks) x = shamir_eval s cs x + shamir_eval s' ks x"
proof (rule ext)
  fix m
  have l: "map (\<lambda>k. k m) (cadd cs ks) = map2 (+) (map (\<lambda>k. k m) cs) (map (\<lambda>k. k m) ks)"
    using assms by (induction cs ks rule: list_induct2) (simp_all add: cadd_def)
  have "poly (Poly (map2 (+) (s m # map (\<lambda>k. k m) cs) (s' m # map (\<lambda>k. k m) ks))) x
      = poly (Poly (s m # map (\<lambda>k. k m) cs)) x + poly (Poly (s' m # map (\<lambda>k. k m) ks)) x"
    by (rule poly_Poly_add) (simp add: assms)
  then show "shamir_eval (s + s') (cadd cs ks) x m = (shamir_eval s cs x + shamir_eval s' ks x) m"
    by (simp add: shamir_eval_def l)
qed

lemma shamir_eval_scale:
  fixes s c :: "'m \<Rightarrow> 'f::field"
  shows "shamir_eval (c * s) (cscale c cs) x = c * shamir_eval s cs x"
proof (rule ext)
  fix m
  have l: "map (\<lambda>k. k m) (cscale c cs) = map ((*) (c m)) (map (\<lambda>k. k m) cs)"
    by (induction cs) (simp_all add: cscale_def)
  have "poly (Poly (map ((*) (c m)) (s m # map (\<lambda>k. k m) cs))) x
      = c m * poly (Poly (s m # map (\<lambda>k. k m) cs)) x"
    by (rule poly_Poly_scale)
  then show "shamir_eval (c * s) (cscale c cs) x m = (c * shamir_eval s cs x) m"
    by (simp add: shamir_eval_def l)
qed

section \<open>A fresh coefficient list is a one-time pad\<close>

lemma set_ucoef: "set_spmf (iid d (spmf_of_set (UNIV :: 'a::finite set))) = {cs. length cs = d}"
proof -
  have "finite {cs :: 'a list. length cs = d}"
    using finite_lists_length_eq[of "UNIV :: 'a set" d] by simp
  then show ?thesis by (simp add: iid_uniform_lists)
qed

lemma cadd_pad:
  fixes ks :: "'a::{ab_group_add,finite} list"
  assumes ks: "length ks = d"
  shows "map_spmf (\<lambda>cs. cadd cs ks) (iid d (spmf_of_set UNIV)) = iid d (spmf_of_set (UNIV :: 'a set))"
proof -
  let ?A = "{cs :: 'a list. length cs = d}"
  have fin: "finite ?A" using finite_lists_length_eq[of "UNIV :: 'a set" d] by simp
  have inj: "inj_on (\<lambda>cs. cadd cs ks) ?A"
  proof (rule inj_onI)
    fix cs cs' :: "'a list"
    assume a: "cs \<in> ?A" "cs' \<in> ?A" and eq: "cadd cs ks = cadd cs' ks"
    have "cs ! i = cs' ! i" if "i < d" for i
    proof -
      have "cadd cs ks ! i = cadd cs' ks ! i" using eq by simp
      then have "cs ! i + ks ! i = cs' ! i + ks ! i" using that a ks by (simp add: cadd_def)
      then show ?thesis by simp
    qed
    then show "cs = cs'" using a by (auto intro: nth_equalityI)
  qed
  have sub: "(\<lambda>cs. cadd cs ks) ` ?A \<subseteq> ?A" using ks by auto
  have "card ((\<lambda>cs. cadd cs ks) ` ?A) = card ?A" using inj by (rule card_image)
  then have img: "(\<lambda>cs. cadd cs ks) ` ?A = ?A" using sub fin by (simp add: card_subset_eq)
  show ?thesis unfolding iid_uniform_lists using inj by (simp add: img)
qed

lemma pad_bind:
  fixes ks :: "'a::{ab_group_add,finite} list"
  assumes "length ks = d"
  shows "bind_spmf (iid d (spmf_of_set UNIV)) (\<lambda>cs. F (cadd cs ks))
       = bind_spmf (iid d (spmf_of_set (UNIV :: 'a set))) F"
proof -
  have "bind_spmf (iid d (spmf_of_set UNIV)) (\<lambda>cs. F (cadd cs ks))
      = bind_spmf (map_spmf (\<lambda>cs. cadd cs ks) (iid d (spmf_of_set UNIV))) F"
    by (simp add: bind_map_spmf o_def)
  then show ?thesis by (simp only: cadd_pad[OF assms])
qed

section \<open>A sharing is a function of its secret and d uniform shares\<close>

definition recon :: "'f::field list \<Rightarrow> nat \<Rightarrow> 'f list \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> ('m \<Rightarrow> 'f) list" where
  "recon xs d ps s us = map (shamir_eval s (THE cs. length cs = d \<and> map (shamir_eval s cs) ps = us)) xs"

text \<open>ps are any d distinct nonzero points: the adversary's points, padded to exactly d (the
  virtual set C' of the proof sketch). \<open>recon\<close> rebuilds every share from the secret and the
  shares at ps.\<close>

theorem shamir_share_simulated:
  fixes xs ps :: "'f::{field,finite} list" and s :: "'m::finite \<Rightarrow> 'f"
  assumes ps: "distinct ps" "0 \<notin> set ps" "length ps = d"
  shows "shamir_share xs d s = map_spmf (recon xs d ps s) (iid d (spmf_of_set UNIV))"
    and "\<And>cs. length cs = d \<Longrightarrow> recon xs d ps s (map (shamir_eval s cs) ps) = map (shamir_eval s cs) xs"
proof -
  have the: "(THE cs'. length cs' = d \<and> map (shamir_eval s cs') ps = map (shamir_eval s cs) ps) = cs"
    if "length cs = d" for cs :: "('m \<Rightarrow> 'f) list"
  proof (rule the_equality)
    show "length cs = d \<and> map (shamir_eval s cs) ps = map (shamir_eval s cs) ps" using that by simp
  next
    fix cs' :: "('m \<Rightarrow> 'f) list"
    assume "length cs' = d \<and> map (shamir_eval s cs') ps = map (shamir_eval s cs) ps"
    then have "map (shamir_eval s cs') ps = map (shamir_eval s cs) ps"
      "cs' \<in> {cs. length cs = d}" "cs \<in> {cs. length cs = d}" using that by simp_all
    then show "cs' = cs" by (rule inj_onD[OF shamir_eval_inj[OF ps]])
  qed
  show r: "recon xs d ps s (map (shamir_eval s cs) ps) = map (shamir_eval s cs) xs"
    if "length cs = d" for cs
    by (simp only: recon_def the[OF that])
  have "shamir_share xs d s
      = map_spmf (\<lambda>cs. recon xs d ps s (map (shamir_eval s cs) ps)) (iid d (spmf_of_set UNIV))"
    unfolding shamir_share_def by (rule map_spmf_cong[OF refl]) (simp add: r set_ucoef)
  also have "\<dots> = map_spmf (recon xs d ps s) (map_spmf (\<lambda>cs. map (shamir_eval s cs) ps) (iid d (spmf_of_set UNIV)))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = map_spmf (recon xs d ps s) (iid d (spmf_of_set UNIV))"
    by (simp only: points_uniform[OF ps])
  finally show "shamir_share xs d s = map_spmf (recon xs d ps s) (iid d (spmf_of_set UNIV))" .
qed

section \<open>The view of a pool\<close>

definition shr :: "'f::field list \<Rightarrow> ('m \<Rightarrow> 'f) \<Rightarrow> ('m \<Rightarrow> 'f) list \<Rightarrow> nat \<Rightarrow> ('m \<Rightarrow> 'f)" where
  "shr xs s cs i = shamir_eval s cs (xs ! i)"

text \<open>The view from the five sharings, given as share functions: the private shares of js,
  then vk, \<omega> and \<zeta> of all n validators.\<close>

definition pool_view :: "nat \<Rightarrow> nat list \<Rightarrow> 'r::comm_ring_1 \<Rightarrow> 'r \<Rightarrow> 'r
    \<Rightarrow> (nat \<Rightarrow> 'r) \<Rightarrow> (nat \<Rightarrow> 'r) \<Rightarrow> (nat \<Rightarrow> 'r) \<Rightarrow> (nat \<Rightarrow> 'r) \<Rightarrow> (nat \<Rightarrow> 'r)
    \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) list \<times> 'r list \<times> 'r list \<times> ('r \<times> 'r \<times> 'r) list" where
  "pool_view n js a h c0 S' S P0 P1 P3 =
    (map (\<lambda>j. (S' j, S j, P0 j, P1 j, P3 j)) js,
     map (\<lambda>i. S' i + a * S i) [0..<n],
     map (\<lambda>i. P0 i + a * P1 i + h * P3 i) [0..<n],
     map (\<lambda>i. (P0 i + S' i * c0, P1 i + S i * c0, P3 i)) [0..<n])"

text \<open>The same view computed from sharings VK, W, Z1, Z3 of the aggregates and from the
  adversary's shares us of s. The first release component is recovered by VerParity.\<close>

definition agg_view :: "nat \<Rightarrow> nat list \<Rightarrow> 'r::comm_ring_1 \<Rightarrow> 'r \<Rightarrow> 'r
    \<Rightarrow> (nat \<Rightarrow> 'r) \<Rightarrow> (nat \<Rightarrow> 'r) \<Rightarrow> (nat \<Rightarrow> 'r) \<Rightarrow> (nat \<Rightarrow> 'r) \<Rightarrow> 'r list
    \<Rightarrow> ('r \<times> 'r \<times> 'r \<times> 'r \<times> 'r) list \<times> 'r list \<times> 'r list \<times> ('r \<times> 'r \<times> 'r) list" where
  "agg_view n js a h c0 VK W Z1 Z3 us =
    (map (\<lambda>(j, u). (VK j - a * u, u, W j - a * (Z1 j - u * c0) - h * Z3 j, Z1 j - u * c0, Z3 j)) (zip js us),
     map VK [0..<n],
     map W [0..<n],
     map (\<lambda>i. (W i + VK i * c0 - a * Z1 i - h * Z3 i, Z1 i, Z3 i)) [0..<n])"

lemma zip_map_self: "map (\<lambda>(j, u). F j u) (zip js (map g js)) = map (\<lambda>j. F j (g j)) js"
  by (induction js) simp_all

lemma view_algebra:
  fixes a h c0 :: "'r::comm_ring_1"
  assumes "\<And>i. VK i = S' i + a * S i" "\<And>i. W i = P0 i + a * P1 i + h * P3 i"
    and "\<And>i. Z1 i = P1 i + c0 * S i" "\<And>i. Z3 i = P3 i"
  shows "pool_view n js a h c0 S' S P0 P1 P3 = agg_view n js a h c0 VK W Z1 Z3 (map S js)"
  unfolding pool_view_def agg_view_def zip_map_self by (simp add: assms algebra_simps)

theorem pool_view_from_aggregates:
  fixes xs :: "'f::{field,finite} list" and s' s p0 p1 p3 a h c0 :: "'m::finite \<Rightarrow> 'f"
  assumes points: "distinct xs" "0 \<notin> set xs" "length xs = n" and dn: "d < n"
    and js: "distinct js" "set js \<subseteq> {..<n}" "length js \<le> d"
  shows "do { cS \<leftarrow> iid d (spmf_of_set UNIV); c3s \<leftarrow> iid d (spmf_of_set UNIV);
              c1s \<leftarrow> iid d (spmf_of_set UNIV); c0s \<leftarrow> iid d (spmf_of_set UNIV);
              cS' \<leftarrow> iid d (spmf_of_set UNIV);
              return_spmf (pool_view n js a h c0 (shr xs s' cS') (shr xs s cS)
                             (shr xs p0 c0s) (shr xs p1 c1s) (shr xs p3 c3s)) }
       = do { us \<leftarrow> iid (length js) (spmf_of_set UNIV); k3 \<leftarrow> iid d (spmf_of_set UNIV);
              k1 \<leftarrow> iid d (spmf_of_set UNIV); kw \<leftarrow> iid d (spmf_of_set UNIV);
              kv \<leftarrow> iid d (spmf_of_set UNIV);
              return_spmf (agg_view n js a h c0 (shr xs (s' + a * s) kv)
                             (shr xs (p0 + a * p1 + h * p3) kw) (shr xs (p1 + s * c0) k1)
                             (shr xs p3 k3) us) }"
    (is "?L = ?R")
proof -
  let ?U = "iid d (spmf_of_set (UNIV :: ('m \<Rightarrow> 'f) set))"
  define G where "G = (\<lambda>kv kw k1 k3 us. agg_view n js a h c0 (shr xs (s' + a * s) kv)
      (shr xs (p0 + a * p1 + h * p3) kw) (shr xs (p1 + s * c0) k1) (shr xs p3 k3) us)"
  have stepA: "pool_view n js a h c0 (shr xs s' cS') (shr xs s cS) (shr xs p0 c0s) (shr xs p1 c1s) (shr xs p3 c3s)
      = G (cadd cS' (cscale a cS)) (cadd c0s (cadd (cscale a c1s) (cscale h c3s)))
          (cadd c1s (cscale c0 cS)) c3s (map (shr xs s cS) js)"
    if l: "length cS' = d" "length cS = d" "length c0s = d" "length c1s = d" "length c3s = d"
    for cS' cS c0s c1s c3s
    unfolding G_def
  proof (rule view_algebra)
    fix i
    show "shr xs (s' + a * s) (cadd cS' (cscale a cS)) i = shr xs s' cS' i + a * shr xs s cS i"
      by (simp add: shr_def shamir_eval_add shamir_eval_scale l)
    show "shr xs (p0 + a * p1 + h * p3) (cadd c0s (cadd (cscale a c1s) (cscale h c3s))) i
        = shr xs p0 c0s i + a * shr xs p1 c1s i + h * shr xs p3 c3s i"
      by (simp add: shr_def shamir_eval_add shamir_eval_scale l add.assoc)
    show "shr xs (p1 + s * c0) (cadd c1s (cscale c0 cS)) i = shr xs p1 c1s i + c0 * shr xs s cS i"
      by (simp add: shr_def shamir_eval_add shamir_eval_scale l mult.commute[of s c0])
    show "shr xs p3 c3s i = shr xs p3 c3s i" ..
  qed
  have padv: "?U \<bind> (\<lambda>cS'. return_spmf (G (cadd cS' ks) kw k1 k3 us)) = ?U \<bind> (\<lambda>kv. return_spmf (G kv kw k1 k3 us))"
    if "length ks = d" for ks kw k1 k3 us
    by (rule pad_bind[OF that, where F = "\<lambda>kv. return_spmf (G kv kw k1 k3 us)"])
  have padw: "?U \<bind> (\<lambda>c0s. ?U \<bind> (\<lambda>kv. return_spmf (G kv (cadd c0s ks) k1 k3 us)))
      = ?U \<bind> (\<lambda>kw. ?U \<bind> (\<lambda>kv. return_spmf (G kv kw k1 k3 us)))"
    if "length ks = d" for ks k1 k3 us
    by (rule pad_bind[OF that, where F = "\<lambda>kw. ?U \<bind> (\<lambda>kv. return_spmf (G kv kw k1 k3 us))"])
  have pad1: "?U \<bind> (\<lambda>c1s. ?U \<bind> (\<lambda>kw. ?U \<bind> (\<lambda>kv. return_spmf (G kv kw (cadd c1s ks) k3 us))))
      = ?U \<bind> (\<lambda>k1. ?U \<bind> (\<lambda>kw. ?U \<bind> (\<lambda>kv. return_spmf (G kv kw k1 k3 us))))"
    if "length ks = d" for ks k3 us
    by (rule pad_bind[OF that, where F = "\<lambda>k1. ?U \<bind> (\<lambda>kw. ?U \<bind> (\<lambda>kv. return_spmf (G kv kw k1 k3 us)))"])
  have jlt: "j < length xs" if "j \<in> set js" for j using that js(2) points(3) by auto
  have "map_spmf (\<lambda>sh. map ((!) sh) js) (shamir_share xs d s) = iid (length js) (spmf_of_set UNIV)"
    by (rule shamir_shares_uniform[OF points dn js])
  moreover have "map_spmf (\<lambda>sh. map ((!) sh) js) (shamir_share xs d s) = map_spmf (\<lambda>cS. map (shr xs s cS) js) ?U"
    unfolding shamir_share_def spmf.map_comp
    by (rule map_spmf_cong[OF refl]) (simp add: shr_def o_def jlt)
  ultimately have corr: "map_spmf (\<lambda>cS. map (shr xs s cS) js) ?U = iid (length js) (spmf_of_set UNIV)"
    by simp
  have "?L = ?U \<bind> (\<lambda>cS. ?U \<bind> (\<lambda>c3s. ?U \<bind> (\<lambda>c1s. ?U \<bind> (\<lambda>c0s. ?U \<bind> (\<lambda>cS'.
      return_spmf (G (cadd cS' (cscale a cS)) (cadd c0s (cadd (cscale a c1s) (cscale h c3s)))
        (cadd c1s (cscale c0 cS)) c3s (map (shr xs s cS) js)))))))"
    by (simp add: stepA set_ucoef cong: bind_spmf_cong_simp)
  also have "\<dots> = ?U \<bind> (\<lambda>cS. ?U \<bind> (\<lambda>c3s. ?U \<bind> (\<lambda>c1s. ?U \<bind> (\<lambda>c0s. ?U \<bind> (\<lambda>kv.
      return_spmf (G kv (cadd c0s (cadd (cscale a c1s) (cscale h c3s)))
        (cadd c1s (cscale c0 cS)) c3s (map (shr xs s cS) js)))))))"
    by (simp add: padv set_ucoef cong: bind_spmf_cong_simp)
  also have "\<dots> = ?U \<bind> (\<lambda>cS. ?U \<bind> (\<lambda>c3s. ?U \<bind> (\<lambda>c1s. ?U \<bind> (\<lambda>kw. ?U \<bind> (\<lambda>kv.
      return_spmf (G kv kw (cadd c1s (cscale c0 cS)) c3s (map (shr xs s cS) js)))))))"
    by (simp add: padw set_ucoef cong: bind_spmf_cong_simp)
  also have "\<dots> = ?U \<bind> (\<lambda>cS. ?U \<bind> (\<lambda>k3. ?U \<bind> (\<lambda>k1. ?U \<bind> (\<lambda>kw. ?U \<bind> (\<lambda>kv.
      return_spmf (G kv kw k1 k3 (map (shr xs s cS) js)))))))"
    by (simp add: pad1 set_ucoef cong: bind_spmf_cong_simp)
  also have "\<dots> = map_spmf (\<lambda>cS. map (shr xs s cS) js) ?U \<bind> (\<lambda>us. ?U \<bind> (\<lambda>k3. ?U \<bind> (\<lambda>k1.
      ?U \<bind> (\<lambda>kw. ?U \<bind> (\<lambda>kv. return_spmf (G kv kw k1 k3 us))))))"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = iid (length js) (spmf_of_set UNIV) \<bind> (\<lambda>us. ?U \<bind> (\<lambda>k3. ?U \<bind> (\<lambda>k1.
      ?U \<bind> (\<lambda>kw. ?U \<bind> (\<lambda>kv. return_spmf (G kv kw k1 k3 us))))))"
    by (simp only: corr)
  finally show ?thesis unfolding G_def .
qed

text \<open>The view depends on the five secrets only through the four aggregates.\<close>

corollary pool_view_depends_on_aggregates:
  fixes xs :: "'f::{field,finite} list" and s' s p0 p1 p3 t' t p0' p1' a h c0 :: "'m::finite \<Rightarrow> 'f"
  assumes points: "distinct xs" "0 \<notin> set xs" "length xs = n" and dn: "d < n"
    and js: "distinct js" "set js \<subseteq> {..<n}" "length js \<le> d"
    and agg: "s' + a * s = t' + a * t" "p0 + a * p1 + h * p3 = p0' + a * p1' + h * p3"
      "p1 + s * c0 = p1' + t * c0"
  shows "do { cS \<leftarrow> iid d (spmf_of_set UNIV); c3s \<leftarrow> iid d (spmf_of_set UNIV);
              c1s \<leftarrow> iid d (spmf_of_set UNIV); c0s \<leftarrow> iid d (spmf_of_set UNIV);
              cS' \<leftarrow> iid d (spmf_of_set UNIV);
              return_spmf (pool_view n js a h c0 (shr xs s' cS') (shr xs s cS)
                             (shr xs p0 c0s) (shr xs p1 c1s) (shr xs p3 c3s)) }
       = do { cS \<leftarrow> iid d (spmf_of_set UNIV); c3s \<leftarrow> iid d (spmf_of_set UNIV);
              c1s \<leftarrow> iid d (spmf_of_set UNIV); c0s \<leftarrow> iid d (spmf_of_set UNIV);
              cS' \<leftarrow> iid d (spmf_of_set UNIV);
              return_spmf (pool_view n js a h c0 (shr xs t' cS') (shr xs t cS)
                             (shr xs p0' c0s) (shr xs p1' c1s) (shr xs p3 c3s)) }"
  unfolding pool_view_from_aggregates[OF points dn js] agg ..

end
