theory Lattice_Rank1
  imports Lattice_Sampling
begin

text \<open>
  The games of theory \<open>Lattice_Assumptions\<close> at the small dimensions the C1 proof uses, written
  with ring elements instead of vectors:
  \<^item> \<open>hint_rlwe.game\<close> with one sample (index type \<open>unit\<close>; the secret has the two coordinates
    \<open>None\<close> and \<open>Some ()\<close>);
  \<^item> \<open>mlwe\<close> at rank one (\<open>'k = unit\<close>) with four samples (index type \<open>quad\<close>).
  Also: a uniform element shifted by a constant is uniform, and the high part of a uniform
  element together with the element is the high part followed by a uniform element of its
  fibre. The last fact is what lets a reduction that is given only the high part c0 of
  (c0, c1) = Decomp(u) (2026/021 Fig. 3) produce u.
\<close>

section \<open>Vectors with one, two and four coordinates\<close>

datatype quad = Quad0 | Quad1 | Quad2 | Quad3

lemma UNIV_quad: "UNIV = {Quad0, Quad1, Quad2, Quad3}"
  by (auto intro: quad.exhaust)

instance quad :: finite
  by standard (simp add: UNIV_quad)

lemma forall_quad: "(\<forall>i :: quad. P i) \<longleftrightarrow> P Quad0 \<and> P Quad1 \<and> P Quad2 \<and> P Quad3"
  by (metis quad.exhaust)

definition vec1 :: "'a \<Rightarrow> ('a, unit) vec" where
  "vec1 x = (\<chi> _. x)"

definition vec2 :: "'a \<Rightarrow> 'a \<Rightarrow> ('a, unit option) vec" where
  "vec2 x y = (\<chi> j. case j of None \<Rightarrow> x | Some _ \<Rightarrow> y)"

definition vec4 :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> ('a, quad) vec" where
  "vec4 x0 x1 x2 x3 = (\<chi> i. case i of Quad0 \<Rightarrow> x0 | Quad1 \<Rightarrow> x1 | Quad2 \<Rightarrow> x2 | Quad3 \<Rightarrow> x3)"

lemma vec1_nth [simp]: "vec1 x $ i = x"
  by (simp add: vec1_def)

lemma vec2_nth [simp]: "vec2 x y $ None = x" "vec2 x y $ Some j = y"
  by (simp_all add: vec2_def)

lemma vec4_nth [simp]:
  "vec4 x0 x1 x2 x3 $ Quad0 = x0" "vec4 x0 x1 x2 x3 $ Quad1 = x1"
  "vec4 x0 x1 x2 x3 $ Quad2 = x2" "vec4 x0 x1 x2 x3 $ Quad3 = x3"
  by (simp_all add: vec4_def)

lemma vec1_eq_iff: "v = vec1 x \<longleftrightarrow> v $ () = x"
  by (auto simp add: vec1_def vec_eq_iff)

lemma vec2_eq_iff: "v = vec2 x y \<longleftrightarrow> v $ None = x \<and> v $ Some () = y"
  by (auto simp add: vec2_def vec_eq_iff split: option.split)

lemma vec4_eq_iff:
  "v = vec4 x0 x1 x2 x3 \<longleftrightarrow> v $ Quad0 = x0 \<and> v $ Quad1 = x1 \<and> v $ Quad2 = x2 \<and> v $ Quad3 = x3"
  by (auto simp add: vec4_def vec_eq_iff forall_quad)

section \<open>Product laws on these vectors\<close>

lemma spmf_of_pmf_bind_spmf:
  "spmf_of_pmf (bind_pmf p f) = bind_spmf (spmf_of_pmf p) (\<lambda>x. spmf_of_pmf (f x))"
  by (simp add: spmf_of_pmf_bind)

lemma vec_law_unit:
  "map_pmf vec_lambda (Pi_pmf (UNIV :: unit set) d (\<lambda>_. p)) = map_pmf vec1 p"
proof -
  have U: "(UNIV :: unit set) = {()}" by auto
  have V: "vec_lambda (\<lambda>b :: unit. if b = () then x else d) = vec1 x" for x
    by (simp add: vec1_eq_iff)
  have "Pi_pmf {()} d (\<lambda>_. p) = map_pmf (\<lambda>a b. if b = () then a else d) p"
    by (rule Pi_pmf_singleton)
  then show ?thesis unfolding U by (simp only: pmf.map_comp o_def V)
qed

lemma vec_law_option_unit:
  "map_pmf vec_lambda (Pi_pmf (UNIV :: unit option set) d (\<lambda>_. p))
     = bind_pmf p (\<lambda>x. bind_pmf p (\<lambda>y. return_pmf (vec2 x y)))"
proof -
  have U: "(UNIV :: unit option set) = {None, Some ()}" by (auto simp add: UNIV_option_conv)
  have V: "vec_lambda (((\<lambda>_. d)(Some () := y))(None := x)) = vec2 x y" for x y
    by (simp add: vec2_eq_iff)
  have "Pi_pmf {None, Some ()} d (\<lambda>_. p)
      = bind_pmf p (\<lambda>x. bind_pmf p (\<lambda>y. return_pmf (((\<lambda>_. d)(Some () := y))(None := x))))"
    by (simp add: Pi_pmf_insert' bind_assoc_pmf bind_return_pmf)
  then show ?thesis unfolding U by (simp only: map_bind_pmf map_return_pmf V)
qed

lemma vec_law_quad:
  "map_pmf vec_lambda (Pi_pmf (UNIV :: quad set) d (\<lambda>_. p))
     = bind_pmf p (\<lambda>x0. bind_pmf p (\<lambda>x1. bind_pmf p (\<lambda>x2. bind_pmf p (\<lambda>x3. return_pmf (vec4 x0 x1 x2 x3)))))"
proof -
  have V: "vec_lambda (((((\<lambda>_. d)(Quad3 := x3))(Quad2 := x2))(Quad1 := x1))(Quad0 := x0)) = vec4 x0 x1 x2 x3"
    for x0 x1 x2 x3
    by (simp add: vec4_eq_iff)
  have "Pi_pmf {Quad0, Quad1, Quad2, Quad3} d (\<lambda>_. p)
      = bind_pmf p (\<lambda>x0. bind_pmf p (\<lambda>x1. bind_pmf p (\<lambda>x2. bind_pmf p (\<lambda>x3.
          return_pmf (((((\<lambda>_. d)(Quad3 := x3))(Quad2 := x2))(Quad1 := x1))(Quad0 := x0))))))"
    by (simp add: Pi_pmf_insert' bind_assoc_pmf bind_return_pmf)
  then show ?thesis unfolding UNIV_quad by (simp only: map_bind_pmf map_return_pmf V)
qed

text \<open>The uniform law on vectors is the product of uniform laws.\<close>

lemma pmf_of_set_vec:
  "pmf_of_set (UNIV :: ('a::finite, 'n::finite) vec set)
     = map_pmf vec_lambda (Pi_pmf UNIV d (\<lambda>_. pmf_of_set UNIV))"
proof -
  have P: "PiE_dflt (UNIV :: 'n set) d (\<lambda>_. (UNIV :: 'a set)) = UNIV"
    by (auto simp add: PiE_dflt_def)
  have "Pi_pmf (UNIV :: 'n set) d (\<lambda>_. pmf_of_set (UNIV :: 'a set)) = pmf_of_set (PiE_dflt UNIV d (\<lambda>_. UNIV))"
    by (rule Pi_pmf_of_set) simp_all
  then have "map_pmf vec_lambda (Pi_pmf (UNIV :: 'n set) d (\<lambda>_. pmf_of_set (UNIV :: 'a set)))
      = map_pmf vec_lambda (pmf_of_set (UNIV :: ('n \<Rightarrow> 'a) set))"
    by (simp only: P)
  also have "\<dots> = pmf_of_set (range (vec_lambda :: ('n \<Rightarrow> 'a) \<Rightarrow> ('a, 'n) vec))"
    by (rule map_pmf_of_set_inj) (auto simp add: inj_on_def)
  also have "range (vec_lambda :: ('n \<Rightarrow> 'a) \<Rightarrow> ('a, 'n) vec) = UNIV"
    by (rule surjI[where f = vec_nth]) simp
  finally show ?thesis by (rule sym)
qed

lemma uniform_spmf_pmf: "spmf_of_set (UNIV :: 'a::finite set) = spmf_of_pmf (pmf_of_set UNIV)"
  by simp

section \<open>Binding a vector is binding its coordinates\<close>

lemma bind_vecs_unit:
  "bind_spmf (spmf_of_pmf (map_pmf vec_lambda (Pi_pmf (UNIV :: unit set) d (\<lambda>_. p)))) F
     = bind_spmf (spmf_of_pmf p) (\<lambda>x. F (vec1 x))"
proof -
  have "spmf_of_pmf (map_pmf vec_lambda (Pi_pmf (UNIV :: unit set) d (\<lambda>_. p))) = map_spmf vec1 (spmf_of_pmf p)"
    by (simp only: vec_law_unit map_spmf_of_pmf)
  then show ?thesis by (simp only: bind_map_spmf o_def)
qed

lemma bind_vecs_option_unit:
  "bind_spmf (spmf_of_pmf (map_pmf vec_lambda (Pi_pmf (UNIV :: unit option set) d (\<lambda>_. p)))) F
     = bind_spmf (spmf_of_pmf p) (\<lambda>x. bind_spmf (spmf_of_pmf p) (\<lambda>y. F (vec2 x y)))"
  by (simp only: vec_law_option_unit spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf bind_spmf_assoc return_bind_spmf)

lemma bind_vecs_quad:
  "bind_spmf (spmf_of_pmf (map_pmf vec_lambda (Pi_pmf (UNIV :: quad set) d (\<lambda>_. p)))) F
     = bind_spmf (spmf_of_pmf p) (\<lambda>x0. bind_spmf (spmf_of_pmf p) (\<lambda>x1. bind_spmf (spmf_of_pmf p) (\<lambda>x2.
         bind_spmf (spmf_of_pmf p) (\<lambda>x3. F (vec4 x0 x1 x2 x3)))))"
  by (simp only: vec_law_quad spmf_of_pmf_bind_spmf spmf_of_pmf_return_pmf bind_spmf_assoc return_bind_spmf)

lemma bind_uniform_vec1:
  "bind_spmf (spmf_of_set (UNIV :: ('a::finite, unit) vec set)) F
     = bind_spmf (spmf_of_set UNIV) (\<lambda>x. F (vec1 x))"
proof -
  have "spmf_of_set (UNIV :: ('a, unit) vec set)
      = spmf_of_pmf (map_pmf vec_lambda (Pi_pmf (UNIV :: unit set) undefined (\<lambda>_. pmf_of_set (UNIV :: 'a set))))"
    by (simp only: uniform_spmf_pmf[where 'a = "('a, unit) vec"] pmf_of_set_vec[where d = undefined])
  then show ?thesis by (simp only: bind_vecs_unit uniform_spmf_pmf[where 'a = 'a])
qed

lemma bind_uniform_vec4:
  "bind_spmf (spmf_of_set (UNIV :: ('a::finite, quad) vec set)) F
     = bind_spmf (spmf_of_set UNIV) (\<lambda>x0. bind_spmf (spmf_of_set UNIV) (\<lambda>x1. bind_spmf (spmf_of_set UNIV) (\<lambda>x2.
         bind_spmf (spmf_of_set UNIV) (\<lambda>x3. F (vec4 x0 x1 x2 x3)))))"
proof -
  have "spmf_of_set (UNIV :: ('a, quad) vec set)
      = spmf_of_pmf (map_pmf vec_lambda (Pi_pmf (UNIV :: quad set) undefined (\<lambda>_. pmf_of_set (UNIV :: 'a set))))"
    by (simp only: uniform_spmf_pmf[where 'a = "('a, quad) vec"] pmf_of_set_vec[where d = undefined])
  then show ?thesis by (simp only: bind_vecs_quad uniform_spmf_pmf[where 'a = 'a])
qed

section \<open>Uniform elements: a shift, and the fibres of a function\<close>

lemma uniform_plus:
  fixes c :: "'a::{ab_group_add,finite}"
  shows "bind_spmf (spmf_of_set UNIV) (\<lambda>u. F (u + c)) = bind_spmf (spmf_of_set UNIV) F"
proof -
  have "bind_spmf (spmf_of_set UNIV) (\<lambda>u. F (u + c)) = bind_spmf (spmf_of_set UNIV) (\<lambda>u. F (0 - u + c))"
    by (rule uniform_shift[where c = 0])
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>u. F (c - u))" by (simp add: algebra_simps)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) F" by (rule uniform_shift[symmetric])
  finally show ?thesis .
qed

text \<open>A uniform element, then a uniform element with the same image under f: uniform.\<close>

lemma uniform_class:
  fixes f :: "'a::finite \<Rightarrow> 'b"
  shows "bind_pmf (pmf_of_set UNIV) (\<lambda>u0. pmf_of_set {u. f u = f u0}) = pmf_of_set (UNIV :: 'a set)"
proof (rule pmf_eqI)
  fix x :: 'a
  let ?S = "\<lambda>u0. {u. f u = f u0}"
  have ne: "?S u0 \<noteq> {}" for u0 by auto
  have cpos: "0 < card (?S x)" using ne[of x] by (simp add: card_gt_0_iff)
  have tm: "pmf (pmf_of_set (?S u0)) x = (if f u0 = f x then 1 / real (card (?S x)) else 0)" for u0
  proof (cases "f u0 = f x")
    case True
    then have "?S u0 = ?S x" by auto
    then show ?thesis using True ne[of x] by (simp add: pmf_of_set)
  next
    case False
    then show ?thesis using ne[of u0] by (auto simp add: pmf_of_set)
  qed
  have "pmf (bind_pmf (pmf_of_set UNIV) (\<lambda>u0. pmf_of_set (?S u0))) x
      = (\<Sum>u0\<in>UNIV. pmf (pmf_of_set (?S u0)) x) / real (card (UNIV :: 'a set))"
    by (rule pmf_bind_pmf_of_set) simp_all
  also have "(\<Sum>u0\<in>UNIV. pmf (pmf_of_set (?S u0)) x) = (\<Sum>u0\<in>UNIV. if f u0 = f x then 1 / real (card (?S x)) else 0)"
    by (simp only: tm)
  also have "\<dots> = real (card (?S x)) * (1 / real (card (?S x)))"
    by (simp add: sum.If_cases)
  also have "\<dots> = 1" using cpos by auto
  finally show "pmf (bind_pmf (pmf_of_set UNIV) (\<lambda>u0. pmf_of_set (?S u0))) x = pmf (pmf_of_set UNIV) x"
    by (simp add: pmf_of_set)
qed

text \<open>The pair (f u, u) for a uniform u has the law of (c, u') with c of the law of f u and u'
  uniform in the fibre of c.\<close>

lemma uniform_fibre:
  fixes f :: "'a::finite \<Rightarrow> 'b"
  shows "bind_spmf (spmf_of_pmf (map_pmf f (pmf_of_set UNIV))) (\<lambda>c. bind_spmf (spmf_of_set {u. f u = c}) (\<lambda>u. F c u))
     = bind_spmf (spmf_of_set UNIV) (\<lambda>u. F (f u) u)"
proof -
  let ?U = "spmf_of_set (UNIV :: 'a set)"
  have fib: "spmf_of_set {u. f u = f u0} = spmf_of_pmf (pmf_of_set {u. f u = f u0})" for u0
  proof -
    have "{u. f u = f u0} \<noteq> {}" by auto
    then show ?thesis by simp
  qed
  have cls: "bind_spmf ?U (\<lambda>u0. spmf_of_set {u. f u = f u0}) = ?U"
  proof -
    have "bind_spmf ?U (\<lambda>u0. spmf_of_set {u. f u = f u0})
        = spmf_of_pmf (bind_pmf (pmf_of_set UNIV) (\<lambda>u0. pmf_of_set {u. f u = f u0}))"
      by (simp only: fib uniform_spmf_pmf spmf_of_pmf_bind_spmf)
    then show ?thesis by (simp only: uniform_class uniform_spmf_pmf)
  qed
  have "bind_spmf (spmf_of_pmf (map_pmf f (pmf_of_set UNIV))) (\<lambda>c. bind_spmf (spmf_of_set {u. f u = c}) (\<lambda>u. F c u))
      = bind_spmf (map_spmf f ?U) (\<lambda>c. bind_spmf (spmf_of_set {u. f u = c}) (\<lambda>u. F c u))"
    by (simp only: uniform_spmf_pmf map_spmf_of_pmf)
  also have "\<dots> = bind_spmf ?U (\<lambda>u0. bind_spmf (spmf_of_set {u. f u = f u0}) (\<lambda>u. F (f u0) u))"
    by (simp only: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf ?U (\<lambda>u0. bind_spmf (spmf_of_set {u. f u = f u0}) (\<lambda>u. F (f u) u))"
    by (intro bind_spmf_cong refl) simp
  also have "\<dots> = bind_spmf (bind_spmf ?U (\<lambda>u0. spmf_of_set {u. f u = f u0})) (\<lambda>u. F (f u) u)"
    by (simp only: bind_spmf_assoc)
  also have "\<dots> = bind_spmf ?U (\<lambda>u. F (f u) u)" by (simp only: cls)
  finally show ?thesis .
qed

section \<open>Hint-RLWE with one sample\<close>

context hint_rlwe
begin

text \<open>One hint: the challenge c, and c s + y1, c s' + y0 for the secret (s, s').\<close>

definition hint1 :: "'r \<Rightarrow> 'r \<Rightarrow> ('r \<times> ('r, unit option) vec) pmf" where
  "hint1 s s' = bind_pmf \<C> (\<lambda>c. bind_pmf D_1 (\<lambda>y1. bind_pmf D_1 (\<lambda>y0.
     return_pmf (c, vec2 (c * s + y1) (c * s' + y0)))))"

lemma hints_unit: "hints (vec2 s s') = spmf_of_pmf (replicate_pmf Q (hint1 s s'))"
proof -
  have V: "(\<chi> j. c * vec2 s s' $ j) + vec2 y1 y0 = vec2 (c * s + y1) (c * s' + y0)" for c y1 y0
    by (simp add: vec2_eq_iff)
  have "bind_pmf \<C> (\<lambda>c. bind_pmf (map_pmf vec_lambda (Pi_pmf (UNIV :: unit option set) 0 (\<lambda>_. D_1)))
          (\<lambda>y. return_pmf (c, (\<chi> j. c * vec2 s s' $ j) + y))) = hint1 s s'"
    unfolding hint1_def
    by (simp only: vec_law_option_unit bind_assoc_pmf bind_return_pmf V)
  then show ?thesis by (simp only: hints_def)
qed

text \<open>The game of \<open>Lattice_Assumptions\<close> for one sample: (a, a s + s') against (a, u), with Q
  hints on (s, s') in both worlds.\<close>

lemma game_unit:
  fixes \<A> :: "('r, unit) vec \<Rightarrow> ('r, unit) vec \<Rightarrow> ('r \<times> ('r, unit option) vec) list \<Rightarrow> bool spmf"
  shows "game b \<A> =
     bind_spmf (spmf_of_set UNIV) (\<lambda>a. bind_spmf (spmf_of_pmf D_s) (\<lambda>s. bind_spmf (spmf_of_pmf D_s) (\<lambda>s'.
     bind_spmf (spmf_of_set UNIV) (\<lambda>u. bind_spmf (spmf_of_pmf (replicate_pmf Q (hint1 s s'))) (\<lambda>hs.
       \<A> (vec1 a) (vec1 (if b then a * s + s' else u)) hs)))))"
proof -
  have V: "(if b then (\<chi> j. vec1 a $ j * vec2 s s' $ None + vec2 s s' $ Some j) else vec1 u)
      = vec1 (if b then a * s + s' else u)" for a s s' u :: 'r
    by (simp add: vec1_eq_iff)
  show ?thesis
    unfolding game_def
    by (simp only: bind_uniform_vec1 bind_vecs_option_unit hints_unit V)
qed

end

section \<open>Module-LWE at rank one with four samples\<close>

context mlwe
begin

lemma real_game_quad:
  fixes \<A> :: "(('r, unit) vec, quad) vec \<Rightarrow> ('r, quad) vec \<Rightarrow> bool spmf"
  shows "real_game \<A> =
     bind_spmf (spmf_of_set UNIV) (\<lambda>a0. bind_spmf (spmf_of_set UNIV) (\<lambda>a1.
     bind_spmf (spmf_of_set UNIV) (\<lambda>a2. bind_spmf (spmf_of_set UNIV) (\<lambda>a3.
     bind_spmf (spmf_of_pmf chi) (\<lambda>r.
     bind_spmf (spmf_of_pmf chi) (\<lambda>e0. bind_spmf (spmf_of_pmf chi) (\<lambda>e1.
     bind_spmf (spmf_of_pmf chi) (\<lambda>e2. bind_spmf (spmf_of_pmf chi) (\<lambda>e3.
       \<A> (vec4 (vec1 a0) (vec1 a1) (vec1 a2) (vec1 a3))
          (vec4 (a0 * r + e0) (a1 * r + e1) (a2 * r + e2) (a3 * r + e3)))))))))))"
proof -
  have V: "vec4 (vec1 a0) (vec1 a1) (vec1 a2) (vec1 a3) *v vec1 r + vec4 e0 e1 e2 e3
      = vec4 (a0 * r + e0) (a1 * r + e1) (a2 * r + e2) (a3 * r + e3)" for a0 a1 a2 a3 r e0 e1 e2 e3 :: 'r
    by (simp add: vec4_eq_iff matrix_vector_mult_def)
  show ?thesis
    unfolding real_game_def
    by (simp only: bind_uniform_vec4 bind_uniform_vec1 bind_vecs_unit bind_vecs_quad V)
qed

lemma rand_game_quad:
  fixes \<A> :: "(('r, unit) vec, quad) vec \<Rightarrow> ('r, quad) vec \<Rightarrow> bool spmf"
  shows "rand_game \<A> =
     bind_spmf (spmf_of_set UNIV) (\<lambda>a0. bind_spmf (spmf_of_set UNIV) (\<lambda>a1.
     bind_spmf (spmf_of_set UNIV) (\<lambda>a2. bind_spmf (spmf_of_set UNIV) (\<lambda>a3.
     bind_spmf (spmf_of_set UNIV) (\<lambda>u0. bind_spmf (spmf_of_set UNIV) (\<lambda>u1.
     bind_spmf (spmf_of_set UNIV) (\<lambda>u2. bind_spmf (spmf_of_set UNIV) (\<lambda>u3.
       \<A> (vec4 (vec1 a0) (vec1 a1) (vec1 a2) (vec1 a3)) (vec4 u0 u1 u2 u3)))))))))"
  unfolding rand_game_def
  by (simp only: bind_uniform_vec4 bind_uniform_vec1)

end

end
