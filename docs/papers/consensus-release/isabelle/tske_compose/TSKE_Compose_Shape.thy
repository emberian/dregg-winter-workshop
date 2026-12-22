theory TSKE_Compose_Shape
  imports TSKE_Compose_2f
begin

text \<open>
  An instance with the shape of the protocol, one coordinate for each part. The dealer's vector
  is (s, e, y, mu): secret, error, projection mask, release mask. The public parameters are
  (a, r1, r2, rho): the slot matrix, the projection matrix, the release challenge. The public
  image is
    t = a s + e,   v = r1 s + r2 e + y,   h = rho s + mu,
  and a seat keeps its share of s. The pair (kept part, public image) is a bijection of the
  vector, so the whole row of a seat is a function of the share it keeps and of the opening.
  Four seats, f = 1, degree 2 = 2f, seat 0 curious.
\<close>

datatype coord = Cs | Ce | Cy | Cmu
datatype image = It | Iv | Ih

instantiation coord :: finite
begin
instance
proof
  have u: "(UNIV :: coord set) = {Cs, Ce, Cy, Cmu}" by (auto intro: coord.exhaust)
  show "finite (UNIV :: coord set)" unfolding u by (rule finite.intros)+
qed
end

instantiation image :: finite
begin
instance
proof
  have u: "(UNIV :: image set) = {It, Iv, Ih}" by (auto intro: image.exhaust)
  show "finite (UNIV :: image set)" unfolding u by (rule finite.intros)+
qed
end

type_synonym shape_pub = "gf3329 \<times> gf3329 \<times> gf3329 \<times> gf3329"

definition shape_Ls :: "(coord \<Rightarrow> gf3329) \<Rightarrow> (unit \<Rightarrow> gf3329)" where
  "shape_Ls k = (\<lambda>_. k Cs)"

definition shape_LT :: "shape_pub \<Rightarrow> (coord \<Rightarrow> gf3329) \<Rightarrow> (image \<Rightarrow> gf3329)" where
  "shape_LT \<pi> k = (case \<pi> of (a, r1, r2, rho) \<Rightarrow>
     (\<lambda>u. case u of It \<Rightarrow> a * k Cs + k Ce | Iv \<Rightarrow> r1 * k Cs + r2 * k Ce + k Cy | Ih \<Rightarrow> rho * k Cs + k Cmu))"

definition shape_inv :: "shape_pub \<Rightarrow> (unit \<Rightarrow> gf3329) \<times> (image \<Rightarrow> gf3329) \<Rightarrow> (coord \<Rightarrow> gf3329)" where
  "shape_inv \<pi> st = (case \<pi> of (a, r1, r2, rho) \<Rightarrow>
     (\<lambda>c. case c of Cs \<Rightarrow> fst st ()
        | Ce \<Rightarrow> snd st It - a * fst st ()
        | Cy \<Rightarrow> snd st Iv - r1 * fst st () - r2 * (snd st It - a * fst st ())
        | Cmu \<Rightarrow> snd st Ih - rho * fst st ()))"

lemma shape_lin: "vlinear shape_Ls" "vlinear (shape_LT \<pi>)"
proof -
  show "vlinear shape_Ls" by (simp add: vlinear_def shape_Ls_def)
  obtain a r1 r2 rho where \<pi>: "\<pi> = (a, r1, r2, rho)" by (cases \<pi>) auto
  show "vlinear (shape_LT \<pi>)"
    unfolding vlinear_def shape_LT_def \<pi>
    by (auto simp add: fun_eq_iff algebra_simps split: image.split)
qed

lemma shape_right: "(shape_Ls (shape_inv \<pi> st), shape_LT \<pi> (shape_inv \<pi> st)) = st"
proof -
  obtain a r1 r2 rho where \<pi>: "\<pi> = (a, r1, r2, rho)" by (cases \<pi>) auto
  have 1: "shape_Ls (shape_inv \<pi> st) = fst st"
    by (rule ext) (simp add: shape_Ls_def shape_inv_def \<pi>)
  have 2: "shape_LT \<pi> (shape_inv \<pi> st) = snd st"
    by (rule ext) (simp add: shape_LT_def shape_inv_def \<pi> split: image.split)
  show ?thesis by (simp add: 1 2)
qed

lemma shape_left: "shape_inv \<pi> (shape_Ls k, shape_LT \<pi> k) = k"
proof -
  obtain a r1 r2 rho where \<pi>: "\<pi> = (a, r1, r2, rho)" by (cases \<pi>) auto
  show ?thesis
    by (rule ext) (simp add: shape_Ls_def shape_LT_def shape_inv_def \<pi> split: coord.split)
qed

lemma shape_surj: "surj (\<lambda>k. (shape_Ls k, shape_LT \<pi> k))"
  by (rule surjI[where f="shape_inv \<pi>"]) (rule shape_right)

lemma shape_inj: "inj (\<lambda>k. (shape_Ls k, shape_LT \<pi> k))"
  by (rule inj_on_inverseI[where g="shape_inv \<pi>"]) (rule shape_left)

interpretation shape_tske: tske_curious "spmf_of_set (UNIV :: shape_pub set)" "spmf_of_set (UNIV :: (coord \<Rightarrow> gf3329) set)"
  "\<lambda>(\<pi> :: shape_pub) (t :: image \<Rightarrow> gf3329). (\<pi>, t)" fst snd
  shape_Ls shape_LT
  "\<lambda>ek. toy_encaps (snd ek It)" "\<lambda>ek. toy_decaps (snd ek It)" "spmf_of_set UNIV" 1 "gf_points 4" "[False, True]" 1 "{0}"
proof
  show "vlinear shape_Ls" by (rule shape_lin(1))
  show "vlinear (shape_LT \<pi>)" for \<pi> by (rule shape_lin(2))
  show "surj (\<lambda>v. (shape_Ls v, shape_LT \<pi> v))" for \<pi> by (rule shape_surj)
qed (use gf_points[of 4] in \<open>auto\<close>)

text \<open>For this instance: the row a seat holds from the dealer is determined by the share it
  keeps and the opening.\<close>

lemma shape_row_from_kept_share:
  "j < 4 \<Longrightarrow> shape_tske.xsh r j = shape_inv \<pi> (shape_tske.tssh \<pi> r j, shape_tske.topn \<pi> r ! j)"
  unfolding shape_tske.tssh_def shape_tske.topn_def shape_tske.ttsh_def by (simp add: shape_left)

end
