theory TSKE_Generation
  imports TSKE_DKG Lattice_Assumptions.Lattice_Assumptions
begin

text \<open>
  Generation secrecy under Hint-MLWE. An honest dealer's public key contribution stays
  pseudorandom to a coalition of at most d receivers that has seen its whole dealing: its
  shares of every coordinate and the three published polynomials.

  The public parameters of a dealing are the slot matrix A and the projection matrix M. The
  dealer's key part is \<open>enc s e y\<close>, the field coordinates of its secret s, its error e and its
  projection mask y, and its public contribution is (A s + e, M (s, e) + y). The dealer redraws
  (M, y) until its own projection passes the norm check \<open>ok\<close>, as the code did before commit
  8d88df8 (now there is no redraw: take \<open>ok\<close> always true, \<open>Lattice_Hints.no_check_plain\<close>); \<open>H.accepted s e\<close>
  is the law of the pair it ends with (see \<open>hint_mlwe\<close>). The Hint-MLWE game on the right is the
  one with the same redraw.

  \<open>real_view\<close>: the coalition's view of that dealing. \<open>ideal_view\<close>: the simulator of
  \<open>linear_dealing\<close> run on a uniform t and the hint of the same (s, e). The theorem: telling
  the two apart is, exactly, winning the Hint-MLWE game with the reduction that runs the
  simulator.
\<close>

locale tske_generation =
  D: linear_dealing pts d base ww wval cgk cgm chal pre + H: hint_mlwe sec err proj_gen mask hint ok
  for pts :: "'f::{field,finite} list" and d :: nat
    and base :: "(('r::{comm_ring_1,finite},'k::finite) vec,'m::finite) vec \<times> 'M \<Rightarrow> ('c::finite \<Rightarrow> 'f) \<Rightarrow> ('r,'m) vec \<times> 'v"
    and ww :: "(('r,'k) vec,'m) vec \<times> 'M \<Rightarrow> ('r,'m) vec \<times> 'v \<Rightarrow> 'a::finite \<Rightarrow> ('c \<Rightarrow> 'f)"
    and wval :: "(('r,'k) vec,'m) vec \<times> 'M \<Rightarrow> ('r,'m) vec \<times> 'v \<Rightarrow> 'a \<Rightarrow> 'f"
    and cgk :: "(('r,'k) vec,'m) vec \<times> 'M \<Rightarrow> ('r,'m) vec \<times> 'v \<Rightarrow> 'a \<Rightarrow> ('c \<Rightarrow> 'f)"
    and cgm :: "(('r,'k) vec,'m) vec \<times> 'M \<Rightarrow> ('r,'m) vec \<times> 'v \<Rightarrow> 'a \<Rightarrow> ('a \<Rightarrow> 'f)"
    and chal :: "(('r,'k) vec,'m) vec \<times> 'M
      \<Rightarrow> (('r,'m) vec \<times> 'v) \<times> ('c + 'a + 'a \<Rightarrow> 'f) list \<times> ('a \<Rightarrow> 'f list) \<times> ('a \<Rightarrow> 'f list) \<Rightarrow> 'a \<Rightarrow> ('c \<Rightarrow> 'f)"
    and pre :: "(('r,'k) vec,'m) vec \<times> 'M \<Rightarrow> ('r,'m) vec \<times> 'v \<Rightarrow> ('c \<Rightarrow> 'f)"
    and sec :: "('r,'k) vec pmf" and err :: "('r,'m) vec pmf" and proj_gen :: "'M pmf" and mask :: "'y pmf"
    and hint :: "'M \<Rightarrow> ('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'y \<Rightarrow> 'v" and ok :: "'v \<Rightarrow> bool" +
  fixes enc :: "('r,'k) vec \<Rightarrow> ('r,'m) vec \<Rightarrow> 'y \<Rightarrow> ('c \<Rightarrow> 'f)"
  assumes base_enc: "base (A, M) (enc s e y) = (A *v s + e, hint M s e y)"
begin

definition real_view where
  "real_view = do {
     A \<leftarrow> spmf_of_set UNIV;
     s \<leftarrow> spmf_of_pmf sec;
     e \<leftarrow> spmf_of_pmf err;
     (M, y) \<leftarrow> H.accepted s e;
     map_spmf (Pair (A, M)) (D.deal (A, M) (enc s e y)) }"

definition ideal_view where
  "ideal_view = do {
     A \<leftarrow> spmf_of_set UNIV;
     s \<leftarrow> spmf_of_pmf sec;
     e \<leftarrow> spmf_of_pmf err;
     u \<leftarrow> spmf_of_set UNIV;
     (M, y) \<leftarrow> H.accepted s e;
     map_spmf (Pair (A, M)) (D.sim (A, M) (u, hint M s e y)) }"

text \<open>The reduction: given a Hint-MLWE instance, simulate the coalition's view and run the
  distinguisher on it.\<close>

definition view_reduction where
  "view_reduction Dst = (\<lambda>A t M v. bind_spmf (D.sim (A, M) (t, v)) (\<lambda>vw. Dst ((A, M), vw)))"

theorem generation_secrecy:
  "\<bar>spmf (bind_spmf real_view Dst) True - spmf (bind_spmf ideal_view Dst) True\<bar> = H.adv (view_reduction Dst)"
proof -
  have r: "bind_spmf real_view Dst = H.game True (view_reduction Dst)"
    by (simp add: real_view_def H.game_def view_reduction_def D.dealer_view_simulatable base_enc
        del: bind_spmf_of_pmf add:
        bind_spmf_assoc bind_map_spmf o_def bind_spmf_const weight_spmf_of_set lossless_weight_spmfD split_def)
  have i: "bind_spmf ideal_view Dst = H.game False (view_reduction Dst)"
    by (simp add: ideal_view_def H.game_def view_reduction_def bind_spmf_assoc bind_map_spmf o_def split_def
        del: bind_spmf_of_pmf)
  show ?thesis unfolding r i H.adv_def ..
qed

end

section \<open>The locale has an instance\<close>

text \<open>Over GF(3329), with one-entry vectors: secret s, error e, mask y; the slot matrix is one
  field element A and the projection is one field element M; t = A s + e and v = M (s + e) + y.
  Key coordinates: \<open>Some True\<close> for s, \<open>Some False\<close> for e, \<open>None\<close> for y.\<close>

interpretation toy_generation: tske_generation "[1 :: gf3329]" 1
  "\<lambda>(pp :: ((gf3329, unit) vec, unit) vec \<times> gf3329) (k :: bool option \<Rightarrow> gf3329).
     ((\<chi> i. fst pp $ () $ () * k (Some True) + k (Some False)) :: (gf3329, unit) vec,
      snd pp * (k (Some True) + k (Some False)) + k None)"
  "\<lambda>pp p (a :: unit) c. case c of None \<Rightarrow> 0 | Some b \<Rightarrow> if b then fst pp $ () $ () else 1"
  "\<lambda>pp p a. fst p $ ()"
  "\<lambda>pp p a c. 0" "\<lambda>pp p a b. 0" "\<lambda>pp v a c. 0"
  "\<lambda>pp p c. case c of None \<Rightarrow> snd p - snd pp * (fst p $ ()) | Some b \<Rightarrow> if b then 0 else fst p $ ()"
  "pmf_of_set UNIV" "pmf_of_set UNIV" "pmf_of_set (UNIV :: gf3329 set)" "pmf_of_set (UNIV :: gf3329 set)"
  "\<lambda>M (s :: (gf3329, unit) vec) (e :: (gf3329, unit) vec) y. M * (s $ () + e $ ()) + y"
  "\<lambda>v. v \<noteq> 0"
  "\<lambda>s e y c. case c of None \<Rightarrow> y | Some b \<Rightarrow> if b then s $ () else e $ ()"
  by unfold_locales
     (simp_all add: dot_def UNIV_option_conv UNIV_bool UNIV_unit vec_eq_iff matrix_vector_mult_def algebra_simps)

end
