theory Round_Joint_Step
  imports Round_Joint Round_Layer
begin

text \<open>
  The layer step of theory \<open>Round_Joint\<close>, part 1: what holds in the joint game alone.

  Fix a dealer \<open>i0\<close> and a round \<open>r0\<close>. Two hybrid games that differ only in the payload of that
  dealer's layer of that round for \<open>vs\<close> are the same program until the dealer sends that layer
  (\<open>until_snt\<close>), so the difference of their winning probabilities is the difference on the
  runs in which the layer is sent (\<open>step_snt\<close>). A run that wins after the layer was sent never
  passes through a state from which the one-layer reduction of the next theory cannot go on
  (\<open>final_not_GU\<close>): the round's known seats reach the threshold, the dealer is corrupted before
  it sent the layer, or the dealer precommitted another value in the round.
\<close>

section \<open>Independent draws that are drawn again\<close>

lemma iid_mapl: "map_spmf (map g) (iid k q) = iid k (map_spmf g q)"
proof (induction k)
  case 0 show ?case by simp
next
  case (Suc k)
  have "map_spmf (map g) (iid (Suc k) q)
      = q \<bind> (\<lambda>x. map_spmf (map g) (iid k q) \<bind> (\<lambda>ys. return_spmf (g x # ys)))"
    by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  also have "\<dots> = iid (Suc k) (map_spmf g q)"
    unfolding Suc.IH by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc)
  finally show ?case .
qed

lemma set_iid_nth: "xs \<in> set_spmf (iid k p) \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<in> set_spmf p"
  by (induction k arbitrary: xs) auto

text \<open>Entry i of k independent draws is replaced by a function of itself and a fresh draw. If
  that keeps the distribution of one entry, it keeps the distribution of the list.\<close>

lemma iid_update_gen:
  assumes "i < k" and re: "bind_spmf q (\<lambda>x. bind_spmf q' (\<lambda>y. return_spmf (u x y))) = q"
  shows "bind_spmf (iid k q) (\<lambda>xs. bind_spmf q' (\<lambda>y. return_spmf (xs[i := u (xs ! i) y]))) = iid k q"
  using assms(1)
proof (induction k arbitrary: i)
  case 0 then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases i)
    case 0
    have "bind_spmf (iid (Suc k) q) (\<lambda>xs. bind_spmf q' (\<lambda>y. return_spmf (xs[i := u (xs ! i) y])))
        = bind_spmf q (\<lambda>x. bind_spmf (iid k q) (\<lambda>xs. bind_spmf q' (\<lambda>y. return_spmf (u x y # xs))))"
      using 0 by (simp add: bind_spmf_assoc)
    also have "\<dots> = bind_spmf q (\<lambda>x. bind_spmf q' (\<lambda>y. bind_spmf (iid k q) (\<lambda>xs. return_spmf (u x y # xs))))"
      by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
    also have "\<dots> = bind_spmf (bind_spmf q (\<lambda>x. bind_spmf q' (\<lambda>y. return_spmf (u x y))))
          (\<lambda>z. bind_spmf (iid k q) (\<lambda>xs. return_spmf (z # xs)))"
      by (simp add: bind_spmf_assoc)
    also have "\<dots> = iid (Suc k) q" by (simp only: re iid.simps)
    finally show ?thesis .
  next
    case (Suc i')
    with Suc.prems have i': "i' < k" by simp
    have "bind_spmf (iid (Suc k) q) (\<lambda>xs. bind_spmf q' (\<lambda>y. return_spmf (xs[i := u (xs ! i) y])))
        = bind_spmf q (\<lambda>z. bind_spmf (bind_spmf (iid k q) (\<lambda>xs. bind_spmf q' (\<lambda>y. return_spmf (xs[i' := u (xs ! i') y]))))
            (\<lambda>xs. return_spmf (z # xs)))"
      using Suc by (simp add: bind_spmf_assoc)
    also have "\<dots> = iid (Suc k) q"
      using Suc.IH[OF i'] by simp
    finally show ?thesis .
  qed
qed

lemma iid_update_bind:
  assumes "i < k" and re: "bind_spmf q (\<lambda>x. bind_spmf q' (\<lambda>y. return_spmf (u x y))) = q"
  shows "bind_spmf (iid k q) (\<lambda>xs. bind_spmf q' (\<lambda>y. H (xs[i := u (xs ! i) y]))) = bind_spmf (iid k q) H"
proof -
  have "bind_spmf (iid k q) (\<lambda>xs. bind_spmf q' (\<lambda>y. H (xs[i := u (xs ! i) y])))
      = bind_spmf (bind_spmf (iid k q) (\<lambda>xs. bind_spmf q' (\<lambda>y. return_spmf (xs[i := u (xs ! i) y])))) H"
    by (simp add: bind_spmf_assoc)
  then show ?thesis by (simp only: iid_update_gen[OF assms])
qed

lemma pull3:
  "bind_spmf p1 (\<lambda>a. bind_spmf p2 (\<lambda>b. bind_spmf p3 (\<lambda>c. bind_spmf q (\<lambda>x. F a b c x))))
   = bind_spmf q (\<lambda>x. bind_spmf p1 (\<lambda>a. bind_spmf p2 (\<lambda>b. bind_spmf p3 (\<lambda>c. F a b c x))))"
proof -
  have 3: "bind_spmf p3 (\<lambda>e. bind_spmf q (\<lambda>x. G e x)) = bind_spmf q (\<lambda>x. bind_spmf p3 (\<lambda>e. G e x))" for G :: "_ \<Rightarrow> _ \<Rightarrow> 'z spmf"
    by (rule bind_commute_spmf)
  have 2: "bind_spmf p2 (\<lambda>e. bind_spmf q (\<lambda>x. G e x)) = bind_spmf q (\<lambda>x. bind_spmf p2 (\<lambda>e. G e x))" for G :: "_ \<Rightarrow> _ \<Rightarrow> 'z spmf"
    by (rule bind_commute_spmf)
  have 1: "bind_spmf p1 (\<lambda>e. bind_spmf q (\<lambda>x. G e x)) = bind_spmf q (\<lambda>x. bind_spmf p1 (\<lambda>e. G e x))" for G :: "_ \<Rightarrow> _ \<Rightarrow> 'z spmf"
    by (rule bind_commute_spmf)
  show ?thesis by (subst 3, subst 2, subst 1) (rule refl)
qed

text \<open>The same with three other draws between the list and the fresh draw.\<close>

lemma iid_update_bind3:
  assumes "i < k" and re: "bind_spmf q (\<lambda>x. bind_spmf q' (\<lambda>y. return_spmf (u x y))) = q"
  shows "bind_spmf (iid k q) (\<lambda>xs. bind_spmf p1 (\<lambda>a. bind_spmf p2 (\<lambda>b. bind_spmf p3 (\<lambda>c. bind_spmf q' (\<lambda>y. H a b c (xs[i := u (xs ! i) y]))))))
       = bind_spmf (iid k q) (\<lambda>xs. bind_spmf p1 (\<lambda>a. bind_spmf p2 (\<lambda>b. bind_spmf p3 (\<lambda>c. H a b c xs))))"
proof -
  have "bind_spmf (iid k q) (\<lambda>xs. bind_spmf p1 (\<lambda>a. bind_spmf p2 (\<lambda>b. bind_spmf p3 (\<lambda>c. bind_spmf q' (\<lambda>y. H a b c (xs[i := u (xs ! i) y]))))))
      = bind_spmf (iid k q) (\<lambda>xs. bind_spmf q' (\<lambda>y. bind_spmf p1 (\<lambda>a. bind_spmf p2 (\<lambda>b. bind_spmf p3 (\<lambda>c. H a b c (xs[i := u (xs ! i) y]))))))"
    by (rule bind_spmf_cong[OF refl]) (rule pull3)
  also have "\<dots> = bind_spmf (iid k q) (\<lambda>xs. bind_spmf p1 (\<lambda>a. bind_spmf p2 (\<lambda>b. bind_spmf p3 (\<lambda>c. H a b c xs))))"
    by (rule iid_update_bind[OF assms, where H = "\<lambda>xs. bind_spmf p1 (\<lambda>a. bind_spmf p2 (\<lambda>b. bind_spmf p3 (\<lambda>c. H a b c xs)))"])
  finally show ?thesis .
qed

text \<open>A list that takes some positions from a fresh list of uniform draws.\<close>

definition pick :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "pick P m new old = map (\<lambda>j. if P j then new ! j else old ! j) [0..<m]"

lemma length_pick [simp]: "length (pick P m new old) = m" by (simp add: pick_def)

lemma pick_nth: "j < m \<Longrightarrow> pick P m new old ! j = (if P j then new ! j else old ! j)"
  by (simp add: pick_def)

lemma iid_pick:
  fixes F :: "'a::finite list \<Rightarrow> 'r spmf"
  shows "bind_spmf (iid m (spmf_of_set UNIV)) (\<lambda>old. bind_spmf (iid m (spmf_of_set UNIV)) (\<lambda>new. F (pick P m new old)))
       = bind_spmf (iid m (spmf_of_set UNIV)) F"
proof -
  let ?A = "{xs :: 'a list. length xs = m} \<times> {xs :: 'a list. length xs = m}"
  let ?D = "pair_spmf (iid m (spmf_of_set UNIV)) (iid m (spmf_of_set UNIV)) :: ('a list \<times> 'a list) spmf"
  let ?h = "\<lambda>(old :: 'a list, new :: 'a list). (pick P m new old, pick P m old new)"
  have fin: "finite ?A" by (intro finite_SigmaI finite_len)
  have D: "?D = spmf_of_set ?A" by (simp add: iid_uniform_lists pair_spmf_of_set[OF finite_len finite_len])
  have inv: "map_spmf ?h (spmf_of_set ?A) = spmf_of_set ?A"
  proof (rule uniform_invol[OF fin])
    fix z assume "z \<in> ?A"
    then obtain old new where z: "z = (old, new)" "length old = m" "length new = m" by auto
    show "?h z \<in> ?A" by (simp add: z)
    have 1: "pick P m (pick P m old new) (pick P m new old) = old"
      by (rule nth_equalityI) (simp_all add: pick_nth z)
    have 2: "pick P m (pick P m new old) (pick P m old new) = new"
      by (rule nth_equalityI) (simp_all add: pick_nth z)
    show "?h (?h z) = z" by (simp add: z 1 2)
  qed
  have "bind_spmf (iid m (spmf_of_set UNIV)) (\<lambda>old. bind_spmf (iid m (spmf_of_set UNIV)) (\<lambda>new. F (pick P m new old)))
      = bind_spmf (map_spmf ?h ?D) (\<lambda>(a, b). F a)"
    by (simp add: pair_spmf_alt_def bind_map_spmf o_def bind_spmf_assoc)
  also have "\<dots> = bind_spmf ?D (\<lambda>(a, b). F a)" by (simp only: D inv)
  also have "\<dots> = bind_spmf (iid m (spmf_of_set UNIV)) F"
    by (simp add: pair_spmf_alt_def bind_spmf_assoc bind_spmf_const lossless_weight_spmfD)
  finally show ?thesis .
qed

text \<open>A uniform function into pairs, composed with the first projection, is a uniform
  function.\<close>

lemma fst_fun_uniform:
  "map_spmf (\<lambda>F :: 'x::finite \<Rightarrow> 'a::finite \<times> 'b::finite. fst \<circ> F) (spmf_of_set UNIV) = spmf_of_set UNIV"
proof -
  let ?h = "\<lambda>F :: 'x \<Rightarrow> 'a \<times> 'b. (fst \<circ> F, snd \<circ> F)"
  have inj: "inj ?h"
  proof (rule injI)
    fix F G :: "'x \<Rightarrow> 'a \<times> 'b" assume "?h F = ?h G"
    then have "fst (F x) = fst (G x)" "snd (F x) = snd (G x)" for x by (simp_all add: fun_eq_iff)
    then show "F = G" by (simp add: fun_eq_iff prod_eq_iff)
  qed
  have surj: "range ?h = UNIV"
  proof (rule surjI[where f = "\<lambda>p x. (fst p x, snd p x)"])
    fix p :: "('x \<Rightarrow> 'a) \<times> ('x \<Rightarrow> 'b)"
    show "?h (\<lambda>x. (fst p x, snd p x)) = p" by (simp add: o_def)
  qed
  have "map_spmf ?h (spmf_of_set UNIV) = spmf_of_set (UNIV :: (('x \<Rightarrow> 'a) \<times> ('x \<Rightarrow> 'b)) set)"
    by (simp only: map_spmf_of_set_inj_on[OF inj] surj)
  also have "\<dots> = pair_spmf (spmf_of_set UNIV) (spmf_of_set UNIV)"
    by (simp add: pair_spmf_of_set)
  finally have E: "map_spmf ?h (spmf_of_set UNIV) = pair_spmf (spmf_of_set UNIV) (spmf_of_set UNIV)" .
  have "map_spmf (\<lambda>F :: 'x \<Rightarrow> 'a \<times> 'b. fst \<circ> F) (spmf_of_set UNIV) = map_spmf fst (map_spmf ?h (spmf_of_set UNIV))"
    by (simp add: spmf.map_comp o_def)
  also have "\<dots> = spmf_of_set UNIV" unfolding E by (simp add: lossless_weight_spmfD)
  finally show ?thesis .
qed

text \<open>A pad-hash value of the joint game (a commitment leaf and one pad per dealer) from a
  pad-hash value of the layer game (a public part and the pad for one dealer): the public part
  is a leaf and a full table, and the pad goes into the table at the dealer's name.\<close>

definition padin :: "'d \<Rightarrow> ('lf \<times> ('d \<Rightarrow> 'w)) \<times> 'w \<Rightarrow> 'lf \<times> ('d \<Rightarrow> 'w)" where
  "padin d0 = (\<lambda>z. (fst (fst z), (snd (fst z))(d0 := snd z)))"

lemma padin_uniform:
  "map_spmf (\<lambda>F :: 'x::finite \<Rightarrow> ('lf::finite \<times> ('d::finite \<Rightarrow> 'w::finite)) \<times> 'w. padin d0 \<circ> F) (spmf_of_set UNIV) = spmf_of_set UNIV"
proof -
  let ?sw = "\<lambda>z :: ('lf \<times> ('d \<Rightarrow> 'w)) \<times> 'w. ((fst (fst z), (snd (fst z))(d0 := snd z)), snd (fst z) d0)"
  have invol: "map_spmf (\<lambda>F :: 'x \<Rightarrow> ('lf \<times> ('d \<Rightarrow> 'w)) \<times> 'w. ?sw \<circ> F) (spmf_of_set UNIV) = spmf_of_set UNIV"
    by (rule uniform_invol) (auto simp add: fun_eq_iff prod_eq_iff)
  have "map_spmf (\<lambda>F :: 'x \<Rightarrow> ('lf \<times> ('d \<Rightarrow> 'w)) \<times> 'w. padin d0 \<circ> F) (spmf_of_set UNIV)
      = map_spmf (\<lambda>G. fst \<circ> G) (map_spmf (\<lambda>F :: 'x \<Rightarrow> ('lf \<times> ('d \<Rightarrow> 'w)) \<times> 'w. ?sw \<circ> F) (spmf_of_set UNIV))"
    by (simp add: spmf.map_comp o_def padin_def)
  also have "\<dots> = spmf_of_set UNIV" unfolding invol by (rule fst_fun_uniform)
  finally show ?thesis .
qed

lemma iid_padin:
  fixes H :: "('x::finite \<Rightarrow> 'lf::finite \<times> ('d::finite \<Rightarrow> 'w::finite)) list \<Rightarrow> 'r spmf"
  shows "bind_spmf (iid m (spmf_of_set (UNIV :: ('x \<Rightarrow> ('lf \<times> ('d \<Rightarrow> 'w)) \<times> 'w) set))) (\<lambda>fp. H (map (\<lambda>F. padin d0 \<circ> F) fp))
       = bind_spmf (iid m (spmf_of_set UNIV)) H"
proof -
  have "bind_spmf (iid m (spmf_of_set (UNIV :: ('x \<Rightarrow> ('lf \<times> ('d \<Rightarrow> 'w)) \<times> 'w) set))) (\<lambda>fp. H (map (\<lambda>F. padin d0 \<circ> F) fp))
      = bind_spmf (map_spmf (map (\<lambda>F. padin d0 \<circ> F)) (iid m (spmf_of_set (UNIV :: ('x \<Rightarrow> ('lf \<times> ('d \<Rightarrow> 'w)) \<times> 'w) set)))) H"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf (iid m (spmf_of_set UNIV)) H" by (simp only: iid_mapl padin_uniform)
  finally show ?thesis .
qed

lemma spmf_split_event:
  "spmf (map_spmf P p) True = spmf (map_spmf (\<lambda>x. P x \<and> Q x) p) True + spmf (map_spmf (\<lambda>x. P x \<and> \<not> Q x) p) True"
proof -
  have "{x. P x} = {x. P x \<and> Q x} \<union> {x. P x \<and> \<not> Q x}" by auto
  then have "measure (measure_spmf p) {x. P x} = measure (measure_spmf p) ({x. P x \<and> Q x} \<union> {x. P x \<and> \<not> Q x})" by simp
  also have "\<dots> = measure (measure_spmf p) {x. P x \<and> Q x} + measure (measure_spmf p) {x. P x \<and> \<not> Q x}"
    by (rule measure_spmf.finite_measure_Union) auto
  finally show ?thesis by (simp add: spmf_pred_conv_measure)
qed

lemma divmod_unique_nat:
  fixes m :: nat
  assumes "p < m" "i < m" "r * m + p = s * m + i"
  shows "p = i \<and> r = s"
proof -
  have m: "0 < m" using assms(1) by simp
  from arg_cong[OF assms(3), of "\<lambda>x. x mod m"] assms(1,2) have 1: "p = i" by simp
  from arg_cong[OF assms(3), of "\<lambda>x. x div m"] assms(1,2) m have 2: "r = s" by simp
  show ?thesis using 1 2 by simp
qed

section \<open>One consensus step of the joint game, written out\<close>

lemma (in coupled_release) prot_step_eval:
  "prot_oracle False b K \<sigma> (PStep e)
     = return_spmf (case cstep (fst \<sigma>) e of None \<Rightarrow> (ARefused, \<sigma>) | Some c' \<Rightarrow> (AOk, (c', snd \<sigma>)))"
  by (simp split: option.split)

lemma (in coupled_release) prot_share_eval:
  "prot_oracle chk b K \<sigma> (PShare j s)
     = return_spmf (if j < n \<and> s \<in> slots \<and> (j \<in> corrupted (fst \<sigma>) \<or> (j, s) \<in> shared (fst \<sigma>))
                    then AShare (sh_of K s ! j) else ARefused, \<sigma>)"
  by simp

lemma (in coupled_release) prot_lossless:
  assumes "\<And>s. q = PChallenge s \<Longrightarrow> s \<in> slots \<Longrightarrow> lossless_spmf (encaps (ek_of K s))"
    and "lossless_spmf kem_key_gen"
  shows "lossless_spmf (prot_oracle chk b K \<sigma> q)"
  using assms by (cases q) (auto simp add: split_def split: option.split)

context round_joint
begin

text \<open>The game of the slot keys under one name, so that its parameters are not rewritten.\<close>

definition po where "po b K = inn.prot_oracle False b K"

lemma jorc_po:
  "jorc md chk b K W = (\<lambda>(c, s) q. map_spmf (\<lambda>((a, c'), s'). (a, c', s')) (exec_gpv (po b K) (cv md chk K W c q) s))"
  by (simp only: jorc_def po_def)

lemma po_step:
  "po b K s (PStep e) = return_spmf (case hstep f (fst s) e of None \<Rightarrow> (ARefused, s) | Some c' \<Rightarrow> (AOk, (c', snd s)))"
  unfolding po_def by (rule inn.prot_step_eval)

lemma po_share:
  "po b K s (PShare j v) = return_spmf (if j < nn \<and> v \<in> slots \<and> (j \<in> corr (fst (fst s)) \<or> (j, v) \<in> shv (fst s))
                                        then AShare (sh_of K v ! j) else ARefused, s)"
  unfolding po_def by (rule inn.prot_share_eval)

lemma po_lossless:
  assumes le: "vs \<in> slots \<Longrightarrow> lossless_spmf (encaps (ek_of K vs))" and lg: "lossless_spmf kem_key_gen"
    and q: "\<And>sl. q = PChallenge sl \<Longrightarrow> sl = vs"
  shows "lossless_spmf (po b K s q)"
  unfolding po_def by (rule inn.prot_lossless) (use assms in auto)

definition stepS where
  "stepS s e = (case hstep f (fst s) e of None \<Rightarrow> s | Some y \<Rightarrow> (y, snd s))"

text \<open>The payload of the layer that dealer p sends for v in round r, in the state x after the
  precommit.\<close>

definition payS where
  "payS md K x p r v = (if v = vs then (if md p r then Some (sh_of K vs ! p) else None)
     else if p < nn \<and> v \<in> slots \<and> (p \<in> corr (fst x) \<or> (p, v) \<in> shv x) then Some (sh_of K v ! p) else None)"

text \<open>What a consensus event does, apart from the layer: whether the step is taken, the layer
  that is sent (dealer, round, value), the two states.\<close>

definition jpre where
  "jpre chk c s e = (case hstep f (cx c) e of
       None \<Rightarrow> (False, None, c, s)
     | Some x' \<Rightarrow> if chk \<and> \<not> cdead c \<and> crossed f vs x' then (False, None, c\<lparr>cdead := True\<rparr>, s)
                 else (True, lay (cx c) e, c\<lparr>cx := x', cdead := cdead c \<or> crossed f vs x'\<rparr>, stepS s e))"

lemma jorc_step:
  "jorc md chk b K W (c, s) (JP (PStep e)) = return_spmf (case jpre chk c s e of (ok, lr, c', s') \<Rightarrow>
     (case lr of None \<Rightarrow> JA (if ok then AOk else ARefused)
        | Some (p, r, v) \<Rightarrow> JLay (layer W r p (payS md K (fst s') p r v)), c', s'))"
proof (cases "hstep f (cx c) e")
  case None
  then show ?thesis by (simp add: jorc_po cv_def jpre_def)
next
  case (Some x')
  show ?thesis
  proof (cases "chk \<and> \<not> cdead c \<and> crossed f vs x'")
    case True
    then show ?thesis using Some by (simp add: jorc_po cv_def jpre_def)
  next
    case False
    show ?thesis
    proof (cases "lay (cx c) e")
      case None
      then show ?thesis using Some False
        by (auto simp add: jorc_po cv_def jpre_def stepS_def po_step split: option.split)
    next
      case lS: (Some prv)
      obtain p r v where prv: "prv = (p, r, v)" by (cases prv)
      show ?thesis using Some False lS
        by (auto simp add: jorc_po cv_def jpre_def stepS_def answer_def payS_def po_step po_share prv split: option.split)
    qed
  qed
qed

lemma lay_hist:
  assumes "hstep f x e = Some x'" "lay x e = Some (p, r, v)"
  shows "(p, r, v) \<in> snd x'"
  using assms by (cases e) (auto simp add: hstep_def lay_def hpc_def split: if_split_asm)

lemma cv_nostep:
  assumes "\<And>e. pq \<noteq> PStep e"
  shows "cv md chk K W c (JP pq) = cv md' chk K W' c (JP pq)"
proof (cases pq)
  case (PStep e)
  then show ?thesis using assms[of e] by simp
qed (simp_all add: cv_def)

lemma jorc_nostep:
  assumes "\<And>e. pq \<noteq> PStep e"
  shows "jorc md chk b K W cs (JP pq) = jorc md' chk b K W' cs (JP pq)"
proof -
  obtain c s where cs: "cs = (c, s)" by (cases cs)
  show ?thesis
    by (simp add: cs jorc_def cv_nostep[OF assms, where md = md and md' = md' and W = W and W' = W'])
qed

lemma cnext_nostep:
  assumes "\<And>e. pq \<noteq> PStep e" "c' \<in> cnext chk c (JP pq)"
  shows "cx c' = cx c \<and> cdead c' = cdead c"
  using assms by (cases pq) (auto simp add: cnext_def split: if_split_asm)

lemma jorc_lossless:
  assumes le: "vs \<in> slots \<Longrightarrow> lossless_spmf (encaps (ek_of K vs))" and lg: "lossless_spmf kem_key_gen"
  shows "lossless_spmf (jorc md chk b K W cs q)"
proof -
  obtain c s where cs: "cs = (c, s)" by (cases cs)
  have pl: "lossless_spmf (po b K s' q')" if "\<And>sl. q' = PChallenge sl \<Longrightarrow> sl = vs" for s' q'
    by (rule po_lossless[OF le lg that])
  show ?thesis
  proof (cases q)
    case (JP pq)
    show ?thesis
    proof (cases pq)
      case (PStep e)
      show ?thesis unfolding cs JP PStep by (simp add: jorc_step)
    qed (auto simp add: cs JP jorc_po cv_def split_def intro!: pl)
  qed (simp_all add: cs jorc_def cv_def)
qed

section \<open>The states from which the layer of dealer \<open>i0\<close> and round \<open>r0\<close> cannot be embedded\<close>

text \<open>
  \<open>Kz\<close>: the seats whose seed of the round is known before the game starts, and the dealer.
  \<open>fullS\<close>: with the dealer's own seat, the seats whose seed of the round is out reach the
  threshold. \<open>gux\<close>: that, or the dealer is corrupted and has not sent a layer of the round, or
  the dealer has sent a layer of the round for a value other than \<open>vs\<close>. \<open>GU\<close>: that, or a step
  was refused. \<open>snt\<close>: the dealer has sent its layer of the round for \<open>vs\<close>.
\<close>

definition Kz :: "nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "Kz i0 r0 = insert i0 (kn f x0 r0)"

definition fullS :: "nat \<Rightarrow> nat \<Rightarrow> 'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> bool" where
  "fullS i0 r0 x \<longleftrightarrow> 2 * f + 1 \<le> card (insert i0 (kn f x r0))"

definition gux :: "nat \<Rightarrow> nat \<Rightarrow> 'v tstate \<times> (nat \<times> nat \<times> 'v) set \<Rightarrow> bool" where
  "gux i0 r0 x \<longleftrightarrow> fullS i0 r0 x \<or> (i0 \<in> corr (fst x) \<and> \<not> seed_out x i0 r0) \<or> (\<exists>v. v \<noteq> vs \<and> (i0, r0, v) \<in> snd x)"

definition GU :: "nat \<Rightarrow> nat \<Rightarrow> ('v tstate \<times> (nat \<times> nat \<times> 'v) set) cstate \<Rightarrow> bool" where
  "GU i0 r0 c \<longleftrightarrow> cdead c \<or> gux i0 r0 (cx c)"

definition snt :: "nat \<Rightarrow> nat \<Rightarrow> ('v tstate \<times> (nat \<times> nat \<times> 'v) set) cstate \<Rightarrow> bool" where
  "snt i0 r0 c \<longleftrightarrow> (i0, r0, vs) \<in> snd (cx c)"

definition Jv :: "('v tstate \<times> (nat \<times> nat \<times> 'v) set) cstate \<Rightarrow> bool" where
  "Jv c \<longleftrightarrow> execution.reach hinit (hstep f) (cx c) \<and> (cch c \<longrightarrow> lost vs (cx c))"

lemma gux_step:
  assumes "hstep f x e = Some y" "gux i0 r0 x"
  shows "gux i0 r0 y"
proof -
  have k: "kn f x r0 \<subseteq> kn f y r0" by (rule kn_step[OF assms(1)])
  have cr: "corr (fst x) \<subseteq> corr (fst y)" and hs: "snd x \<subseteq> snd y" using hstep_mono(1,2)[OF assms(1)] by blast+
  consider (a) "fullS i0 r0 x" | (b) "i0 \<in> corr (fst x)" "\<not> seed_out x i0 r0" | (c) v where "v \<noteq> vs" "(i0, r0, v) \<in> snd x"
    using assms(2) by (auto simp add: gux_def)
  then show ?thesis
  proof cases
    case a
    have "card (insert i0 (kn f x r0)) \<le> card (insert i0 (kn f y r0))" by (rule card_mono) (use k in auto)
    then show ?thesis using a by (simp add: gux_def fullS_def)
  next
    case b
    have "\<not> seed_out y i0 r0" using assms(1) b
      by (cases e) (auto simp add: hstep_Some hpc_def seed_out_def split: if_split_asm)
    then show ?thesis using b(1) cr by (auto simp add: gux_def)
  next
    case c
    then show ?thesis using hs by (auto simp add: gux_def)
  qed
qed

lemma GU_next:
  assumes "GU i0 r0 c" "c' \<in> cnext True c q"
  shows "GU i0 r0 c'"
proof (cases q)
  case (JP pq)
  show ?thesis using assms unfolding JP
    by (cases pq) (auto simp add: cnext_def GU_def split: option.splits if_split_asm intro: gux_step)
qed (use assms in \<open>auto simp add: cnext_def\<close>)

lemma Jv_next:
  assumes "Jv c" "c' \<in> cnext chk c q"
  shows "Jv c'"
proof (cases q)
  case (JP pq)
  show ?thesis using assms unfolding JP
    by (cases pq) (auto simp add: cnext_def Jv_def split: option.splits if_split_asm
        intro: execution.reach_step lost_step)
qed (use assms in \<open>auto simp add: cnext_def\<close>)

lemma Jv_c0: "Jv c0" by (simp add: Jv_def c0_def x0_reach)

lemma snt_next:
  assumes "snt i0 r0 c" "c' \<in> cnext chk c q"
  shows "snt i0 r0 c'"
proof (cases q)
  case (JP pq)
  show ?thesis using assms unfolding JP
    by (cases pq) (auto simp add: cnext_def snt_def split: option.splits if_split_asm dest!: hstep_mono(2))
qed (use assms in \<open>auto simp add: cnext_def\<close>)

lemma jorc_Jv: "callee_invariant_on (jorc md chk b K W) (\<lambda>cs. Jv (fst cs)) \<I>_full"
  apply unfold_locales
  subgoal for s x y s' by (cases s; cases s') (auto dest!: jorc_results intro: Jv_next)
  subgoal by simp
  done

lemma jorc_GU: "callee_invariant_on (jorc md True b K W) (\<lambda>cs. GU i0 r0 (fst cs)) \<I>_full"
  apply unfold_locales
  subgoal for s x y s' by (cases s; cases s') (auto dest!: jorc_results intro: GU_next)
  subgoal by simp
  done

text \<open>A run that has the challenge and in which the dealer sent the layer has none of the
  three conditions: a lost value has no round with 2f+1 known seats among those in which a
  layer for it was sent (\<open>lost_not_crossed\<close>), and precommits sent in one round while honest
  are for one value.\<close>

lemma win_not_gux:
  assumes i0: "i0 < nn" and "Jv c" "cch c" "snt i0 r0 c"
  shows "\<not> gux i0 r0 (cx c)"
proof -
  have re: "execution.reach hinit (hstep f) (cx c)" and lo: "lost vs (cx c)" using assms(2,3) by (simp_all add: Jv_def)
  have nc: "\<not> crossed f vs (cx c)" by (rule lost_not_crossed[OF re lo])
  have s: "(i0, r0, vs) \<in> snd (cx c)" using assms(4) by (simp add: snt_def)
  have so: "seed_out (cx c) i0 r0" using s by (auto simp add: seed_out_def)
  have ik: "i0 \<in> kn f (cx c) r0" using so i0 by (simp add: kn_def)
  have nf: "\<not> fullS i0 r0 (cx c)"
  proof
    assume "fullS i0 r0 (cx c)"
    then have "2 * f + 1 \<le> card (kn f (cx c) r0)" using ik by (simp add: fullS_def insert_absorb)
    then have "crossed f vs (cx c)" using s unfolding crossed_def by blast
    then show False using nc by simp
  qed
  have ag: "v = vs" if "(i0, r0, v) \<in> snd (cx c)" for v by (rule history_agrees[OF re that s])
  show ?thesis using nf so ag by (auto simp add: gux_def)
qed

lemma final_not_GU:
  assumes i0: "i0 < nn"
    and run: "(g, c, s) \<in> set_spmf (exec_gpv (jorc md True b K W) A (c0, (x0, {}, None)))"
    and w: "cch c" "\<not> cdead c" "snt i0 r0 c"
  shows "\<not> GU i0 r0 c"
proof -
  have "Jv (fst (c, s))"
    by (rule callee_invariant_on.exec_gpv_invariant[OF jorc_Jv run]) (simp_all add: Jv_c0)
  then have "\<not> gux i0 r0 (cx c)" using win_not_gux[OF i0 _ w(1,3)] by simp
  then show ?thesis using w(2) by (simp add: GU_def)
qed

text \<open>If one of the conditions holds at the start, no run both wins and has the layer sent.\<close>

lemma snt_zero:
  assumes i0: "i0 < nn" and g0: "gux i0 r0 x0"
  shows "spmf (map_spmf (\<lambda>z. jout True z \<and> snt i0 r0 (fst (snd z))) (exec_gpv (jorc md True b K W) A (c0, (x0, {}, None)))) True = 0"
proof -
  let ?p = "exec_gpv (jorc md True b K W) A (c0, (x0, {}, None))"
  have "map_spmf (\<lambda>z. jout True z \<and> snt i0 r0 (fst (snd z))) ?p = map_spmf (\<lambda>_. False) ?p"
  proof (rule map_spmf_cong[OF refl])
    fix z assume z: "z \<in> set_spmf ?p"
    obtain g c s where zz: "z = (g, c, s)" by (cases z)
    have "GU i0 r0 (fst (c, s))"
      by (rule callee_invariant_on.exec_gpv_invariant[OF jorc_GU z[unfolded zz]]) (simp_all add: GU_def c0_def g0)
    then show "(jout True z \<and> snt i0 r0 (fst (snd z))) = False"
      using final_not_GU[OF i0 z[unfolded zz]] by (auto simp add: zz jout_def)
  qed
  then show ?thesis by (simp add: spmf_pred_conv_measure)
qed

section \<open>Two hybrids that differ in one layer agree until it is sent\<close>

lemma jorc_until_snt:
  assumes md: "\<And>p r. p < nn \<Longrightarrow> r < Rn \<Longrightarrow> (p, r) \<noteq> (i0, r0) \<Longrightarrow> md p r = md' p r"
    and ns: "\<not> snt i0 r0 (fst cs)"
  shows "jorc md chk b K W cs q \<bind> keep (\<lambda>(y, s'). \<not> snt i0 r0 (fst s'))
       = jorc md' chk b K W cs q \<bind> keep (\<lambda>(y, s'). \<not> snt i0 r0 (fst s'))"
proof -
  obtain c s where cs: "cs = (c, s)" by (cases cs)
  show ?thesis
  proof (cases "\<exists>e. q = JP (PStep e)")
    case True
    then obtain e where q: "q = JP (PStep e)" by blast
    obtain ok lr c' s' where pre: "jpre chk c s e = (ok, lr, c', s')" by (cases "jpre chk c s e") auto
    show ?thesis
    proof (cases lr)
      case None
      then show ?thesis by (simp add: cs q jorc_step pre)
    next
      case (Some prv)
      obtain p r v where prv: "prv = (p, r, v)" by (cases prv)
      from pre Some obtain x' where hx: "hstep f (cx c) e = Some x'" and ly: "lay (cx c) e = Some (p, r, v)" and cx': "cx c' = x'"
        by (auto simp add: jpre_def prv split: option.splits if_split_asm)
      have bd: "p < nn \<and> r < Rn" by (rule lay_bounds[OF hx ly])
      have hist: "(p, r, v) \<in> snd x'" by (rule lay_hist[OF hx ly])
      show ?thesis
      proof (cases "(p, r) = (i0, r0) \<and> v = vs")
        case True
        then have "snt i0 r0 c'" using hist cx' by (simp add: snt_def)
        then show ?thesis by (simp add: cs q jorc_step pre Some prv keep_def)
      next
        case False
        have "payS md K (fst s') p r v = payS md' K (fst s') p r v"
          using False md[of p r] bd by (auto simp add: payS_def)
        then show ?thesis by (simp add: cs q jorc_step pre Some prv)
      qed
    qed
  next
    case False
    have E: "cv md chk K W c q = cv md' chk K W c q"
    proof (cases q)
      case (JP pq)
      show ?thesis using False unfolding JP by (cases pq) (simp_all add: cv_def)
    qed (simp_all add: cv_def)
    show ?thesis unfolding cs by (simp only: jorc_def prod.case E)
  qed
qed

lemma until_snt:
  assumes md: "\<And>p r. p < nn \<Longrightarrow> r < Rn \<Longrightarrow> (p, r) \<noteq> (i0, r0) \<Longrightarrow> md p r = md' p r"
  shows "spmf (map_spmf (\<lambda>z. jout True z \<and> \<not> snt i0 r0 (fst (snd z))) (exec_gpv (jorc md True b K W) A (c0, (x0, {}, None)))) True
       = spmf (map_spmf (\<lambda>z. jout True z \<and> \<not> snt i0 r0 (fst (snd z))) (exec_gpv (jorc md' True b K W) A (c0, (x0, {}, None)))) True"
proof -
  let ?p = "exec_gpv (jorc md True b K W) A (c0, (x0, {}, None))"
  let ?q = "exec_gpv (jorc md' True b K W) A (c0, (x0, {}, None))"
  define G :: "bool \<times> ('v tstate \<times> (nat \<times> nat \<times> 'v) set) cstate
      \<times> (('v tstate \<times> (nat \<times> nat \<times> 'v) set) \<times> 'v set \<times> ('v \<times> 'c) option) \<Rightarrow> bool"
    where "G = (\<lambda>(a, s'). \<not> snt i0 r0 (fst s'))"
  have sticky: "snt i0 r0 (fst s')" if "snt i0 r0 (fst s)" "(y, s') \<in> set_spmf (jorc m True b K W s x)" for m s x y s'
    using that jorc_results[of y "fst s'" "snd s'" m True b K W "fst s" "snd s" x] snt_next by auto
  have eq: "?p \<bind> keep G = ?q \<bind> keep G"
  proof (cases "snt i0 r0 c0")
    case True
    have inv: "callee_invariant_on (jorc m True b K W) (\<lambda>s. snt i0 r0 (fst s)) \<I>_full" for m
      apply unfold_locales
      subgoal for s x y s' using sticky by blast
      subgoal by simp
      done
    have all: "snt i0 r0 (fst s')" if "(g, s') \<in> set_spmf (exec_gpv (jorc m True b K W) A (c0, (x0, {}, None)))" for m g s'
      by (rule callee_invariant_on.exec_gpv_invariant[OF inv that]) (simp_all add: True)
    have "?p \<bind> keep G = return_pmf None"
      unfolding bind_eq_return_pmf_None using all by (auto simp add: keep_def G_def)
    moreover have "?q \<bind> keep G = return_pmf None"
      unfolding bind_eq_return_pmf_None using all by (auto simp add: keep_def G_def)
    ultimately show ?thesis by simp
  next
    case False
    show ?thesis unfolding G_def
    proof (rule exec_gpv_until[where bad = "\<lambda>s. snt i0 r0 (fst s)"])
      show "jorc md True b K W s x \<bind> keep (\<lambda>(y, s'). \<not> snt i0 r0 (fst s')) = jorc md' True b K W s x \<bind> keep (\<lambda>(y, s'). \<not> snt i0 r0 (fst s'))"
        if "\<not> snt i0 r0 (fst s)" for s x by (rule jorc_until_snt[OF md that])
      show "snt i0 r0 (fst s')" if "snt i0 r0 (fst s)" "(y, s') \<in> set_spmf (jorc md True b K W s x)" for s x y s'
        using that by (rule sticky)
      show "snt i0 r0 (fst s')" if "snt i0 r0 (fst s)" "(y, s') \<in> set_spmf (jorc md' True b K W s x)" for s x y s'
        using that by (rule sticky)
      show "\<not> snt i0 r0 (fst (c0, (x0, {}, None)))" using False by simp
    qed
  qed
  have 2: "(\<lambda>z. jout True z \<and> \<not> snt i0 r0 (fst (snd z))) = (\<lambda>z. jout True z \<and> G z)" by (auto simp add: G_def fun_eq_iff)
  show ?thesis unfolding 2 by (rule keep_event_eq[OF eq])
qed

text \<open>The runs of a hybrid game, and the game as an event of its runs.\<close>

definition jrun where
  "jrun md b A = bind_spmf f_keygen (\<lambda>K. bind_spmf wgen (\<lambda>W. exec_gpv (jorc md True b K W) A (c0, (x0, {}, None))))"

lemma jgame_jrun: "jgame md True b A = map_spmf (jout True) (jrun md b A)"
  by (simp add: jgame_def jrun_def map_bind_spmf o_def)

theorem step_snt:
  assumes md: "\<And>p r. p < nn \<Longrightarrow> r < Rn \<Longrightarrow> (p, r) \<noteq> (i0, r0) \<Longrightarrow> md p r = md' p r"
  shows "spmf (jgame md True b A) True - spmf (jgame md' True b A) True
       = spmf (map_spmf (\<lambda>z. jout True z \<and> snt i0 r0 (fst (snd z))) (jrun md b A)) True
         - spmf (map_spmf (\<lambda>z. jout True z \<and> snt i0 r0 (fst (snd z))) (jrun md' b A)) True"
proof -
  have N: "spmf (map_spmf (\<lambda>z. jout True z \<and> \<not> snt i0 r0 (fst (snd z))) (jrun md b A)) True
      = spmf (map_spmf (\<lambda>z. jout True z \<and> \<not> snt i0 r0 (fst (snd z))) (jrun md' b A)) True"
  proof -
    have E: "spmf (map_spmf (\<lambda>z. jout True z \<and> \<not> snt i0 r0 (fst (snd z))) (exec_gpv (jorc md True b K W) A (c0, (x0, {}, None)))) True
        = spmf (map_spmf (\<lambda>z. jout True z \<and> \<not> snt i0 r0 (fst (snd z))) (exec_gpv (jorc md' True b K W) A (c0, (x0, {}, None)))) True" for K W
      by (rule until_snt) (rule md)
    show ?thesis unfolding jrun_def map_bind_spmf o_def by (simp only: spmf_bind E)
  qed
  show ?thesis unfolding jgame_jrun
    using spmf_split_event[of "jout True" "jrun md b A" "\<lambda>z. snt i0 r0 (fst (snd z))"]
      spmf_split_event[of "jout True" "jrun md' b A" "\<lambda>z. snt i0 r0 (fst (snd z))"] N by simp
qed

end

end
