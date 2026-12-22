theory TSKE_E2E_Grind
  imports TSKE_E2E_Signs
begin

text \<open>
  The sign rule when the projection matrix is the answer of a random oracle on the board.

  In dkg.rs the projection matrix (and the sign candidates) come from a hash of the posts up to
  the point where every dealer is committed. An adversary can prepare several boards (its own
  dealers' commitments, the last post of the phase) and look at the matrix of each before it
  settles on one. \<open>TSKE_Signs.selected_key_short\<close> and \<open>TSKE_E2E_Signs.key_norm_signs\<close> are for
  one matrix drawn after the contributions are fixed.

  Here the matrix of a board b is the answer of a lazily sampled random oracle at b, with
  independent answers from \<open>proj_gen\<close>. A board determines the dealers' contributions, masks
  and sign candidates (\<open>xb\<close>, \<open>yb\<close>, \<open>eb\<close>: binding of the commitments is the model, as in
  \<open>TSKE_Signs\<close>). \<open>badm b M\<close>: under M some candidate of board b passes with a key that is not
  short. For any adversary that makes at most q oracle queries, adaptively, the probability
  that any board it asked about has such a matrix is at most q N \<epsilon>. The protocol's own
  evaluation at the board that is used is one of the q queries.
\<close>

context signed_generation
begin

context
  fixes D N :: nat
    and xb :: "'b \<Rightarrow> nat \<Rightarrow> 'x"
    and yb :: "'b \<Rightarrow> nat \<Rightarrow> 'y"
    and eb :: "'b \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
begin

definition badm :: "'b \<Rightarrow> 'M \<Rightarrow> bool" where
  "badm b M \<longleftrightarrow> (\<exists>c<N. passes M D (eb b) (xb b) (yb b) c
      \<and> \<not> short (ssum D (eb b c) (xb b), ssum D (eb b c) (yb b)))"

text \<open>The oracle: a table of the answers given, and a flag raised when a new answer is bad for
  the board it answers.\<close>

definition ro :: "('b \<rightharpoonup> 'M) \<times> bool \<Rightarrow> 'b \<Rightarrow> ('M \<times> (('b \<rightharpoonup> 'M) \<times> bool)) spmf" where
  "ro s b = (case fst s b of
       Some M \<Rightarrow> return_spmf (M, s)
     | None \<Rightarrow> map_spmf (\<lambda>M. (M, ((fst s)(b \<mapsto> M), snd s \<or> badm b M))) (spmf_of_pmf proj_gen))"

lemma ro_step: "spmf (map_spmf (snd \<circ> snd) (ro (T, False) b)) True \<le> real N * \<epsilon>"
proof (cases "T b")
  case None
  have "map_spmf (snd \<circ> snd) (ro (T, False) b) = map_spmf (badm b) (spmf_of_pmf proj_gen)"
    using None by (simp add: ro_def spmf.map_comp o_def del: map_spmf_of_pmf)
  then have "spmf (map_spmf (snd \<circ> snd) (ro (T, False) b)) True = measure_pmf.prob proj_gen {M. badm b M}"
    by (simp only: spmf_pred_of_pmf)
  also have "\<dots> \<le> real N * \<epsilon>" unfolding badm_def by (rule long_key_passes_bound)
  finally show ?thesis .
next
  case (Some M)
  then show ?thesis using P.eps_nonneg by (simp add: ro_def)
qed

text \<open>The flag is raised with probability at most q N \<epsilon>.\<close>

lemma ro_flag_bound:
  assumes q: "interaction_any_bounded_by \<A> q"
  shows "spmf (map_spmf (snd \<circ> snd) (exec_gpv ro \<A> (Map.empty, False))) True \<le> real N * \<epsilon> * real q"
proof -
  have ci: "callee_invariant_on ro (\<lambda>_. True) \<I>_full" by unfold_locales simp_all
  have nn: "0 \<le> real N * \<epsilon>" using P.eps_nonneg by simp
  show ?thesis
  proof (rule callee_invariant_on.interaction_bounded_by_exec_gpv_bad[OF ci, where bad=snd, OF q _ _ _ nn])
    show "spmf (map_spmf (snd \<circ> snd) (ro s x)) True \<le> real N * \<epsilon>" if "\<not> snd s" for s x
      using ro_step[of "fst s" x] that by (cases s) simp
  qed simp_all
qed

text \<open>A bad answer in the table means the flag is raised.\<close>

lemma ro_table_flag:
  assumes "(r, T, fl) \<in> set_spmf (exec_gpv ro \<A> (Map.empty, False))" and "T b = Some M" and "badm b M"
  shows fl
proof -
  have J: "callee_invariant_on ro (\<lambda>s. \<forall>b M. fst s b = Some M \<longrightarrow> badm b M \<longrightarrow> snd s) \<I>_full"
    by unfold_locales (auto simp add: ro_def split: option.split_asm if_split_asm)
  have "\<forall>b M. fst (T, fl) b = Some M \<longrightarrow> badm b M \<longrightarrow> snd (T, fl)"
    by (rule callee_invariant_on.exec_gpv_invariant[OF J assms(1)]) simp_all
  then show ?thesis using assms(2,3) by simp
qed

text \<open>
  The sign rule with the matrix from a random oracle. For an adversary with at most q oracle
  queries: the probability that the oracle gave, for some board, a matrix under which a
  candidate passes with a key that is not short, is at most q N \<epsilon>.
\<close>

theorem grinding_bound:
  assumes q: "interaction_any_bounded_by \<A> q"
  shows "spmf (map_spmf (\<lambda>r. \<exists>b M. fst (snd r) b = Some M \<and> badm b M) (exec_gpv ro \<A> (Map.empty, False))) True
       \<le> real N * \<epsilon> * real q"
proof -
  have "spmf (map_spmf (\<lambda>r. \<exists>b M. fst (snd r) b = Some M \<and> badm b M) (exec_gpv ro \<A> (Map.empty, False))) True
      \<le> spmf (map_spmf (snd \<circ> snd) (exec_gpv ro \<A> (Map.empty, False))) True"
  proof (rule spmf_map_pred_mono)
    fix r assume m: "r \<in> set_spmf (exec_gpv ro \<A> (Map.empty, False))" and ex: "\<exists>b M. fst (snd r) b = Some M \<and> badm b M"
    obtain a T fl where r: "r = (a, T, fl)" by (cases r) auto
    from ex obtain b M where "T b = Some M" "badm b M" by (auto simp add: r)
    then have fl using ro_table_flag[OF m[unfolded r]] by blast
    then show "(snd \<circ> snd) r" by (simp add: r)
  qed
  also have "\<dots> \<le> real N * \<epsilon> * real q" by (rule ro_flag_bound[OF q])
  finally show ?thesis .
qed

end

end

end
