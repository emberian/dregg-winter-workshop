theory Runs_Transfer
  imports Runs_Alg1 Runs_Four
begin

section \<open>From four seats to individual validators\<close>

context copies
begin

fun aexpand :: "bool aevent \<Rightarrow> bool aevent list" where
  "aexpand (ADeliverProposal i q r v b) = concat (map (\<lambda>p. [ADeliverProposal p (leader r) r v b]) (ids i))"
| "aexpand (ARule22 i v) = concat (map (\<lambda>p. [ARule22 p v]) (ids i))"
| "aexpand (ARule28 i v r) = concat (map (\<lambda>p. [ARule28 p v r]) (ids i))"
| "aexpand (ARule34 i) = concat (map (\<lambda>p. [ARule34 p]) (ids i))"
| "aexpand (ARule36 i v b) = concat (map (\<lambda>p. [ARule36 p v b]) (ids i))"
| "aexpand (ARule47 i) = concat (map (\<lambda>p. [ARule47 p]) (ids i))"
| "aexpand (ARule49 i r v b) = concat (map (\<lambda>p. [ARule49 p r v b]) (ids i))"
| "aexpand (ACorrupt i) = concat (map (\<lambda>p. [ACorrupt p]) (ids i))"
| "aexpand (AByzPrevote i r x) = concat (map (\<lambda>p. [AByzPrevote p r x]) (ids i))"
| "aexpand (AByzPrecommit i r x) = concat (map (\<lambda>p. [AByzPrecommit p r x]) (ids i))"
| "aexpand (ATimeoutPropose i r) = concat (map (\<lambda>p. [ATimeoutPropose p r]) (ids i))"
| "aexpand (ATimeoutPrevote i r) = concat (map (\<lambda>p. [ATimeoutPrevote p r]) (ids i))"
| "aexpand (AStart i v) = concat (map (\<lambda>p. [AStart p v]) (ids i))"
| "aexpand (ATimeoutPrecommit i r v) = concat (map (\<lambda>p. [ATimeoutPrecommit p r v]) (ids i))"
| "aexpand (ADeliverPrevote i j r x) =
     concat (map (\<lambda>p. concat (map (\<lambda>q. [ADeliverPrevote p q r x]) (ids j))) (ids i))"
| "aexpand (ADeliverPrecommit i j r x) =
     concat (map (\<lambda>p. concat (map (\<lambda>q. [ADeliverPrecommit p q r x]) (ids j))) (ids i))"
| "aexpand (AByzProposal i r v b) = [AByzProposal (leader r) r v b]"
| "aexpand _ = []"

lemma aexpand_step:
  "permitted s e \<Longrightarrow> smallA s e = Some t \<Longrightarrow>
    \<exists>D. bigA (acopy E s) (aexpand e) = Some (acopy D t)"
  apply (cases e; simp only: permitted.simps aexpand.simps)
  apply (rule exI; rule lift_AStart; assumption)
  apply (rule exI; rule lift_ADeliverProposal; assumption)
  apply (rule exI; rule lift_ADeliverPrevote; assumption)
  apply (rule exI; rule lift_ADeliverPrecommit; assumption)
  apply (rule exI; rule lift_ARule22; assumption)
  apply (rule exI; rule lift_ARule28; assumption)
  apply (rule exI; rule lift_ARule34; assumption)
  apply (metis lift_ARule36_lock lift_ARule36_learn)
  apply (rule exI; rule lift_ARule47; assumption)
  apply (rule exI; rule lift_ARule49; assumption)
  apply (metis lift_ATimeoutPropose_vote lift_ATimeoutPropose_stale)
  apply (metis lift_ATimeoutPrevote_commit lift_ATimeoutPrevote_stale)
  apply (elim conjE; rule exI; rule lift_ATimeoutPrecommit; (assumption | rule refl | metis))
  apply (rule exI; rule lift_ACorrupt; assumption)
  apply (elim conjE; rule exI; rule lift_AByzProposal; assumption)
  apply (rule exI; rule lift_AByzPrevote; assumption)
  apply (rule exI; rule lift_AByzPrecommit; assumption)
  done

lemma aexpand_run:
  "check4 s es = Some t \<Longrightarrow> \<exists>D. bigA (acopy E s) (concat (map aexpand es)) = Some (acopy D t)"
proof (induction es arbitrary: s E)
  case Nil then show ?case by auto
next
  case (Cons e es)
  then obtain m where h: "permitted s e" "smallA s e = Some m" "check4 m es = Some t"
    by (auto split: option.splits if_splits)
  obtain X where x: "bigA (acopy E s) (aexpand e) = Some (acopy X m)"
    using aexpand_step[OF h(1,2), of E] by blast
  obtain D where y: "bigA (acopy X m) (concat (map aexpand es)) = Some (acopy D t)"
    using Cons.IH[OF h(3), of X] by blast
  show ?case by (rule exI[of _ D]; simp only: list.map concat.simps arun_app[OF x y])
qed

definition asix_many where "asix_many = concat (map aexpand asix_rounds)"
definition many_final where "many_final = the (bigA ainit asix_many)"

theorem asix_transfer:
  "bigA ainit asix_many = Some many_final \<and> (\<exists>D. many_final = acopy D asix_final)"
proof -
  have h: "check4 ainit asix_rounds = Some asix_final" unfolding asix_eq by (rule check4_six)
  obtain D where d: "bigA ainit asix_many = Some (acopy D asix_final)"
    using aexpand_run[OF h, of "\<lambda>_. {}"] unfolding asix_many_def acopy_init by blast
  show ?thesis unfolding many_final_def d by auto
qed

lemma aexpand_corrupt_ev: "\<not> acorrupt_ev e \<Longrightarrow> e' \<in> set (aexpand e) \<Longrightarrow> \<not> acorrupt_ev e'"
  by (cases e; auto)

lemma concat_singletons: "concat (map (\<lambda>p. [g p]) xs) = map g xs"
  by (induction xs) auto

definition ssix_many where "ssix_many = concat (map aexpand ssix_rounds)"
definition static_final where "static_final = the (bigA ainit ssix_many)"

theorem ssix_transfer:
  "bigA ainit ssix_many = Some static_final \<and> (\<exists>D. static_final = acopy D ssix_final)"
proof -
  have h: "check4 ainit ssix_rounds = Some ssix_final" unfolding ssix_eq by (rule check4_ssix)
  obtain D where d: "bigA ainit ssix_many = Some (acopy D ssix_final)"
    using aexpand_run[OF h, of "\<lambda>_. {}"] unfolding ssix_many_def acopy_init by blast
  show ?thesis unfolding static_final_def d by auto
qed

text \<open>The expanded list begins with the corruption of the f members of seat 2,
  in increasing order, and contains no other corruption.\<close>

theorem ssix_many_from_start:
  "\<exists>rest. ssix_many = map ACorrupt (ids 2) @ rest \<and> (\<forall>e \<in> set rest. \<not> acorrupt_ev e)"
proof -
  have s: "ssix_rounds = ACorrupt 2 # tl ssix_rounds" "\<forall>e \<in> set (tl ssix_rounds). \<not> acorrupt_ev e"
    using ssix_from_start by blast+
  have e: "ssix_many = concat (map aexpand (ACorrupt 2 # tl ssix_rounds))"
    unfolding ssix_many_def by (rule arg_cong[where f="\<lambda>l. concat (map aexpand l)", OF s(1)])
  have "ssix_many = map ACorrupt (ids 2) @ concat (map aexpand (tl ssix_rounds))"
    unfolding e by (simp add: concat_singletons)
  moreover have "\<forall>e \<in> set (concat (map aexpand (tl ssix_rounds))). \<not> acorrupt_ev e"
    using s(2) aexpand_corrupt_ev by fastforce
  ultimately show ?thesis by blast
qed

end
end
