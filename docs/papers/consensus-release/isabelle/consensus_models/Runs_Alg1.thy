theory Runs_Alg1
  imports Runs_Comet
begin

section \<open>Replicating Algorithm 1 steps\<close>

type_synonym extra = "nat \<Rightarrow> (nat \<times> nat) set"

context copies
begin

text \<open>Only the actual leader broadcasts. Its peers in the same group acquire
  extra propose timers. Keep those timers explicitly in E.\<close>

definition lc :: "(nat \<times> nat) set \<Rightarrow> bool lstate \<Rightarrow> bool lstate" where
  "lc X l = \<lparr>l_started = l_started l, l_round = l_round l, l_step = l_step l, l_lockedV = l_lockedV l, l_lockedR = l_lockedR l, l_validV = l_validV l, l_validR = l_validR l, l_decision = l_decision l, l_props = l_props l,
    l_pv = copies_of (l_pv l), l_pc = copies_of (l_pc l), l_timers = X \<union> l_timers l, l_once = l_once l\<rparr>"

definition msgs :: "(nat \<times> nat \<times> bool \<times> nat option) set \<Rightarrow> (nat \<times> nat \<times> bool \<times> nat option) set" where
  "msgs P = (\<lambda>(i,r,v,b). (leader r,r,v,b)) ` P"
lemma msgs_simps [simp]:
  "msgs {} = {}"
  "msgs (insert (i,r,v,b) P) = insert (leader r,r,v,b) (msgs P)"
  by (simp_all add: msgs_def)
lemma msg_in: "(i,r,v,b) \<in> P \<Longrightarrow> (leader r,r,v,b) \<in> msgs P"
  by (force simp: msgs_def)
definition acopy :: "extra \<Rightarrow> bool astate \<Rightarrow> bool astate" where
  "acopy E s = \<lparr>a_procs = (\<lambda>p. if p < N then lc (E p) (a_procs s (seat p)) else linit),
    a_props = msgs (a_props s),
    a_pv = copies_of (a_pv s), a_pc = copies_of (a_pc s), a_corr = copyset (a_corr s)\<rparr>"

lemma acopy_init: "acopy (\<lambda>_. {}) ainit = ainit"
  by (simp add: acopy_def ainit_def lc_def linit_def cong: if_cong)

abbreviation smallA where "smallA \<equiv> astep 4 ones 1 rr4 all_valid"

lemma update_timers:
  "X \<union> insert t T = insert t (X \<union> T)"
  "(X - {t}) \<union> (T - {t}) = (X \<union> T) - {t}"
  by auto

lemmas a_lift_defs = acopy_def lc_def adefs update_timers
lemma lift_ADeliverProposal:
  "smallA s (ADeliverProposal i q r v b) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ADeliverProposal p (leader r) r v b]) (ids i))) = Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B (\<lambda>p. lc (E p) ((a_procs s i)\<lparr>l_props := insert (r,v,b) (l_props (a_procs s i))\<rparr>)) (a_procs (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs  split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_ARule22:
  "smallA s (ARule22 i v) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ARule22 p v]) (ids i))) = Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B (\<lambda>p. lc (E p) ((a_procs s i)\<lparr>l_step := 1\<rparr>)) (a_procs (acopy E s)),
      a_pv := spread B ((l_round (a_procs s i)), (if l_lockedR (a_procs s i) = None \<or> l_lockedV (a_procs s i) = Some v then Some v else None)) (a_pv (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs  split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_ARule28:
  "smallA s (ARule28 i v r) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ARule28 p v r]) (ids i))) = Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B (\<lambda>p. lc (E p) ((a_procs s i)\<lparr>l_step := 1\<rparr>)) (a_procs (acopy E s)),
      a_pv := spread B ((l_round (a_procs s i)), (if (case l_lockedR (a_procs s i) of None \<Rightarrow> True | Some lr \<Rightarrow> lr \<le> r) \<or> l_lockedV (a_procs s i) = Some v then Some v else None)) (a_pv (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs  split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_ARule34:
  "smallA s (ARule34 i) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ARule34 p]) (ids i))) = Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B (\<lambda>p. lc (E p) ((a_procs s i)\<lparr>l_timers := insert (1,(l_round (a_procs s i))) (l_timers (a_procs s i)), l_once := insert (34,(l_round (a_procs s i))) (l_once (a_procs s i))\<rparr>)) (a_procs (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs  split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_ARule36_lock:
  "l_step (a_procs s i) = 1 \<Longrightarrow> smallA s (ARule36 i v b) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ARule36 p v b]) (ids i))) = Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B (\<lambda>p. lc (E p) ((a_procs s i)\<lparr>l_step := 2, l_lockedV := Some v, l_lockedR := Some (l_round (a_procs s i)), l_validV := Some v, l_validR := Some (l_round (a_procs s i)), l_once := insert (36,(l_round (a_procs s i))) (l_once (a_procs s i))\<rparr>)) (a_procs (acopy E s)),
      a_pc := spread B ((l_round (a_procs s i)),Some v) (a_pc (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs  split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_ARule36_learn:
  "l_step (a_procs s i) \<noteq> 1 \<Longrightarrow> smallA s (ARule36 i v b) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ARule36 p v b]) (ids i))) = Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B (\<lambda>p. lc (E p) ((a_procs s i)\<lparr>l_validV := Some v, l_validR := Some (l_round (a_procs s i)), l_once := insert (36,(l_round (a_procs s i))) (l_once (a_procs s i))\<rparr>)) (a_procs (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs  split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_ARule47:
  "smallA s (ARule47 i) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ARule47 p]) (ids i))) = Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B (\<lambda>p. lc (E p) ((a_procs s i)\<lparr>l_timers := insert (2,(l_round (a_procs s i))) (l_timers (a_procs s i)), l_once := insert (47,(l_round (a_procs s i))) (l_once (a_procs s i))\<rparr>)) (a_procs (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs  split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_ARule49:
  "smallA s (ARule49 i r v b) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ARule49 p r v b]) (ids i))) = Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B (\<lambda>p. lc (E p) ((a_procs s i)\<lparr>l_decision := Some (r,v)\<rparr>)) (a_procs (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs  split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_ACorrupt:
  "smallA s (ACorrupt i) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ACorrupt p]) (ids i))) = Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_corr := B \<union> a_corr (acopy E s)\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs  split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_AByzPrevote:
  "smallA s (AByzPrevote i r x) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [AByzPrevote p r x]) (ids i))) = Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_pv := spread B (r,x) (a_pv (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs  split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_AByzPrecommit:
  "smallA s (AByzPrecommit i r x) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [AByzPrecommit p r x]) (ids i))) = Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_pc := spread B (r,x) (a_pc (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs  split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_ATimeoutPropose_vote:
  "r = (l_round (a_procs s i)) \<and> l_step (a_procs s i) = 0 \<Longrightarrow> smallA s (ATimeoutPropose i r) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ATimeoutPropose p r]) (ids i))) = Some (acopy (paint (G i) (\<lambda>p. E p - {(0,r)}) E) t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B (\<lambda>p. lc ((paint (G i) (\<lambda>p. E p - {(0,r)}) E) p) ((a_procs s i)\<lparr>l_step := 1, l_timers := l_timers (a_procs s i) - {(0,r)}\<rparr>)) (a_procs (acopy E s)),
      a_pv := spread B ((l_round (a_procs s i)),None) (a_pv (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs paint_def split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_ATimeoutPropose_stale:
  "\<not> (r = (l_round (a_procs s i)) \<and> l_step (a_procs s i) = 0) \<Longrightarrow> smallA s (ATimeoutPropose i r) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ATimeoutPropose p r]) (ids i))) = Some (acopy (paint (G i) (\<lambda>p. E p - {(0,r)}) E) t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B (\<lambda>p. lc ((paint (G i) (\<lambda>p. E p - {(0,r)}) E) p) ((a_procs s i)\<lparr>l_timers := l_timers (a_procs s i) - {(0,r)}\<rparr>)) (a_procs (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs paint_def split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_ATimeoutPrevote_commit:
  "r = (l_round (a_procs s i)) \<and> l_step (a_procs s i) = 1 \<Longrightarrow> smallA s (ATimeoutPrevote i r) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ATimeoutPrevote p r]) (ids i))) = Some (acopy (paint (G i) (\<lambda>p. E p - {(1,r)}) E) t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B (\<lambda>p. lc ((paint (G i) (\<lambda>p. E p - {(1,r)}) E) p) ((a_procs s i)\<lparr>l_step := 2, l_timers := l_timers (a_procs s i) - {(1,r)}\<rparr>)) (a_procs (acopy E s)),
      a_pc := spread B ((l_round (a_procs s i)),None) (a_pc (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs paint_def split: if_split_asm intro: lift_intros msg_in[simplified])

lemma lift_ATimeoutPrevote_stale:
  "\<not> (r = (l_round (a_procs s i)) \<and> l_step (a_procs s i) = 1) \<Longrightarrow> smallA s (ATimeoutPrevote i r) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. [ATimeoutPrevote p r]) (ids i))) = Some (acopy (paint (G i) (\<lambda>p. E p - {(1,r)}) E) t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B (\<lambda>p. lc ((paint (G i) (\<lambda>p. E p - {(1,r)}) E) p) ((a_procs s i)\<lparr>l_timers := l_timers (a_procs s i) - {(1,r)}\<rparr>)) (a_procs (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff cong: if_cong split: if_split_asm)[1]
  by (auto simp: a_lift_defs paint_def split: if_split_asm intro: lift_intros msg_in[simplified])


lemma deliver_pv:
  assumes "p < N" "p \<notin> a_corr s" "\<And>q. q \<in> G i \<Longrightarrow> (q,r,x) \<in> a_pv s"
  shows "bigA s (concat (map (\<lambda>q. [ADeliverPrevote p q r x]) (ids i))) =
    Some (setl s p ((a_procs s p)\<lparr>l_pv := spread (G i) (r,x) (l_pv (a_procs s p))\<rparr>))"
  apply (rule abatch[where F="\<lambda>B. setl s p ((a_procs s p)\<lparr>l_pv :=
        spread B (r,x) (l_pv (a_procs s p))\<rparr>)"])
    apply (simp add: setl_def)
   apply simp
  using assms by (simp add: setl_def)

lemma lift_ADeliverPrevote:
  "smallA s (ADeliverPrevote i j r x) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. concat (map (\<lambda>q. [ADeliverPrevote p q r x]) (ids j))) (ids i))) =
     Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B
      (\<lambda>p. lc (E p) ((a_procs s i)\<lparr>l_pv := insert (j,r,x) (l_pv (a_procs s i))\<rparr>))
      (a_procs (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff split: if_splits)[1]
  apply (subst deliver_pv)
     apply (auto simp: a_lift_defs split: if_split_asm)
  done

lemma deliver_pc:
  assumes "p < N" "p \<notin> a_corr s" "\<And>q. q \<in> G i \<Longrightarrow> (q,r,x) \<in> a_pc s"
  shows "bigA s (concat (map (\<lambda>q. [ADeliverPrecommit p q r x]) (ids i))) =
    Some (setl s p ((a_procs s p)\<lparr>l_pc := spread (G i) (r,x) (l_pc (a_procs s p))\<rparr>))"
  apply (rule abatch[where F="\<lambda>B. setl s p ((a_procs s p)\<lparr>l_pc :=
        spread B (r,x) (l_pc (a_procs s p))\<rparr>)"])
    apply (simp add: setl_def)
   apply simp
  using assms by (simp add: setl_def)

lemma lift_ADeliverPrecommit:
  "smallA s (ADeliverPrecommit i j r x) = Some t \<Longrightarrow>
   bigA (acopy E s) (concat (map (\<lambda>p. concat (map (\<lambda>q. [ADeliverPrecommit p q r x]) (ids j))) (ids i))) =
     Some (acopy E t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B
      (\<lambda>p. lc (E p) ((a_procs s i)\<lparr>l_pc := insert (j,r,x) (l_pc (a_procs s i))\<rparr>))
      (a_procs (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff split: if_splits)[1]
  apply (subst deliver_pc)
     apply (auto simp: a_lift_defs split: if_split_asm)
  done
lemma seat0 [simp]: "seat 0 = 0" by (simp add: seat_def)
lemmas lead_simp [simp] = leaders[simplified]

lemma leader_mem: "r < 6 \<Longrightarrow> leader r \<in> G i \<longleftrightarrow> rr4 r = i"
  by (simp add: leaders)

text \<open>A proposal that a corrupt seat signs for a round it leads is the same
  proposal signed by that round's leader, a corrupt member of the seat.\<close>

lemma lift_AByzProposal:
  "r < 6 \<Longrightarrow> rr4 r = i \<Longrightarrow> smallA s (AByzProposal i r v b) = Some t \<Longrightarrow>
   bigA (acopy E s) [AByzProposal (leader r) r v b] = Some (acopy E t)"
  by (auto simp: acopy_def split: if_split_asm)

definition spare :: "extra \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> extra" where
  "spare E i r = paint (G i)
    (\<lambda>p. if p = leader r then E p else insert (0,r) (E p)) E"

definition post :: "nat set \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> nat option \<Rightarrow> (nat \<times> nat \<times> bool \<times> nat option) set \<Rightarrow>
        (nat \<times> nat \<times> bool \<times> nat option) set" where
  "post B r v b P = (if leader r \<in> B then insert (leader r,r,v,b) P else P)"

lemma post_simps [simp]:
  "post {} r v b P = P"
  "r < 6 \<Longrightarrow> post (G i) r v b P = (if rr4 r = i then insert (leader r,r,v,b) P else P)"
  "post (insert p B) r v b P =
    (if leader r = p then insert (p,r,v,b) (post B r v b P) else post B r v b P)"
  by (auto simp: post_def leaders)

lemma spare_union: "insert t X \<union> Y = insert t (X \<union> Y)" by auto

lemma lift_AStart:
  "smallA s (AStart i v) = Some t \<Longrightarrow>
    bigA (acopy E s) (concat (map (\<lambda>p. [AStart p v]) (ids i))) =
      Some (acopy (spare E i 0) t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B
       (\<lambda>p. lc (spare E i 0 p) ((a_procs s i)\<lparr>l_started := True, l_round := 0, l_step := 0\<rparr>)) (a_procs (acopy E s)),
     a_props := post B 0 (case l_validV (a_procs s i) of None \<Rightarrow> v | Some w \<Rightarrow> w)
          (l_validR (a_procs s i)) (a_props (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff spare_def spare_union split: if_splits)[1]
  by (auto simp: a_lift_defs spare_def paint_def spare_union split: if_splits)

lemma lift_ATimeoutPrecommit:
  "r < 5 \<Longrightarrow> r = l_round (a_procs s i) \<Longrightarrow> smallA s (ATimeoutPrecommit i r v) = Some t \<Longrightarrow>
    bigA (acopy E s) (concat (map (\<lambda>p. [ATimeoutPrecommit p r v]) (ids i))) =
      Some (acopy (spare (paint (G i) (\<lambda>p. E p - {(2,r)}) E) i (r+1)) t)"
  apply (rule abatch[where F="\<lambda>B. (acopy E s)\<lparr>a_procs := paint B
       (\<lambda>p. lc (spare (paint (G i) (\<lambda>p. E p - {(2,r)}) E) i (r+1) p) ((a_procs s i)\<lparr>l_timers := l_timers (a_procs s i) - {(2,r)}, l_round := (r+1), l_step := 0\<rparr>)) (a_procs (acopy E s)),
     a_props := post B (r+1) (case l_validV (a_procs s i) of None \<Rightarrow> v | Some w \<Rightarrow> w)
          (l_validR (a_procs s i)) (a_props (acopy E s))\<rparr>"])
    apply simp
   apply (auto simp: acopy_def adefs paint_def fun_eq_iff spare_def spare_union split: if_splits)[1]
  by (auto simp: a_lift_defs spare_def paint_def spare_union split: if_splits)

end
end
