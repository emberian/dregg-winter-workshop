import Dsig.Logic.ModalMuParityBridge
import Dsig.Logic.WfsSingleProof
import Dsig.Tactics.StdAxioms

/-!
# The well-founded model as a fixpoint of alternation depth two

Atoms and rules of a ground program are the worlds of a Kripke frame. One
relation leads from an atom to its rules, one from a rule to its positive
premises, one from a rule to its negated atoms. The true atoms are a least
fixpoint around a greatest one, and the false atoms are the greatest fixpoint
at that value. The parity certificate of the formula and the single rank of
the program therefore decide the same atoms.
-/

namespace Dsig.Logic.FixpointUnification
open Dsig.Kripke Dsig.Logic.WfsDualRank Dsig.Logic.WfsSingleRank
open Dsig.Logic.ParitySinglePerm Dsig.Logic.ParitySinglePerm.Evaluation
open Dsig.Logic.ModalMuParityBridge
set_option autoImplicit false

/-- Worlds below `numAtoms` are atoms, the others are positions in the rule list. -/
def ruleFrame (P : GroundProgram) : KripkeFrame where
  numWorlds := P.numAtoms + P.rules.length
  numAgents := 3
  numProps := 0
  neighbors a w :=
    if a = 0 then
      if w < P.numAtoms then
        ((List.range P.rules.length).filter fun i => (P.rules.getD i default).head == w).map
          (P.numAtoms + ·)
      else []
    else if w < P.numAtoms then []
    else (List.range P.numAtoms).filter fun b =>
      if a = 1 then (P.rules.getD (w - P.numAtoms) default).pos.contains b
      else (P.rules.getD (w - P.numAtoms) default).neg.contains b
  valProp _ _ := false

/-- Every rule has a premise in the set, or a negated atom that `X` makes true. -/
def blockedBody (φ : ModalFormula) : ModalFormula :=
  .box 0 (.or (.dia 1 (.var 1)) (.dia 2 φ))
def trueBody : ModalFormula :=
  .dia 0 (.and (.box 1 (.var 0)) (.box 2 (.nu 1 (blockedBody (.var 0)))))
/-- `μX. ◇(□⁺X ∧ □⁻ νY. □(◇⁺Y ∨ ◇⁻X))`. -/
def trueFormula : ModalFormula := .mu 0 trueBody
/-- `νY. □(◇⁺Y ∨ ◇⁻ trueFormula)`. -/
def falseFormula : ModalFormula := .nu 1 (blockedBody trueFormula)

variable {P : GroundProgram}

theorem ruleFrame_wf (P : GroundProgram) : (ruleFrame P).WF := by
  intro a _ w _
  simp only [ruleFrame]
  split
  · split
    · refine ⟨?_, ?_⟩
      · refine List.Pairwise.map _ (fun x y (h : x ≠ y) => ?_) (List.nodup_range.filter _)
        omega
      · intro u hu
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
        have := List.mem_range.mp (List.mem_filter.mp hi).1
        omega
    · exact ⟨List.nodup_nil, by simp⟩
  · split
    · exact ⟨List.nodup_nil, by simp⟩
    · refine ⟨List.nodup_range.filter _, fun u hu => ?_⟩
      have := List.mem_range.mp (List.mem_filter.mp hu).1
      omega

theorem formulas_wf (P : GroundProgram) :
    trueFormula.WF (ruleFrame P) = true ∧ falseFormula.WF (ruleFrame P) = true := by
  constructor <;> rfl

private theorem rule_at {i : Nat} (hi : i < P.rules.length) :
    P.rules.getD i default ∈ P.rules := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

private theorem mem_rules {r : GroundRule} (h : r ∈ P.rules) :
    ∃ i, i < P.rules.length ∧ P.rules.getD i default = r := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact e⟩

/-- Quantifying over the first relation is quantifying over the rules of an atom. -/
private theorem mem_heads {a u : Nat} (ha : a < P.numAtoms) :
    u ∈ (ruleFrame P).neighbors 0 a ↔ ∃ i, i < P.rules.length ∧
      (P.rules.getD i default).head = a ∧ u = P.numAtoms + i := by
  simp only [ruleFrame, ↓reduceIte, ha, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨i, ⟨hi, h⟩, rfl⟩; exact ⟨i, hi, h, rfl⟩
  · rintro ⟨i, hi, h, rfl⟩; exact ⟨i, ⟨hi, h⟩, rfl⟩

private theorem mem_pos (hr : InRange P) {i b : Nat} (hi : i < P.rules.length) :
    b ∈ (ruleFrame P).neighbors 1 (P.numAtoms + i) ↔ b ∈ (P.rules.getD i default).pos := by
  have hn : ¬ P.numAtoms + i < P.numAtoms := by omega
  have hs : P.numAtoms + i - P.numAtoms = i := by omega
  simp only [ruleFrame, hn, hs, ↓reduceIte, Nat.one_ne_zero, List.mem_filter, List.mem_range,
    List.contains_iff_mem]
  exact ⟨And.right, fun h => ⟨(hr _ (rule_at hi)).2.1 b h, h⟩⟩

private theorem mem_neg (hr : InRange P) {i b : Nat} (hi : i < P.rules.length) :
    b ∈ (ruleFrame P).neighbors 2 (P.numAtoms + i) ↔ b ∈ (P.rules.getD i default).neg := by
  have hn : ¬ P.numAtoms + i < P.numAtoms := by omega
  have hs : P.numAtoms + i - P.numAtoms = i := by omega
  have h20 : ¬ (2 = 0) := by omega
  have h21 : ¬ (2 = 1) := by omega
  simp only [ruleFrame, hn, hs, h20, h21, ↓reduceIte, List.mem_filter, List.mem_range,
    List.contains_iff_mem]
  exact ⟨And.right, fun h => ⟨(hr _ (rule_at hi)).2.2 b h, h⟩⟩

private theorem atom_world {a : Nat} (ha : a < P.numAtoms) : a < (ruleFrame P).numWorlds := by
  simp only [ruleFrame]; omega
private theorem rule_world {i : Nat} (hi : i < P.rules.length) :
    P.numAtoms + i < (ruleFrame P).numWorlds := by
  simp only [ruleFrame]; omega

/-- One unfolding of the greatest fixpoint, read on the program. -/
private theorem blocked_iff (hr : InRange P) (env : VarEnv) (φ : ModalFormula) {a : Nat}
    (ha : a < P.numAtoms) :
    evalModal (ruleFrame P) env (blockedBody φ) a = true ↔
      ∀ r ∈ P.rules, r.head = a → (∃ b ∈ r.pos, env 1 b = true) ∨
        (∃ c ∈ r.neg, evalModal (ruleFrame P) env φ c = true) := by
  simp only [blockedBody, evalModal, atom_world ha, decide_true, Bool.true_and, List.all_eq_true,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · intro h r hm hh
    obtain ⟨i, hi, rfl⟩ := mem_rules hm
    rcases h _ ((mem_heads ha).mpr ⟨i, hi, hh, rfl⟩) with ⟨_, b, hb, _, hv⟩ | ⟨_, c, hc, hv⟩
    · exact .inl ⟨b, (mem_pos hr hi).mp hb, hv⟩
    · exact .inr ⟨c, (mem_neg hr hi).mp hc, hv⟩
  · intro h u hu
    obtain ⟨i, hi, hh, rfl⟩ := (mem_heads ha).mp hu
    rcases h _ (rule_at hi) hh with ⟨b, hb, hv⟩ | ⟨c, hc, hv⟩
    · exact .inl ⟨rule_world hi, b, (mem_pos hr hi).mpr hb,
        atom_world ((hr _ (rule_at hi)).2.1 b hb), hv⟩
    · exact .inr ⟨rule_world hi, c, (mem_neg hr hi).mpr hc, hv⟩

/-- The inner fixpoint is the greatest unfounded set at the value of `φ`. -/
private theorem unfounded_iff (hr : InRange P) (env : VarEnv) (φ : ModalFormula)
    (hw : (blockedBody φ).WF (ruleFrame P) = true) (T : AtomSet)
    (hφ : ∀ X c, c < P.numAtoms →
      evalModal (ruleFrame P) (updateVarEnv env 1 X) φ c = T c) {a : Nat} (ha : a < P.numAtoms) :
    evalModal (ruleFrame P) env (.nu 1 (blockedBody φ)) a = complGamma P T a := by
  have step (X : WorldPred) {a : Nat} (ha : a < P.numAtoms) :
      evalModal (ruleFrame P) (updateVarEnv env 1 X) (blockedBody φ) a = true ↔
        ∀ r ∈ P.rules, r.head = a → (∃ b ∈ r.pos, X b = true) ∨ (∃ c ∈ r.neg, T c = true) := by
    rw [blocked_iff hr _ φ ha]
    constructor <;> intro h r hm hh <;> rcases h r hm hh with ⟨b, hb, v⟩ | ⟨c, hc, v⟩
    · exact .inl ⟨b, hb, by simpa [updateVarEnv] using v⟩
    · exact .inr ⟨c, hc, by rwa [hφ X c ((hr r hm).2.2 c hc)] at v⟩
    · exact .inl ⟨b, hb, by simpa [updateVarEnv] using v⟩
    · exact .inr ⟨c, hc, by rwa [hφ X c ((hr r hm).2.2 c hc)]⟩
  obtain ⟨fix, great⟩ := iterTop_is_greatest_fixpoint
    (body_monotoneOn (ruleFrame P) (ruleFrame_wf P) env 1 _ hw)
  let Z := evalModal (ruleFrame P) env (.nu 1 (blockedBody φ))
  change EqPred _ Z _ at fix
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hz
    rw [complGamma_iff]
    refine ⟨ha, ?_⟩
    cases hg : gamma P T a with
    | false => rfl
    | true =>
      have sub : SubSet (gamma P T) (fun b => decide (b < P.numAtoms) && !Z b) := by
        apply gamma_least
        intro b hb
        obtain ⟨lt, r, hm, hh, hp, hn⟩ := reductTp_iff.mp hb
        simp only [lt, decide_true, Bool.true_and, Bool.not_eq_true']
        cases hZ : Z b with
        | false => rfl
        | true =>
          rw [fix b (atom_world lt)] at hZ
          rcases (step Z lt).mp hZ r hm hh with ⟨d, hd, v⟩ | ⟨c, hc, v⟩
          · have := hp d hd; simp [v] at this
          · rw [hn c hc] at v; cases v
      have := sub a hg
      simp only [ha, decide_true, Bool.true_and, Bool.not_eq_true'] at this
      exact absurd hz (by rw [show evalModal (ruleFrame P) env (.nu 1 (blockedBody φ)) a = false from this]; simp)
  · intro hc
    let S : WorldPred := fun b => decide (b < P.numAtoms) && complGamma P T b
    refine great S (fun b hb hs => ?_) a (atom_world ha) (by simp [S, ha, hc])
    obtain ⟨lt, hb'⟩ : b < P.numAtoms ∧ complGamma P T b = true := by simpa [S] using hs
    refine (step S lt).mpr fun r hm hh => ?_
    have hgb := (complGamma_iff.mp hb').2
    by_cases hneg : ∃ c ∈ r.neg, T c = true
    · exact .inr hneg
    by_cases hpos : ∃ d ∈ r.pos, S d = true
    · exact .inl hpos
    exfalso
    have : reductTp P T (gamma P T) b = true := by
      refine reductTp_iff.mpr ⟨lt, r, hm, hh, fun d hd => ?_, fun c hc => ?_⟩
      · cases hg : gamma P T d with
        | true => rfl
        | false =>
          have ld := (hr r hm).2.1 d hd
          exact absurd ⟨d, hd, by simp [S, ld, complGamma_iff.mpr ⟨ld, hg⟩]⟩ hpos
      · cases ht : T c with
        | false => rfl
        | true => exact absurd ⟨c, hc, ht⟩ hneg
    rw [gamma_fix P T b, hgb] at this
    cases this

private theorem box_iff (K : KripkeFrame) (env : VarEnv) (b : Nat) (φ : ModalFormula) {w : Nat}
    (hw : w < K.numWorlds) :
    evalModal K env (.box b φ) w = true ↔ ∀ u ∈ K.neighbors b w, evalModal K env φ u = true := by
  simp only [evalModal, hw, decide_true, Bool.true_and, List.all_eq_true]

private theorem and_iff (K : KripkeFrame) (env : VarEnv) (φ ψ : ModalFormula) (w : Nat) :
    evalModal K env (.and φ ψ) w = true ↔
      evalModal K env φ w = true ∧ evalModal K env ψ w = true := by
  simp only [evalModal, Bool.and_eq_true]

/-- One unfolding of the least fixpoint is the immediate consequence operator. -/
private theorem true_step (hr : InRange P) (env : VarEnv) (X : WorldPred) {a : Nat}
    (ha : a < P.numAtoms) :
    evalModal (ruleFrame P) (updateVarEnv env 0 X) trueBody a = tpOp P X (complGamma P X) a := by
  have inner {c : Nat} (hc : c < P.numAtoms) :
      evalModal (ruleFrame P) (updateVarEnv env 0 X) (.nu 1 (blockedBody (.var 0))) c =
        complGamma P X c := by
    refine unfounded_iff hr _ (.var 0) rfl X (fun Y d hd => ?_) hc
    simp [evalModal, atom_world hd, updateVarEnv]
  apply Bool.eq_iff_iff.mpr
  rw [tpOp_iff]
  unfold trueBody
  rw [evalModal]
  simp only [atom_world ha, decide_true, Bool.true_and, List.any_eq_true, ha, true_and]
  constructor
  · rintro ⟨u, hu, hv⟩
    obtain ⟨i, hi, hh, rfl⟩ := (mem_heads ha).mp hu
    rw [and_iff, box_iff _ _ _ _ (rule_world hi), box_iff _ _ _ _ (rule_world hi)] at hv
    refine ⟨_, rule_at hi, hh, fun b hb => ?_, fun c hc => ?_⟩
    · have := hv.1 b ((mem_pos hr hi).mpr hb)
      simpa [evalModal, updateVarEnv, atom_world ((hr _ (rule_at hi)).2.1 b hb)] using this
    · rw [← inner ((hr _ (rule_at hi)).2.2 c hc)]
      exact hv.2 c ((mem_neg hr hi).mpr hc)
  · rintro ⟨r, hm, hh, hp, hn⟩
    obtain ⟨i, hi, rfl⟩ := mem_rules hm
    refine ⟨_, (mem_heads ha).mpr ⟨i, hi, hh, rfl⟩, ?_⟩
    rw [and_iff, box_iff _ _ _ _ (rule_world hi), box_iff _ _ _ _ (rule_world hi)]
    refine ⟨fun b hb => ?_, fun c hc => ?_⟩
    · have hb' := (mem_pos hr hi).mp hb
      simp [evalModal, updateVarEnv, atom_world ((hr _ hm).2.1 b hb'), hp b hb']
    · have hc' := (mem_neg hr hi).mp hc
      rw [inner ((hr _ hm).2.2 c hc')]
      exact hn c hc'

private theorem complGamma_anti {S T : AtomSet} (h : SubSet S T) :
    SubSet (complGamma P S) (complGamma P T) := by
  intro a ha
  obtain ⟨lt, hg⟩ := complGamma_iff.mp ha
  refine complGamma_iff.mpr ⟨lt, ?_⟩
  cases ht : gamma P T a with
  | false => rfl
  | true => rw [gamma_anti P h a ht] at hg; cases hg

private theorem true_value (hr : InRange P) (env : VarEnv) {a : Nat} (ha : a < P.numAtoms) :
    evalModal (ruleFrame P) env trueFormula a = wfsT P a := by
  obtain ⟨fix, least⟩ := iterBot_is_least_fixpoint
    (body_monotoneOn (ruleFrame P) (ruleFrame_wf P) env 0 trueBody rfl)
  let S : AtomSet := fun b => decide (b < P.numAtoms) && evalModal (ruleFrame P) env trueFormula b
  have key {X Y : WorldPred} (h : ∀ b, b < P.numAtoms → X b = Y b) {b : Nat}
      (hb : b < P.numAtoms) : tpOp P X (complGamma P X) b = tpOp P Y (complGamma P Y) b := by
    have cg : complGamma P X = complGamma P Y := by
      have g : ∀ k c, reductStage P X k c = reductStage P Y k c := by
        intro k
        induction k with
        | zero => intro c; rfl
        | succ k ih =>
          intro c
          apply Bool.eq_iff_iff.mpr
          simp only [reductStage, reductTp_iff]
          constructor <;> rintro ⟨l, r, hm, hh, p, q⟩ <;>
            refine ⟨l, r, hm, hh, fun d hd => ?_, fun d hd => ?_⟩
          · rw [← ih]; exact p d hd
          · rw [← h d ((hr r hm).2.2 d hd)]; exact q d hd
          · rw [ih]; exact p d hd
          · rw [h d ((hr r hm).2.2 d hd)]; exact q d hd
      funext c
      simp only [complGamma, gamma, g]
    apply Bool.eq_iff_iff.mpr
    simp only [tpOp_iff, cg]
    constructor <;> rintro ⟨l, r, hm, hh, p, q⟩ <;> refine ⟨l, r, hm, hh, fun d hd => ?_, q⟩
    · rw [← h d ((hr r hm).2.1 d hd)]; exact p d hd
    · rw [h d ((hr r hm).2.1 d hd)]; exact p d hd
  have Sfix : ∀ b, b < P.numAtoms → S b = tpOp P S (complGamma P S) b := by
    intro b hb
    have e : S b = evalModal (ruleFrame P) env trueFormula b := by simp [S, hb]
    rw [e]
    refine (fix b (atom_world hb)).trans ((true_step hr env _ hb).trans (key (fun c hc => ?_) hb))
    simp only [S, hc, decide_true, Bool.true_and]; rfl
  have up : ∀ k, SubSet (wfsIter P k).1 S ∧ SubSet (wfsIter P k).2 (complGamma P S) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    | succ k ih =>
      refine ⟨fun b hb => ?_, complGamma_anti ih.1⟩
      have lt := (tpOp_iff.mp hb).1
      rw [Sfix b lt]
      exact tpOp_mono P ih.1 ih.2 b hb
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    let R : WorldPred := fun w => if w < P.numAtoms then wfsT P w else true
    have := least R (fun b _ hb => ?_) a (atom_world ha) h
    · simpa [R, ha] using this
    · by_cases lt : b < P.numAtoms
      · simp only [R, lt, ↓reduceIte]
        rw [true_step hr env R lt, key (Y := wfsT P) (fun c hc => by simp [R, hc]) lt] at hb
        rw [← wfs_fix_T P b, show wfsF P = complGamma P (wfsT P) from
          (funext (wfs_fix_F P)).symm]
        exact hb
      · simp [R, lt]
  · intro h
    have := (up P.numAtoms).1 a h
    simpa [S, ha] using this

/-- **The well-founded model is a fixpoint of alternation depth two.** The
outer variable of `trueFormula` occurs below the inner greatest fixpoint. -/
theorem wfs_modal (hr : InRange P) {a : Nat} (ha : a < P.numAtoms) :
    (evalModal (ruleFrame P) emptyVarEnv trueFormula a = true ↔ wfsT P a = true) ∧
    (evalModal (ruleFrame P) emptyVarEnv falseFormula a = true ↔ wfsF P a = true) := by
  refine ⟨by rw [true_value hr _ ha], ?_⟩
  have := unfounded_iff hr emptyVarEnv trueFormula rfl (wfsT P)
    (fun X c hc => true_value hr _ hc) ha
  rw [show evalModal (ruleFrame P) emptyVarEnv falseFormula a = complGamma P (wfsT P) a from this,
    wfs_fix_F P a]

/-- The outer variable is free in the inner greatest fixpoint. -/
theorem formula_alternates :
    trueFormula = .mu 0 (.dia 0 (.and (.box 1 (.var 0)) (.box 2 (.nu 1 (blockedBody (.var 0)))))) ∧
    0 ∈ (ModalFormula.nu 1 (blockedBody (.var 0))).freeVars ∧
    formulaSize trueFormula = 13 ∧ formulaSize falseFormula = 19 := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  decide

/-- Number of literal occurrences. -/
def literals (P : GroundProgram) : Nat := (P.rules.map fun r => r.pos.length + r.neg.length).sum

private theorem sum_heads {α : Type} (f : α → Nat) (N : Nat) : ∀ L : List α,
    ((List.range N).flatMap fun w => L.filter fun x => f x == w).length ≤ L.length
  | [] => by
    rw [show ((List.range N).flatMap fun w => ([] : List α).filter fun x => f x == w) = [] from
      List.flatMap_eq_nil_iff.mpr fun _ _ => rfl]
    exact Nat.le_refl _
  | x :: xs => by
    have ih := sum_heads f N xs
    have split : ∀ M, ((List.range M).flatMap fun w => (x :: xs).filter fun y => f y == w).length =
        ((List.range M).flatMap fun w => xs.filter fun y => f y == w).length +
          if f x < M then 1 else 0 := by
      intro M
      induction M with
      | zero => simp
      | succ M im =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.length_append,
          List.length_append, im]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, beq_iff_eq]
        by_cases h : f x = M
        · simp [h]; omega
        · have : (f x < M + 1) ↔ f x < M := by omega
          simp only [h, ↓reduceIte, this]; omega
    rw [split]
    simp only [List.length_cons]
    split <;> omega

private theorem sum_bodies (n : Nat) (g : Nat → List Nat) (N : Nat) :
    ((List.range N).flatMap fun i => (List.range n).filter fun b => (g i).contains b).length ≤
      ((List.range N).map fun i => (g i).length).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    have one : ((List.range n).filter fun b => (g N).contains b).length ≤ (g N).length :=
      Dsig.Piop.nodup_sublist_len_le _ _ (List.nodup_range.filter _) fun b hb => by
        simpa using (List.mem_filter.mp hb).2
    rw [List.range_succ, List.flatMap_append, List.map_append, List.length_append, List.sum_append]
    simpa using Nat.add_le_add ih one

/-- The frame is linear in the program. -/
theorem frame_size (P : GroundProgram) :
    frameSize (ruleFrame P) ≤ P.numAtoms + 2 * P.rules.length + literals P := by
  let n := P.numAtoms
  let m := P.rules.length
  let R := fun i => P.rules.getD i default
  have split (a : Nat) : ((worlds (ruleFrame P)).flatMap ((ruleFrame P).neighbors a)).length =
      ((List.range n).flatMap ((ruleFrame P).neighbors a)).length +
        ((List.range m).flatMap fun i => (ruleFrame P).neighbors a (n + i)).length := by
    change ((List.range (n + m)).flatMap _).length = _
    rw [List.range_add, List.flatMap_append, List.length_append, List.flatMap_map]
  have a0 : ((worlds (ruleFrame P)).flatMap ((ruleFrame P).neighbors 0)).length ≤ m := by
    rw [split]
    have l : ((List.range n).flatMap ((ruleFrame P).neighbors 0)).length =
        ((List.range n).flatMap fun w => (List.range m).filter fun i => (R i).head == w).length := by
      simp only [List.length_flatMap]
      congr 1
      apply List.map_congr_left
      intro w hw
      simp [ruleFrame, List.mem_range.mp hw, n, m, R]
    have r : ((List.range m).flatMap fun i => (ruleFrame P).neighbors 0 (n + i)).length = 0 := by
      rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
      intro i _
      have h : ¬ P.numAtoms + i < P.numAtoms := by omega
      simp only [ruleFrame, n, h, ↓reduceIte]
    have := sum_heads (fun i => (R i).head) n (List.range m)
    rw [List.length_range] at this
    omega
  have body (a : Nat) (h : a ≠ 0) (g : Nat → List Nat)
      (e : ∀ i, (ruleFrame P).neighbors a (n + i) = (List.range n).filter fun b => (g i).contains b) :
      ((worlds (ruleFrame P)).flatMap ((ruleFrame P).neighbors a)).length ≤
        ((List.range m).map fun i => (g i).length).sum := by
    rw [split]
    have l : ((List.range n).flatMap ((ruleFrame P).neighbors a)).length = 0 := by
      rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
      intro w hw
      simp [ruleFrame, h, List.mem_range.mp hw, n]
    rw [l, Nat.zero_add]
    simp only [e]
    exact sum_bodies n g m
  have a1 := body 1 (by omega) (fun i => (R i).pos) (fun i => by
    have h : ¬ P.numAtoms + i < P.numAtoms := by omega
    simp [ruleFrame, n, R, h])
  have a2 := body 2 (by omega) (fun i => (R i).neg) (fun i => by
    have h : ¬ P.numAtoms + i < P.numAtoms := by omega
    simp [ruleFrame, n, R, h])
  have lit : ((List.range m).map fun i => (R i).pos.length).sum +
      ((List.range m).map fun i => (R i).neg.length).sum = literals P := by
    have rl : (List.range m).map R = P.rules := by
      apply List.ext_getElem
      · simp [m]
      · intro i h _
        simp only [List.length_map, List.length_range] at h
        simp [R, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    have add : ∀ L : List Nat, (L.map fun i => (R i).pos.length).sum +
        (L.map fun i => (R i).neg.length).sum =
        ((L.map R).map fun r => r.pos.length + r.neg.length).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; omega
    rw [add, rl]; rfl
  have total : frameSize (ruleFrame P) = n + m +
      (((worlds (ruleFrame P)).flatMap ((ruleFrame P).neighbors 0)).length +
       ((worlds (ruleFrame P)).flatMap ((ruleFrame P).neighbors 1)).length +
       ((worlds (ruleFrame P)).flatMap ((ruleFrame P).neighbors 2)).length) := by
    change n + m + ((List.range 3).flatMap _).length = _
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    omega
  rw [total]
  omega

/-- **One order at depth two.** The two formulas have parity certificates that a
linear check accepts, and every accepted one decides the true, respectively the
false, atoms of the well-founded model. -/
theorem wfs_parity_certification (hr : InRange P) {a : Nat} (ha : a < P.numAtoms) :
    let G := evalParityGame (ruleFrame P) trueFormula
    let H := evalParityGame (ruleFrame P) falseFormula
    let size := P.numAtoms + 2 * P.rules.length + literals P
    (∃ C, checkParitySinglePerm G C = true) ∧ (∃ D, checkParitySinglePerm H D = true) ∧
    (∀ C, checkParitySinglePerm G C = true → (C.w a = false ↔ wfsT P a = true) ∧
      (checkParitySinglePermCounted G C).2 ≤ 195 * size) ∧
    (∀ D, checkParitySinglePerm H D = true → (D.w a = false ↔ wfsF P a = true) ∧
      (checkParitySinglePermCounted H D).2 ≤ 285 * size) := by
  have t := modal_evalModal_certification (ruleFrame_wf P) (formulas_wf P).1 (atom_world ha)
  have f := modal_evalModal_certification (ruleFrame_wf P) (formulas_wf P).2 (atom_world ha)
  have s := frame_size P
  rw [formula_alternates.2.2.1] at t
  rw [formula_alternates.2.2.2] at f
  refine ⟨t.1, f.1, fun C h => ⟨(t.2 C h).1.trans (wfs_modal hr ha).1, ?_⟩,
    fun D h => ⟨(f.2 D h).1.trans (wfs_modal hr ha).2, ?_⟩⟩
  · exact Nat.le_trans (t.2 C h).2 (Nat.mul_le_mul_left _ s)
  · exact Nat.le_trans (f.2 D h).2 (Nat.mul_le_mul_left _ s)

/-- The certificate with intervals and the certificate without them agree on
every program: both name the same true and the same false atoms. -/
theorem certificates_agree (hr : InRange P) {t f : AtomSet} {k : Nat → Nat}
    (cert : SingleRankCert P t f k) {C D : SinglePermCert}
    (hC : checkParitySinglePerm (evalParityGame (ruleFrame P) trueFormula) C = true)
    (hD : checkParitySinglePerm (evalParityGame (ruleFrame P) falseFormula) D = true)
    {a : Nat} (ha : a < P.numAtoms) :
    (t a = true ↔ C.w a = false) ∧ (f a = true ↔ D.w a = false) := by
  have m := (wfsSingleRank_iff hr t f).mp ⟨k, cert⟩
  have p := wfs_parity_certification hr ha
  rw [m.1 a, m.2 a]
  exact ⟨(p.2.2.1 C hC).1.symm, (p.2.2.2 D hD).1.symm⟩

#assert_std_axioms wfs_modal formula_alternates frame_size wfs_parity_certification certificates_agree

end Dsig.Logic.FixpointUnification
