import PanZk.ZkHol.RuleCheck

/-!
# Soundness of the proof-DAG checker

`zkHolDag_sound_implies_deriv`: every step of an accepted DAG is a derivable sequent,
`Deriv (axsOf D) hyps concl`, of the HOL proof system whose soundness is `deriv_sound`.
`zkHolDag_exports_sound` is the same for the public sequent a DAG exports, and
`zkHolDag_exports_true` carries it to truth in every model of a closed class satisfying the
axioms (`SeqTrue`); with no axioms that is every standard model.

The teeth at the end are checked by evaluating the checker in the kernel (`decide`): an honest
β-reduction DAG is accepted, and the same DAG with a self-referential premise, or with a bound
variable row whose stored range is spoofed to `0`, is rejected. The general teeth say that no
locally checked memo row can certify a variable free of itself, and that every premise of an
accepted step is an earlier step.
-/

namespace PanZk.ZkHol

open PanZk.OpenTheory
open PanZk.HolMeta

/-- `trans` from `refl`, `appThm` and `eqMp`. -/
theorem deriv_trans {axs : List (List Term × Term)} {h₁ h₂ : List Term} {l m r : Term}
    {α : HolType} (d₁ : Deriv axs h₁ (semEqTerm l m α)) (d₂ : Deriv axs h₂ (semEqTerm m r α)) :
    Deriv axs (([] ++ h₂) ++ h₁) (semEqTerm l r α) := by
  obtain ⟨⟨w⟩, _⟩ := deriv_wt d₁
  obtain ⟨_, ⟨wl⟩, _⟩ := wt_semEq_inv w
  have wa : Wt [] (Term.mk 0 (.app (Term.mk 0 (.const eqName .undef
      (arrowAt 0 α (arrowAt 0 α (boolAt 0))))) l (arrowAt 0 α (boolAt 0))))
      (arrowAt 0 α (boolAt 0)) :=
    Wt.app [] _ l α _ 0 0 (wtEqConst [] α) wl
  have dr := Deriv.refl (axs := axs) _ _ ⟨wa⟩
  have da := Deriv.appThm _ _ _ _ _ _ α (boolAt 0) dr d₂
  exact Deriv.eqMp _ _ _ _ da d₁

/-- The two premises of `betaConv` from the typing of its conclusion. -/
theorem beta_inv {B Cod : HolType} {Body Arg : Term}
    (w : Wt [] (mkAppT (mkAbsT B Body Cod) Arg Cod) Cod) :
    Nonempty (Wt [B] Body Cod) ∧ Nonempty (Wt [] Arg B) := by
  unfold mkAppT mkAbsT at w
  cases w with
  | app _ _ _ dom _ iArr _ wf wa =>
    cases wf with
    | abs _ _ _ cod' _ _ wb => exact ⟨⟨wb⟩, ⟨wa⟩⟩

section
variable {D : Dag}

theorem checkDag_parts (h : checkDag D = true) :
    baseOk D.w = true ∧ ∀ k s, D.steps[k]? = some s → stepOk D k s = true := by
  unfold checkDag at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun k s hs => ?_⟩
  have := h.2 k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hs).1)
  rw [hs] at this
  exact this

theorem stepAt_of {k : Nat} {s : Step} (hs : D.steps[k]? = some s) : stepAt D k = s := by
  simp [stepAt, hs]

theorem obD_at {p K s e c d : Nat} (h : obD D p K s e c d = true) :
    ∃ q, D.w.memo[p]? = some q ∧ q.kind = K ∧ q.src = s ∧ q.env = e ∧ q.cut = c ∧ q.dst = d := by
  unfold obD at h
  split at h
  · next q hq =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨q, hq, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · simp at h

theorem obN_at {p K s e c : Nat} (h : obN D p K s e c = true) :
    ∃ q, D.w.memo[p]? = some q ∧ q.kind = K ∧ q.src = s ∧ q.env = e ∧ q.cut = c ∧
      q.dst = q.dst := by
  unfold obN at h
  split at h
  · next q hq =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨q, hq, h.1.1.1, h.1.1.2, h.1.2, h.2, rfl⟩
  · simp at h

theorem obN_sem (hB : baseOk D.w = true) {p K s e c : Nat} (h : obN D p K s e c = true) :
    ∃ d, Sem D.w K s e c d := by
  obtain ⟨hA, hT, hE, hM, hC⟩ := baseOk_parts hB
  obtain ⟨q, hq, h1, h2, h3, h4, _⟩ := obN_at h
  exact ⟨q.dst, memo_at hA hT hE hM hC ⟨q, hq, h1, h2, h3, h4, rfl⟩⟩

theorem obD_sem (hB : baseOk D.w = true) {p K s e c d : Nat} (h : obD D p K s e c d = true) :
    Sem D.w K s e c d := by
  obtain ⟨hA, hT, hE, hM, hC⟩ := baseOk_parts hB
  exact memo_at hA hT hE hM hC (obD_at h)

/-- A `kind 8` row with no exception: the first list is contained in the second. -/
theorem sub_of_obN (hB : baseOk D.w = true) {p a b : Nat} (h : obN D p 8 a b 0 = true) :
    ∀ y, y ∈ decL D.w.ar D.w.tb a → y ∈ decL D.w.ar D.w.tb b := by
  obtain ⟨d, hs⟩ := obN_sem hB h
  simp only [Sem] at hs
  intro y hy
  rcases hs y hy with ⟨hc, _⟩ | hm
  · exact absurd rfl hc
  · exact hm

/-- **Soundness of the checker.** Every step of an accepted DAG is derivable from the axioms. -/
theorem zkHolDag_sound_implies_deriv (h : checkDag D = true) :
    ∀ (k : Nat) (s : Step), D.steps[k]? = some s →
      Deriv (axsOf D) (decL D.w.ar D.w.tb s.hyps) (decTm D.w.ar D.w.tb s.concl) := by
  obtain ⟨hB, hS⟩ := checkDag_parts h
  obtain ⟨hA, hT, hE, hM, hC⟩ := baseOk_parts hB
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro s hs
    have hok := hS k s hs
    unfold stepOk at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨htm, hbool⟩, hrng⟩, _⟩, hrule⟩ := hok
    have hcB : IsBool ((decTm D.w.ar D.w.tb) s.concl) := isBool_row hA hT hM hC htm hbool hrng
    have hHB : ∀ y, y ∈ (decL D.w.ar D.w.tb s.hyps) → IsBool y := decL_isBool hA hT hM hC s.hyps
    have wk : ∀ {R : List Term}, Deriv (axsOf D) R ((decTm D.w.ar D.w.tb) s.concl) → (∀ y, y ∈ R → y ∈ (decL D.w.ar D.w.tb s.hyps)) →
        Deriv (axsOf D) (decL D.w.ar D.w.tb s.hyps) ((decTm D.w.ar D.w.tb) s.concl) :=
      fun d hsub => Deriv.weaken _ _ _ d hsub hHB
    have prem : ∀ p, p < k → Deriv (axsOf D) (decL D.w.ar D.w.tb (stepAt D p).hyps)
        ((decTm D.w.ar D.w.tb) (stepAt D p).concl) := by
      intro p hp
      cases hq : D.steps[p]? with
      | none =>
        have : p < D.steps.length := Nat.lt_trans hp (List.getElem?_eq_some_iff.mp hs).1
        rw [List.getElem?_eq_getElem this] at hq
        exact absurd hq (by simp)
      | some sp =>
        rw [stepAt_of hq]
        exact ih p hp sp hq
    unfold ruleOk at hrule
    match hr : s.rule with
    | 0 =>
      simp only [hr] at hrule
      split at hrule
      · next l r α he =>
        rw [beq_iff_eq] at hrule
        subst hrule
        have hc := eqParts_dec hA hT he
        have hb := hcB
        rw [hc] at hb ⊢
        obtain ⟨w⟩ := hb
        obtain ⟨_, ⟨wl⟩, _⟩ := wt_semEq_inv w
        exact Deriv.weaken _ _ _ (Deriv.refl _ _ ⟨wl⟩) (fun y hy => by simp at hy) hHB
      · simp at hrule
    | 1 =>
      simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hrule
      obtain ⟨⟨hp0, hp1⟩, hrest⟩ := hrule
      split at hrest
      · next l m α m2 r α2 l2 r2 α3 he0 he1 he =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest
        obtain ⟨⟨⟨⟨⟨⟨hm, hα⟩, hl⟩, hrr⟩, hα3⟩, hs0⟩, hs1⟩ := hrest
        subst hm hα hl hrr hα3
        have d0 := prem _ hp0
        have d1 := prem _ hp1
        rw [eqParts_dec hA hT he0] at d0
        rw [eqParts_dec hA hT he1] at d1
        rw [eqParts_dec hA hT he]
        refine Deriv.weaken _ _ _ (deriv_trans d0 d1) ?_ hHB
        intro y hy
        simp only [List.nil_append, List.mem_append] at hy
        rcases hy with hy | hy
        · exact sub_of_obN hB hs1 y hy
        · exact sub_of_obN hB hs0 y hy
      · simp at hrest
    | 2 =>
      simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hrule
      obtain ⟨⟨hp0, hp1⟩, hrest⟩ := hrule
      split at hrest
      · next f g φ x y a2 L R b2 he0 he1 he =>
        split at hrest
        · next n a b hφ =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨⟨⟨⟨⟨⟨hn, ha⟩, hb⟩, hL⟩, hR⟩, hs0⟩, hs1⟩ := hrest
          subst hn ha hb
          have d0 := prem _ hp0
          have d1 := prem _ hp1
          rw [eqParts_dec hA hT he0, decTy_arrow hA hT hφ] at d0
          rw [eqParts_dec hA hT he1] at d1
          rw [eqParts_dec hA hT he, decTm_app_ok hA hL, decTm_app_ok hA hR]
          refine Deriv.weaken _ _ _ (Deriv.appThm _ _ _ _ _ _ _ _ d0 d1) ?_ hHB
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact sub_of_obN hB hs0 z hz
          · exact sub_of_obN hB hs1 z hz
        · simp at hrest
      · simp at hrest
    | 3 =>
      simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hrule
      obtain ⟨hp0, hrest⟩ := hrule
      split at hrest
      · next vn vty l r α L R β hv he0 he =>
        split at hrest
        · next t1 bl β1 t2 br β2 hL hR =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hβ, h1⟩, h2⟩, h3⟩, h4⟩, hc1⟩, hc2⟩, hnf⟩, hsub⟩ := hrest
          rw [h1, h3] at hL
          rw [h2, h4] at hR
          have d0 := prem _ hp0
          rw [eqParts_dec hA hT he0] at d0
          have sc1 := obD_sem hB hc1 vn vty hv
          have sc2 := obD_sem hB hc2 vn vty hv
          obtain ⟨_, snf⟩ := obN_sem hB hnf
          have hfree := snf vn vty hv
          have da := Deriv.absThm _ _ _ _ _ _ d0 hfree
          have hβd := decTy_arrow hA hT hβ
          have hcd : (decTm D.w.ar D.w.tb) s.concl = semEqTerm
              (mkAbsT (decTy D.w.ar D.w.tb vty)
                (closeFv 0 (nameAt D.w.tb vn) (decTy D.w.ar D.w.tb vty) ((decTm D.w.ar D.w.tb) l))
                (decTy D.w.ar D.w.tb α))
              (mkAbsT (decTy D.w.ar D.w.tb vty)
                (closeFv 0 (nameAt D.w.tb vn) (decTy D.w.ar D.w.tb vty) ((decTm D.w.ar D.w.tb) r))
                (decTy D.w.ar D.w.tb α))
              (arrowAt 0 (decTy D.w.ar D.w.tb vty) (decTy D.w.ar D.w.tb α)) := by
            show decTm D.w.ar D.w.tb s.concl = _
            rw [eqParts_dec hA hT he, decTm_abs_ok hA hL, decTm_abs_ok hA hR, hβd]
            rw [sc1, sc2]
            rfl
          rw [hcd]
          refine Deriv.weaken _ _ _ da (sub_of_obN hB hsub) hHB
        · simp at hrest
      · simp at hrest
    | 4 =>
      simp only [hr] at hrule
      split at hrule
      · next L res cod he =>
        split at hrule
        · next ab arg cod' hL =>
          split at hrule
          · next bty body φ hab =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hrule
            obtain ⟨⟨hcod, hφ⟩, hsb⟩ := hrule
            subst hcod
            have ssb := obD_sem hB hsb
            simp only [Sem] at ssb
            have hcd : (decTm D.w.ar D.w.tb) s.concl = semEqTerm
                (mkAppT (mkAbsT (decTy D.w.ar D.w.tb bty) ((decTm D.w.ar D.w.tb) body) (decTy D.w.ar D.w.tb cod'))
                  ((decTm D.w.ar D.w.tb) arg) (decTy D.w.ar D.w.tb cod'))
                (termSubst 0 ((decTm D.w.ar D.w.tb) arg) ((decTm D.w.ar D.w.tb) body)) (decTy D.w.ar D.w.tb cod') := by
              show decTm D.w.ar D.w.tb s.concl = _
              rw [eqParts_dec hA hT he, decTm_app_ok hA hL, decTm_abs_ok hA hab,
                decTy_arrow hA hT hφ, ssb]
              rfl
            have hb := hcB
            rw [hcd] at hb ⊢
            obtain ⟨w⟩ := hb
            obtain ⟨_, ⟨wL⟩, _⟩ := wt_semEq_inv w
            obtain ⟨wb, wa⟩ := beta_inv wL
            exact Deriv.weaken _ _ _ (Deriv.beta _ _ _ _ wb wa) (fun y hy => by simp at hy) hHB
          · simp at hrule
        · simp at hrule
      · simp at hrule
    | 5 =>
      simp only [hr] at hrule
      obtain ⟨_, hm⟩ := obN_sem hB hrule
      exact wk (Deriv.assume _ hcB) (fun y hy => by
        rcases List.mem_singleton.mp hy with rfl
        exact hm)
    | 6 =>
      simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hrule
      obtain ⟨⟨hp0, hp1⟩, hrest⟩ := hrule
      split at hrest
      · next l r α he0 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest
        obtain ⟨⟨⟨⟨hα, hl⟩, hrc⟩, hs0⟩, hs1⟩ := hrest
        have d0 := prem _ hp0
        have d1 := prem _ hp1
        rw [eqParts_dec hA hT he0, decTy_bool hT hα, hl, hrc] at d0
        refine wk (Deriv.eqMp _ _ _ _ d0 d1) ?_
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact sub_of_obN hB hs0 z hz
        · exact sub_of_obN hB hs1 z hz
      · simp at hrest
    | 7 =>
      simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hrule
      obtain ⟨⟨hp0, hp1⟩, hrest⟩ := hrule
      split at hrest
      · next t u β he =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest
        obtain ⟨⟨⟨⟨ht, hu⟩, hβ⟩, hs0⟩, hs1⟩ := hrest
        subst ht hu
        have d0 := prem _ hp0
        have d1 := prem _ hp1
        obtain ⟨_, sub0⟩ := obN_sem hB hs0
        obtain ⟨_, sub1⟩ := obN_sem hB hs1
        simp only [Sem] at sub0 sub1
        rw [eqParts_dec hA hT he, decTy_bool hT hβ]
        refine Deriv.weaken _ _ _ (Deriv.deduct _ _ _ _ d0 d1) ?_ hHB
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · obtain ⟨hz, hne⟩ := List.mem_filter.mp hz
          rcases sub0 z hz with ⟨_, he'⟩ | hm
          · simp only [Nat.add_sub_cancel] at he'
            exact absurd he' (by simpa using hne)
          · exact hm
        · obtain ⟨hz, hne⟩ := List.mem_filter.mp hz
          rcases sub1 z hz with ⟨_, he'⟩ | hm
          · simp only [Nat.add_sub_cancel] at he'
            exact absurd he' (by simpa using hne)
          · exact hm
      · simp at hrest
    | 8 =>
      simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hrule
      obtain ⟨⟨hp0, hc⟩, hh⟩ := hrule
      have d0 := prem _ hp0
      have sc := obD_sem hB hc
      have sh := obD_sem hB hh
      simp only [Sem] at sc sh
      rw [sc]
      refine Deriv.weaken _ _ _ (Deriv.instTm _ _ _ d0) ?_ hHB
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      simpa [mapMode] using sh x hx
    | 9 =>
      simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hrule
      obtain ⟨⟨hp0, hc⟩, hh⟩ := hrule
      have d0 := prem _ hp0
      have sc := obD_sem hB hc
      have sh := obD_sem hB hh
      simp only [Sem] at sc sh
      rw [sc]
      refine Deriv.weaken _ _ _ (Deriv.instTy _ _ _ d0) ?_ hHB
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      simpa [mapMode] using sh x hx
    | 10 =>
      simp only [hr] at hrule
      split at hrule
      · next ah ac hax =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hrule
        obtain ⟨hac, hs0⟩ := hrule
        have hmem : (decL D.w.ar D.w.tb ah, decTm D.w.ar D.w.tb ac) ∈ axsOf D := by
          unfold axsOf
          exact List.mem_map.mpr ⟨(ah, ac), List.mem_of_getElem? hax, rfl⟩
        have hcB' : IsBool (decTm D.w.ar D.w.tb ac) := by rw [hac]; exact hcB
        have d := Deriv.ax _ _ hmem hcB' (decL_isBool hA hT hM hC ah)
        rw [hac] at d
        exact wk d (sub_of_obN hB hs0)
      · simp at hrule
    | n + 11 =>
      simp only [hr] at hrule <;> exact absurd hrule (by simp)

/-- The public sequent of an accepted DAG is derivable. -/
theorem zkHolDag_exports_sound {hyps concl : Nat} (h : exports D hyps concl = true) :
    Deriv (axsOf D) (decL D.w.ar D.w.tb hyps) (decTm D.w.ar D.w.tb concl) := by
  unfold exports at h
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hc, s, hs, rfl, rfl⟩ := h
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hs
  exact zkHolDag_sound_implies_deriv hc k s hk

/-- The public sequent of an accepted DAG holds in every model of a closed class whose members
satisfy the axioms. -/
theorem zkHolDag_exports_true (C : MClass) {hyps concl : Nat} (h : exports D hyps concl = true)
    (hax : ∀ M, C.mem M → ∀ hs c, (hs, c) ∈ axsOf D → SeqTrue M hs c) :
    ∀ M, C.mem M → SeqTrue M (decL D.w.ar D.w.tb hyps) (decTm D.w.ar D.w.tb concl) :=
  deriv_sound C hax (zkHolDag_exports_sound h)

/-- With an empty axiom table, the public sequent holds in every standard model. -/
theorem zkHolDag_exports_true_pure {hyps concl : Nat} (h : exports D hyps concl = true)
    (hax : D.axs = []) (M : Model) :
    SeqTrue M (decL D.w.ar D.w.tb hyps) (decTm D.w.ar D.w.tb concl) := by
  have d := zkHolDag_exports_sound h
  have : axsOf D = [] := by simp [axsOf, hax]
  rw [this] at d
  exact deriv_sound_pure d M

/-!
## Teeth
-/

/-- Every premise of an accepted step is an earlier step: a cyclic premise is rejected. -/
theorem tooth_premise_earlier {k : Nat} {s : Step} (h : stepOk D k s = true)
    (hr : s.rule ∈ [R_TRANS, R_APP, R_ABS, R_EQMP, R_DEDUCT, R_SUBST, R_INST]) : s.p0 < k := by
  unfold stepOk ruleOk at h
  simp only [Bool.and_eq_true] at h
  have h' := h.2
  simp only [R_TRANS, R_APP, R_ABS, R_EQMP, R_DEDUCT, R_SUBST, R_INST, List.mem_cons,
    List.mem_nil_iff, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr <;>
    simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at h' <;>
    first | exact h'.1.1 | exact h'.1.1.1 | exact h'.1

end

/-- No locally checked memo row certifies a free variable absent from itself, so an `absThm`
step whose hypotheses mention the abstracted variable has no valid side-condition row. -/
theorem tooth_absThm_capture {W : Witness} {j : Nat} {m : MRow} (hk : m.kind = 2)
    (hs : m.src = m.env) : memoOk W j m = false := by
  unfold memoOk
  simp only [hk, hs]
  split
  · next vn vty hv =>
    rw [hv]
    simp
  · rfl

/-- A row whose stored range differs from the one recomputed from its children is rejected, so
the range shortcut of the substitution rows cannot be spoofed. -/
theorem tooth_spoofed_range {ar : List Node} {tb : Tables} {h i ty : Nat}
    (hv : viewAt ar h = .bvar i ty) (hr : rngAt ar h ≠ i + 1) : rowOk ar tb h = false := by
  unfold rowOk
  rw [hv]
  simp [hr]

/-!
### A concrete DAG, evaluated by the kernel

`⊢ (λx:bool. x) p = p`, one `betaConv` step. Rows: `0 bool`, `1 bool→bool`,
`2 bool→bool→bool`, `3 (=)`, `4 p`, `5 bvar 0`, `6 λx. x`, `7 (λx. x) p`, `8 (=) ((λx. x) p)`,
`9 (λx. x) p = p`, `10 []`.
-/

def exTables : Tables := ⟨[eqName, arrowName, boolName, ⟨["p"]⟩], []⟩

def exArena (bvRng : UInt16) : List Node :=
  [ ⟨1, 0, 2, 0, 0⟩, ⟨3, 0, 1, 0, 0⟩, ⟨3, 0, 1, 0, 1⟩, ⟨4, 0, 0, 2, 0⟩, ⟨5, 0, 3, 0, 0⟩,
    ⟨6, bvRng, 0, 0, 0⟩, ⟨8, 0, 0, 5, 1⟩, ⟨7, 0, 6, 4, 0⟩, ⟨7, 0, 3, 7, 1⟩, ⟨7, 0, 8, 4, 0⟩,
    ⟨9, 0, 0, 0, 0⟩ ]

def exMemo : List MRow :=
  [ ⟨3, 5, 0, 0, 0, 0, 0, 0⟩, ⟨0, 5, 4, 0, 4, 0, 0, 0⟩ ]

def exDag (bvRng : UInt16) (p0 : Nat) : Dag :=
  ⟨⟨exArena bvRng, exTables, exMemo, [], []⟩, [], [⟨R_BETA, p0, 0, 0, 10, 9, 1, 0, 0, 0⟩]⟩

/-- The honest DAG is accepted and exports `[] ⊢ (λx. x) p = p`. -/
theorem ex_accepted : exports (exDag 1 0) 10 9 = true := by decide

/-- Its conclusion, decoded, is derivable with no axioms. -/
theorem ex_deriv :
    Deriv [] (decL (exArena 1) exTables 10) (decTm (exArena 1) exTables 9) :=
  zkHolDag_exports_sound (D := exDag 1 0) ex_accepted

/-- Spoofing the bound variable's range to `0` (claiming `λx. x`'s body closed) is rejected. -/
theorem ex_spoofed_range_rejected : checkDag (exDag 0 0) = false := by decide

/-- An `eqMp` step whose premise is itself is rejected. -/
theorem ex_cyclic_rejected :
    checkDag ⟨(exDag 1 0).w, [], [⟨R_EQMP, 0, 0, 0, 10, 9, 0, 0, 0, 0⟩]⟩ = false := by decide

end PanZk.ZkHol

