import PanZk.Pancake.CompileProof.CrepLemmas

/-! The value correspondence for compiled expressions (upstream `compile_exp_val_rel`) and
the bound on the variables of a compiled expression (upstream `MEM_compile_exp_vmax`). -/

namespace PanZk.Pancake.Compile

theorem word_mul_succ (i : Nat) :
    (8 : Word) * BitVec.ofNat 64 (i + 1) = 8 * BitVec.ofNat 64 i + 8 := by
  rw [BitVec.ofNat_add, BitVec.mul_add]; rfl

theorem word_mul_add (m i : Nat) :
    (8 : Word) * BitVec.ofNat 64 (m + i) = 8 * BitVec.ofNat 64 m + 8 * BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add, BitVec.mul_add]

mutual
theorem memLoad_flat (ma : List Word) (mem : List (Word × WordLab)) :
    (sh : Pan.Shape) → (a : Word) → (v : Pan.Value) → Pan.memLoad sh a ma mem = some v →
    Pan.shapeOf v = sh ∧
    (Pan.flatten v).map some = (List.range (Pan.sizeOfShape sh)).map
      (fun i => memLoadWord ma mem (a + 8 * BitVec.ofNat 64 i))
  | .One, a, v, h => by
    rw [Pan.memLoad] at h
    cases hw : memLoadWord ma mem a with
    | none => simp [hw] at h
    | some w =>
      simp [hw] at h
      subst h
      rw [Pan.shapeOf_val, Pan.flatten_val, Pan.sizeOfShape_one]
      simp [hw]
  | .Comb shs, a, v, h => by
    rw [Pan.memLoad] at h
    cases hvs : Pan.memLoad.memLoadList shs a ma mem with
    | none => simp [hvs] at h
    | some vs =>
      simp [hvs] at h
      subst h
      have := memLoadList_flat ma mem shs a vs hvs
      rw [Pan.shapeOf_struct, this.1]
      exact ⟨rfl, this.2⟩

theorem memLoadList_flat (ma : List Word) (mem : List (Word × WordLab)) :
    (shs : List Pan.Shape) → (a : Word) → (vs : List Pan.Value) →
    Pan.memLoad.memLoadList shs a ma mem = some vs →
    vs.map Pan.shapeOf = shs ∧
    (Pan.flatten (.Struct vs)).map some = (List.range (Pan.sizeOfShape (.Comb shs))).map
      (fun i => memLoadWord ma mem (a + 8 * BitVec.ofNat 64 i))
  | [], a, vs, h => by
    rw [Pan.memLoad.memLoadList] at h
    simp at h
    subst h
    simp [Pan.flatten_struct_nil, Pan.sizeOfShape_comb_nil]
  | sh :: shs, a, vs, h => by
    rw [Pan.memLoad.memLoadList] at h
    cases hv : Pan.memLoad sh a ma mem with
    | none => simp [hv] at h
    | some v =>
      cases hvs : Pan.memLoad.memLoadList shs (a + 8 * BitVec.ofNat 64 (Pan.sizeOfShape sh)) ma mem with
      | none => rw [hv, hvs] at h; simp at h
      | some vs' =>
        rw [hv, hvs] at h
        simp at h
        subst h
        have h1 := memLoad_flat ma mem sh a v hv
        have h2 := memLoadList_flat ma mem shs _ vs' hvs
        refine ⟨by simp [h1.1, h2.1], ?_⟩
        rw [Pan.flatten_struct_cons, List.map_append, h1.2, h2.2, Pan.sizeOfShape_comb_cons,
          List.range_add, List.map_append, List.map_map]
        congr 1
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, word_mul_add, BitVec.add_assoc]
end

theorem length_loadShape (e : Crep.Exp) (n : Nat) (off : Word) :
    (loadShape off n e).length = n := by
  induction n generalizing off with
  | zero => simp [loadShape]
  | succ n ih => simp [loadShape, ih]

theorem eval_loadShape (t : CrepState) (e : Crep.Exp) (base : Word)
    (he : Crep.eval t e = some (.Word base)) (n : Nat) (off : Word) :
    (loadShape off n e).map (Crep.eval t) = (List.range n).map
      (fun i => memLoadWord t.memaddrs t.memory (base + (off + 8 * BitVec.ofNat 64 i))) := by
  induction n generalizing off with
  | zero => simp [loadShape]
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [loadShape, List.map_cons, List.map_map, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · by_cases h0 : off = 0
      · subst h0
        simp [Crep.eval, he]
      · have hb : (off == 0) = false := by simpa using h0
        rw [hb]
        simp [Crep.eval, Crep.evalList, he, wordOp]
    · rw [ih]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, word_mul_succ]
      congr 1
      ac_rfl

inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

theorem compField_zero (sh : Pan.Shape) (shs : List Pan.Shape) (es : List Crep.Exp) :
    compField 0 (sh :: shs) es = (es.take (Pan.sizeOfShape sh), sh) := by
  simp [compField]

theorem compField_succ (i : Nat) (sh : Pan.Shape) (shs : List Pan.Shape) (es : List Crep.Exp) :
    compField (i + 1) (sh :: shs) es = compField i shs (es.drop (Pan.sizeOfShape sh)) := by
  simp [compField]

/-- The conclusion of upstream `compile_exp_val_rel` for one expression and its value. -/
def ExpRel (ct : Context) (t : CrepState) (e : Pan.Exp) (v : Pan.Value) : Prop :=
  (compileExp ct e).1.map (Crep.eval t) = (Pan.flatten v).map some ∧
  (compileExp ct e).1.length = Pan.sizeOfShape (compileExp ct e).2 ∧
  Pan.shapeOf v = (compileExp ct e).2

theorem ExpRel.length_eq {ct : Context} {t : CrepState} {e : Pan.Exp} {v : Pan.Value}
    (h : ExpRel ct t e v) : (compileExp ct e).1.length = (Pan.flatten v).length := by
  have := congrArg List.length h.1
  simpa using this

/-- A value of shape `One` compiles to a single expression that evaluates to its word. -/
theorem ExpRel.word {ct : Context} {t : CrepState} {e : Pan.Exp} {w : Word}
    (h : ExpRel ct t e (.Val (.Word w))) :
    ∃ a, compileExp ct e = ([a], .One) ∧ Crep.eval t a = some (.Word w) := by
  obtain ⟨h1, _, h3⟩ := h
  rw [Pan.flatten_val] at h1
  rw [Pan.shapeOf_val] at h3
  cases hc : compileExp ct e with
  | mk es sh =>
    rw [hc] at h1 h3
    simp only at h1 h3
    subst h3
    cases es with
    | nil => simp at h1
    | cons a es' =>
      cases es' with
      | nil => exact ⟨a, rfl, by simpa using h1⟩
      | cons _ _ => simp at h1

theorem asWord_eq_some {v : Pan.Value} {w : Word} (h : Pan.asWord v = some w) :
    v = .Val (.Word w) := by
  cases v with
  | Val x => cases x; simp [Pan.asWord] at h; rw [h]
  | Struct _ => simp [Pan.asWord] at h

/-- The three list facts that the `Struct` case and compiled call arguments both use. -/
theorem flat_rel {ct : Context} {t : CrepState} {es : List Pan.Exp} {vs : List Pan.Value}
    (h : Forall2 (ExpRel ct t) es vs) :
    ((es.map (compileExp ct)).foldr (fun item rest => item.1 ++ rest) []).map (Crep.eval t) =
        (Pan.flatten (.Struct vs)).map some ∧
      ((es.map (compileExp ct)).foldr (fun item rest => item.1 ++ rest) []).length =
        Pan.sizeOfShape (.Comb ((es.map (compileExp ct)).map Prod.snd)) ∧
      vs.map Pan.shapeOf = (es.map (compileExp ct)).map Prod.snd := by
  induction h with
  | nil => simp [Pan.flatten_struct_nil, Pan.sizeOfShape_comb_nil]
  | cons hd _ ih =>
    obtain ⟨h1, h2, h3⟩ := hd
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [Pan.flatten_struct_cons]
      simp only [List.map_cons, List.foldr_cons, List.map_append, h1, i1]
    · simp only [List.map_cons, List.foldr_cons, List.length_append, Pan.sizeOfShape_comb_cons,
        h2, i2]
    · simp only [List.map_cons, h3, i3]

theorem compField_rel {t : CrepState} (vs : List Pan.Value) :
    ∀ (index : Nat) (cexps : List Crep.Exp) (v : Pan.Value),
      cexps.map (Crep.eval t) = (Pan.flatten (.Struct vs)).map some → vs[index]? = some v →
      (compField index (vs.map Pan.shapeOf) cexps).1.map (Crep.eval t) =
          (Pan.flatten v).map some ∧
        (compField index (vs.map Pan.shapeOf) cexps).1.length =
          Pan.sizeOfShape (compField index (vs.map Pan.shapeOf) cexps).2 ∧
        Pan.shapeOf v = (compField index (vs.map Pan.shapeOf) cexps).2 := by
  induction vs with
  | nil => intro index cexps v _ h; simp at h
  | cons v0 vs ih =>
    intro index cexps v hc hv
    rw [Pan.flatten_struct_cons, List.map_append] at hc
    have hlen : (Pan.flatten v0).length = Pan.sizeOfShape (Pan.shapeOf v0) := Pan.length_flatten v0
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      have htake : (cexps.take (Pan.sizeOfShape (Pan.shapeOf v0))).map (Crep.eval t) =
          (Pan.flatten v0).map some := by
        rw [List.map_take, hc, List.take_append_of_le_length (by simp [hlen]),
          List.take_of_length_le (by simp [hlen])]
      rw [List.map_cons, compField_zero]
      refine ⟨htake, ?_, rfl⟩
      have := congrArg List.length htake
      simpa [hlen] using this
    | succ i =>
      simp only [List.getElem?_cons_succ] at hv
      have hdrop : (cexps.drop (Pan.sizeOfShape (Pan.shapeOf v0))).map (Crep.eval t) =
          (Pan.flatten (.Struct vs)).map some := by
        rw [List.map_drop, hc, List.drop_append_of_le_length (by simp [hlen]),
          List.drop_of_length_le (by simp [hlen])]
        rfl
      rw [List.map_cons, compField_succ]
      exact ih i _ v hdrop hv

theorem heads_rel {ct : Context} {t : CrepState} {es : List Pan.Exp} {vs : List Pan.Value}
    (h : Forall2 (ExpRel ct t) es vs) :
    ∀ ws, vs.mapM Pan.asWord = some ws →
      ∃ hs, cexpHeads ((es.map (compileExp ct)).map Prod.fst) = some hs ∧
        hs.map (Crep.eval t) = ws.map (fun w => some (.Word w)) := by
  induction h with
  | nil =>
    intro ws h
    simp at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | @cons e v es vs hd _ ih =>
    intro ws h
    rw [List.mapM_cons] at h
    cases hw : Pan.asWord v with
    | none => simp [hw] at h
    | some w =>
      cases hws : vs.mapM Pan.asWord with
      | none => simp [hw, hws] at h
      | some ws' =>
        simp [hw, hws] at h
        subst h
        obtain ⟨hs, hhs, hev⟩ := ih ws' hws
        rw [asWord_eq_some hw] at hd
        obtain ⟨a, ha, hea⟩ := hd.word
        refine ⟨a :: hs, ?_, ?_⟩
        · simp only [List.map_cons, ha, cexpHeads, hhs]
          rfl
        · simp [hea, hev]

theorem evalList_cons_eq_some {s : PanState} {e : Pan.Exp} {es : List Pan.Exp}
    {vs : List Pan.Value} (h : Pan.evalList s (e :: es) = some vs) :
    ∃ v vs', Pan.eval s e = some v ∧ Pan.evalList s es = some vs' ∧ vs = v :: vs' := by
  rw [Pan.evalList] at h
  cases hv : Pan.eval s e with
  | none => rw [hv] at h; simp at h
  | some v =>
    cases hvs : Pan.evalList s es with
    | none => rw [hv, hvs] at h; simp at h
    | some vs' =>
      rw [hv, hvs] at h
      simp at h
      exact ⟨v, vs', rfl, rfl, h.symm⟩

mutual
/-- Upstream `compile_exp_val_rel`. -/
theorem compile_exp_val_rel {s : PanState} {t : CrepState} {ct : Context}
    (hs : state_rel s t) (hl : locals_rel ct s.locals t.locals) :
    (e : Pan.Exp) → (v : Pan.Value) → Pan.eval s e = some v → localisedExp e = true →
    ExpRel ct t e v
  | .Const w, v, h, _ => by
    rw [Pan.eval] at h
    simp at h
    subst h
    unfold ExpRel
    rw [compileExp]
    simp [Pan.valWord, Pan.flatten_val, Pan.shapeOf_val, Pan.sizeOfShape_one, Crep.eval]
  | .Var .Local name, v, h, _ => by
    rw [Pan.eval] at h
    obtain ⟨ns, hns, hmap⟩ := hl.2.2.2 name v h
    unfold ExpRel
    rw [compileExp]
    simp only [hns]
    refine ⟨?_, ?_, trivial⟩
    · rw [List.map_map, ← hmap]
      apply List.map_congr_left
      intro n _
      simp [Crep.eval]
    · have := congrArg List.length hmap
      simp only [List.length_map] at this
      rw [List.length_map, this, Pan.length_flatten]
  | .Var .Global name, v, h, hloc => by simp [localisedExp] at hloc
  | .Struct es, v, h, hloc => by
    rw [Pan.eval] at h
    cases hvs : Pan.evalList s es with
    | none => rw [hvs] at h; simp at h
    | some vs =>
      rw [hvs] at h
      simp at h
      subst h
      have hf := compile_exps_val_rel hs hl es vs hvs (by simpa [localisedExp] using hloc)
      obtain ⟨f1, f2, f3⟩ := flat_rel hf
      unfold ExpRel
      rw [compileExp]
      exact ⟨f1, f2, by rw [Pan.shapeOf_struct, f3]⟩
  | .Field index e, v, h, hloc => by
    rw [Pan.eval] at h
    cases hv : Pan.eval s e with
    | none => rw [hv] at h; simp at h
    | some sv =>
      rw [hv] at h
      cases sv with
      | Val _ => simp at h
      | Struct vs =>
        simp at h
        obtain ⟨h1, h2, h3⟩ :=
          compile_exp_val_rel hs hl e _ hv (by simpa [localisedExp] using hloc)
        rw [Pan.shapeOf_struct] at h3
        unfold ExpRel
        rw [compileExp]
        cases hc : compileExp ct e with
        | mk cexps sh =>
          rw [hc] at h1 h3
          simp only at h1 h3
          subst h3
          exact compField_rel vs index cexps v h1 h
  | .Load shape addr, v, h, hloc => by
    rw [Pan.eval] at h
    cases hv : Pan.eval s addr with
    | none => rw [hv] at h; simp at h
    | some av =>
      rw [hv] at h
      cases av with
      | Struct _ => simp at h
      | Val wl =>
        cases wl with
        | Word w =>
          simp at h
          obtain ⟨a, hca, hea⟩ :=
            (compile_exp_val_rel hs hl addr _ hv (by simpa [localisedExp] using hloc)).word
          obtain ⟨m1, m2⟩ := memLoad_flat _ _ shape w v h
          unfold ExpRel
          rw [compileExp, hca]
          refine ⟨?_, by simp [length_loadShape], m1⟩
          simp only
          rw [eval_loadShape t a w hea, m2, ← hs.1, ← hs.2.1]
          apply List.map_congr_left
          intro i _
          simp
  | .Load32 addr, v, h, hloc => by
    rw [Pan.eval] at h
    cases hv : Pan.eval s addr with
    | none => rw [hv] at h; simp at h
    | some av =>
      rw [hv] at h
      cases av with
      | Struct _ => simp at h
      | Val wl =>
        cases wl with
        | Word w =>
          obtain ⟨a, hca, hea⟩ :=
            (compile_exp_val_rel hs hl addr _ hv (by simpa [localisedExp] using hloc)).word
          cases hm : memLoad32 s.memaddrs s.memory s.be w with
          | none => simp [hm] at h
          | some value =>
            simp [hm] at h
            subst h
            unfold ExpRel
            rw [compileExp, hca]
            rw [hs.1, hs.2.1, hs.2.2.2.2.1] at hm
            simp [Crep.eval, hea, hm, Pan.valWord, Pan.flatten_val, Pan.shapeOf_val,
              Pan.sizeOfShape_one]
  | .LoadByte addr, v, h, hloc => by
    rw [Pan.eval] at h
    cases hv : Pan.eval s addr with
    | none => rw [hv] at h; simp at h
    | some av =>
      rw [hv] at h
      cases av with
      | Struct _ => simp at h
      | Val wl =>
        cases wl with
        | Word w =>
          obtain ⟨a, hca, hea⟩ :=
            (compile_exp_val_rel hs hl addr _ hv (by simpa [localisedExp] using hloc)).word
          cases hm : memLoadByte s.memaddrs s.memory s.be w with
          | none => simp [hm] at h
          | some value =>
            simp [hm] at h
            subst h
            unfold ExpRel
            rw [compileExp, hca]
            rw [hs.1, hs.2.1, hs.2.2.2.2.1] at hm
            simp [Crep.eval, hea, hm, Pan.valWord, Pan.flatten_val, Pan.shapeOf_val,
              Pan.sizeOfShape_one]
  | .Op op args, v, h, hloc => by
    rw [Pan.eval] at h
    cases hvs : Pan.evalList s args with
    | none => rw [hvs] at h; simp at h
    | some vs =>
      rw [hvs] at h
      cases hws : vs.mapM Pan.asWord with
      | none => simp [hws] at h
      | some ws =>
        cases hr : wordOp op ws with
        | none => simp [hws, hr] at h
        | some r =>
          simp [hws, hr] at h
          subst h
          obtain ⟨hs', hheads, hev⟩ := heads_rel
            (compile_exps_val_rel hs hl args vs hvs (by simpa [localisedExp] using hloc)) ws hws
          have hel : Crep.evalList t hs' = some (ws.map WordLab.Word) :=
            (evalList_eq_some_iff t hs' _).mpr (by rw [List.map_map]; exact hev)
          unfold ExpRel
          rw [compileExp]
          simp only [hheads]
          simp [Crep.eval, hel, hr, Pan.valWord, Pan.flatten_val, Pan.shapeOf_val,
            Pan.sizeOfShape_one, List.map_map, Function.comp_def]
  | .PanopMul args, v, h, hloc => by
    rw [Pan.eval] at h
    cases hvs : Pan.evalList s args with
    | none => rw [hvs] at h; simp at h
    | some vs =>
      rw [hvs] at h
      cases hws : vs.mapM Pan.asWord with
      | none => simp [hws] at h
      | some ws =>
        cases hr : wordMul ws with
        | none => simp [hws, hr] at h
        | some r =>
          simp [hws, hr] at h
          subst h
          obtain ⟨hs', hheads, hev⟩ := heads_rel
            (compile_exps_val_rel hs hl args vs hvs (by simpa [localisedExp] using hloc)) ws hws
          have hel : Crep.evalList t hs' = some (ws.map WordLab.Word) :=
            (evalList_eq_some_iff t hs' _).mpr (by rw [List.map_map]; exact hev)
          unfold ExpRel
          rw [compileExp]
          simp only [hheads]
          simp [Crep.eval, hel, hr, Pan.valWord, Pan.flatten_val, Pan.shapeOf_val,
            Pan.sizeOfShape_one, List.map_map, Function.comp_def]
  | .Cmp cmp left right, v, h, hloc => by
    rw [Pan.eval] at h
    simp only [localisedExp, Bool.and_eq_true] at hloc
    cases hlv : Pan.eval s left with
    | none => rw [hlv] at h; simp at h
    | some lv =>
      cases hrv : Pan.eval s right with
      | none => rw [hlv, hrv] at h; simp at h
      | some rv =>
        rw [hlv, hrv] at h
        cases hlw : Pan.asWord lv with
        | none => simp [hlw] at h
        | some lw =>
          cases hrw : Pan.asWord rv with
          | none => simp [hlw, hrw] at h
          | some rw' =>
            simp [hlw, hrw] at h
            subst h
            have i1 := compile_exp_val_rel hs hl left lv hlv hloc.1
            have i2 := compile_exp_val_rel hs hl right rv hrv hloc.2
            rw [asWord_eq_some hlw] at i1
            rw [asWord_eq_some hrw] at i2
            obtain ⟨a, hca, hea⟩ := i1.word
            obtain ⟨b, hcb, heb⟩ := i2.word
            unfold ExpRel
            rw [compileExp, hca, hcb]
            simp [Crep.eval, hea, heb, Pan.valWord, Pan.flatten_val, Pan.shapeOf_val,
              Pan.sizeOfShape_one]
  | .Shift shift e amount, v, h, hloc => by
    rw [Pan.eval] at h
    cases hev : Pan.eval s e with
    | none => rw [hev] at h; simp at h
    | some ev =>
      rw [hev] at h
      cases hw : Pan.asWord ev with
      | none => simp [hw] at h
      | some w =>
        cases hr : wordShift shift w amount with
        | none => simp [hw, hr] at h
        | some r =>
          simp [hw, hr] at h
          subst h
          have i1 := compile_exp_val_rel hs hl e ev hev (by simpa [localisedExp] using hloc)
          rw [asWord_eq_some hw] at i1
          obtain ⟨a, hca, hea⟩ := i1.word
          unfold ExpRel
          rw [compileExp, hca]
          simp [Crep.eval, hea, hr, Pan.valWord, Pan.flatten_val, Pan.shapeOf_val,
            Pan.sizeOfShape_one]
  | .BaseAddr, v, h, _ => by
    rw [Pan.eval] at h
    simp at h
    subst h
    unfold ExpRel
    rw [compileExp]
    simp [Pan.valWord, Pan.flatten_val, Pan.shapeOf_val, Pan.sizeOfShape_one, Crep.eval,
      hs.2.2.2.2.2.2.2.1]
  | .TopAddr, v, h, _ => by
    rw [Pan.eval] at h
    simp at h
    subst h
    unfold ExpRel
    rw [compileExp]
    simp [Pan.valWord, Pan.flatten_val, Pan.shapeOf_val, Pan.sizeOfShape_one, Crep.eval,
      hs.2.2.2.2.2.2.2.2]
  | .BytesInWord, v, h, _ => by
    rw [Pan.eval] at h
    simp at h
    subst h
    unfold ExpRel
    rw [compileExp]
    simp [Pan.valWord, Pan.flatten_val, Pan.shapeOf_val, Pan.sizeOfShape_one, Crep.eval]

theorem compile_exps_val_rel {s : PanState} {t : CrepState} {ct : Context}
    (hs : state_rel s t) (hl : locals_rel ct s.locals t.locals) :
    (es : List Pan.Exp) → (vs : List Pan.Value) → Pan.evalList s es = some vs →
    localisedExps es = true → Forall2 (ExpRel ct t) es vs
  | [], vs, h, _ => by
    rw [Pan.evalList] at h
    simp at h
    subst h
    exact .nil
  | e :: es, vs, h, hloc => by
    obtain ⟨v, vs', hv, hvs, rfl⟩ := evalList_cons_eq_some h
    simp only [localisedExps, Bool.and_eq_true] at hloc
    exact .cons (compile_exp_val_rel hs hl e v hv hloc.1)
      (compile_exps_val_rel hs hl es vs' hvs hloc.2)
end

end PanZk.Pancake.Compile
