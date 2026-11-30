import PanZk.Pancake.CompileProof.SafeCheck

/-! # Failing checked expressions fail in crepLang

For an expression that passes `typeExp`, the translation has the static shape
(`compileExp_typed`), and if panLang fails to evaluate it, which can only be a memory access
outside `memaddrs`, then one of the crepLang expressions it is translated to fails too
(`compileExp_fail`). The crepLang idioms the translation emits for declarations, assignments
and stores then fail as well (`evaluate_nestedDecs_fail`, `evaluate_nestedAssign_fail`,
`evaluate_stores_fail`). -/

namespace PanZk.Pancake.Compile

set_option autoImplicit false

/-- The variable map gives every local in scope its static shape. -/
def VarsAgree (Γ : ShapeEnv) (ctxt : Context) : Prop :=
  ∀ x sh, lookup x Γ = some sh →
    ∃ ns, lookup x ctxt.vars = some (sh, ns) ∧ ns.length = Pan.sizeOfShape sh

theorem varsAgree_of {Γ : ShapeEnv} {ctxt : Context} {sl : List (Name × Pan.Value)}
    {tl : List (Nat × WordLab)} (hΓ : TypedLocals Γ sl) (hl : locals_rel ctxt sl tl) :
    VarsAgree Γ ctxt := by
  intro x sh hx
  obtain ⟨v, hv, rfl⟩ := hΓ x sh hx
  obtain ⟨ns, hns, hmap⟩ := hl.2.2.2 x v hv
  refine ⟨ns, hns, ?_⟩
  have := congrArg List.length hmap
  simp only [List.length_map] at this
  rw [this, Pan.length_flatten]

theorem compField_typed (shs : List Pan.Shape) :
    ∀ (i : Nat) (exps : List Crep.Exp) (sh : Pan.Shape),
      exps.length = Pan.sizeOfShape (.Comb shs) → shs[i]? = some sh →
      (compField i shs exps).2 = sh ∧ (compField i shs exps).1.length = Pan.sizeOfShape sh := by
  induction shs with
  | nil => intro i exps sh _ h; simp at h
  | cons sh0 shs ih =>
    intro i exps sh hlen hi
    rw [Pan.sizeOfShape_comb_cons] at hlen
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [compField_zero]
      exact ⟨rfl, by simp; omega⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rw [compField_succ]
      exact ih i (exps.drop (Pan.sizeOfShape sh0)) sh (by simp; omega) hi

theorem compileExp_one {ctxt : Context} {e : Pan.Exp}
    (h : (compileExp ctxt e).2 = Pan.Shape.One ∧ (compileExp ctxt e).1.length = Pan.sizeOfShape .One) :
    ∃ a, compileExp ctxt e = ([a], .One) := by
  obtain ⟨h1, h2⟩ := h
  rw [Pan.sizeOfShape_one] at h2
  cases hc : compileExp ctxt e with
  | mk es sh =>
    rw [hc] at h1 h2
    simp only at h1 h2
    subst h1
    match es, h2 with
    | [a], _ => exact ⟨a, rfl⟩

mutual
/-- The translation of a checked expression has its static shape and size. -/
theorem compileExp_typed {Γ : ShapeEnv} {ctxt : Context} (hA : VarsAgree Γ ctxt) :
    (e : Pan.Exp) → (sh : Pan.Shape) → typeExp Γ e = some sh →
    (compileExp ctxt e).2 = sh ∧ (compileExp ctxt e).1.length = Pan.sizeOfShape sh
  | .Const _, sh, h | .BaseAddr, sh, h | .TopAddr, sh, h | .BytesInWord, sh, h => by
    rw [typeExp] at h; cases h; rw [compileExp]; simp [Pan.sizeOfShape_one]
  | .Var .Local x, sh, h => by
    rw [typeExp] at h
    obtain ⟨ns, hns, hlen⟩ := hA x sh h
    rw [compileExp]; simp only [hns]; simp [hlen]
  | .Var .Global _, sh, h => by rw [typeExp] at h; cases h
  | .Struct es, sh, h => by
    rw [typeExp] at h
    cases hes : typeExps Γ es with
    | none => rw [hes] at h; cases h
    | some shs =>
      rw [hes] at h; cases h
      obtain ⟨h1, h2⟩ := compileExps_typed hA es shs hes
      rw [compileExp]
      exact ⟨by simp only [h1], h2⟩
  | .Field i e, sh, h => by
    rw [typeExp] at h
    cases hte : typeExp Γ e with
    | none => rw [hte] at h; cases h
    | some she =>
      rw [hte] at h
      cases she with
      | One => cases h
      | Comb shs =>
        simp only at h
        split at h
        · obtain ⟨h1, h2⟩ := compileExp_typed hA e _ hte
          rw [compileExp]
          cases hc : compileExp ctxt e with
          | mk exps she =>
            rw [hc] at h1 h2
            simp only at h1 h2
            subst h1
            exact compField_typed shs i exps sh h2 h
        · cases h
  | .Load sh' a, sh, h => by
    rw [typeExp] at h
    split at h
    · rename_i hc
      cases h
      rw [Bool.and_eq_true, isOne_iff] at hc
      obtain ⟨ea, hea⟩ := compileExp_one (compileExp_typed hA a _ hc.1)
      rw [compileExp, hea]
      exact ⟨rfl, length_loadShape _ _ _⟩
    · cases h
  | .Load32 _, sh, h | .LoadByte _, sh, h => by rw [typeExp] at h; cases h
  | .Op op es, sh, h => by
    rw [typeExp] at h
    split at h
    · rename_i hc
      cases h
      rw [Bool.and_eq_true] at hc
      obtain ⟨heads, hh, _⟩ := compileOnes_heads hA es hc.1
      rw [compileExp]; simp only [hh]; simp [Pan.sizeOfShape_one]
    · cases h
  | .PanopMul es, sh, h => by
    rw [typeExp] at h
    split at h
    · rename_i hc
      cases h
      rw [Bool.and_eq_true] at hc
      obtain ⟨heads, hh, _⟩ := compileOnes_heads hA es hc.1
      rw [compileExp]; simp only [hh]; simp [Pan.sizeOfShape_one]
    · cases h
  | .Cmp c l r, sh, h => by
    rw [typeExp] at h
    split at h
    · rename_i hc
      cases h
      rw [Bool.and_eq_true, isOne_iff, isOne_iff] at hc
      obtain ⟨a, ha⟩ := compileExp_one (compileExp_typed hA l _ hc.1)
      obtain ⟨b, hb⟩ := compileExp_one (compileExp_typed hA r _ hc.2)
      rw [compileExp, ha, hb]; simp [Pan.sizeOfShape_one]
    · cases h
  | .Shift sf e n, sh, h => by
    rw [typeExp] at h
    split at h
    · rename_i hc
      cases h
      rw [Bool.and_eq_true, isOne_iff] at hc
      obtain ⟨a, ha⟩ := compileExp_one (compileExp_typed hA e _ hc.1)
      rw [compileExp, ha]; simp [Pan.sizeOfShape_one]
    · cases h

theorem compileExps_typed {Γ : ShapeEnv} {ctxt : Context} (hA : VarsAgree Γ ctxt) :
    (es : List Pan.Exp) → (shs : List Pan.Shape) → typeExps Γ es = some shs →
    (es.map (compileExp ctxt)).map Prod.snd = shs ∧
      ((es.map (compileExp ctxt)).foldr (fun item rest => item.1 ++ rest) []).length =
        Pan.sizeOfShape (.Comb shs)
  | [], shs, h => by
    rw [typeExps] at h; cases h; simp [Pan.sizeOfShape_comb_nil]
  | e :: es, shs, h => by
    rw [typeExps] at h
    cases he : typeExp Γ e with
    | none => rw [he] at h; cases h
    | some sh =>
      cases hes : typeExps Γ es with
      | none => rw [he, hes] at h; cases h
      | some shs' =>
        rw [he, hes] at h; cases h
        obtain ⟨h1, h2⟩ := compileExp_typed hA e sh he
        obtain ⟨i1, i2⟩ := compileExps_typed hA es shs' hes
        refine ⟨by simp only [List.map_cons, h1, i1], ?_⟩
        simp only [List.map_cons, List.foldr_cons, List.length_append, Pan.sizeOfShape_comb_cons,
          h2, i2]

/-- The heads of word arguments: one translated expression for each, in order. -/
theorem compileOnes_heads {Γ : ShapeEnv} {ctxt : Context} (hA : VarsAgree Γ ctxt) :
    (es : List Pan.Exp) → typeOnes Γ es = true →
    ∃ heads, cexpHeads ((es.map (compileExp ctxt)).map Prod.fst) = some heads ∧
      ∀ e ∈ es, ∀ c ∈ (compileExp ctxt e).1, c ∈ heads
  | [], _ => ⟨[], rfl, fun e he => by cases he⟩
  | e :: es, h => by
    rw [typeOnes, Bool.and_eq_true, isOne_iff] at h
    obtain ⟨a, ha⟩ := compileExp_one (compileExp_typed hA e _ h.1)
    obtain ⟨heads, hh, hmem⟩ := compileOnes_heads hA es h.2
    refine ⟨a :: heads, ?_, ?_⟩
    · simp only [List.map_cons, ha, cexpHeads, hh]; rfl
    · intro x hx c hc
      cases hx with
      | head => rw [ha] at hc; simp at hc; subst hc; simp
      | tail _ hx' => exact List.mem_cons_of_mem _ (hmem x hx' c hc)
end

theorem word_mul_zero : (8 : Word) * BitVec.ofNat 64 0 = 0 := by decide

mutual
/-- A failing panLang load fails at one of the words it reads. -/
theorem memLoad_none (ma : List Word) (mem : List (Word × WordLab)) :
    (sh : Pan.Shape) → (a : Word) → Pan.memLoad sh a ma mem = none →
    ∃ i, i < Pan.sizeOfShape sh ∧ memLoadWord ma mem (a + 8 * BitVec.ofNat 64 i) = none
  | .One, a, h => by
    rw [Pan.memLoad] at h
    cases hw : memLoadWord ma mem a with
    | none =>
      refine ⟨0, by rw [Pan.sizeOfShape_one]; omega, ?_⟩
      rw [word_mul_zero]
      simpa using hw
    | some w => rw [hw] at h; cases h
  | .Comb shs, a, h => by
    rw [Pan.memLoad] at h
    cases hvs : Pan.memLoad.memLoadList shs a ma mem with
    | none => exact memLoadList_none ma mem shs a hvs
    | some vs => rw [hvs] at h; cases h

theorem memLoadList_none (ma : List Word) (mem : List (Word × WordLab)) :
    (shs : List Pan.Shape) → (a : Word) → Pan.memLoad.memLoadList shs a ma mem = none →
    ∃ i, i < Pan.sizeOfShape (.Comb shs) ∧ memLoadWord ma mem (a + 8 * BitVec.ofNat 64 i) = none
  | [], a, h => by rw [Pan.memLoad.memLoadList] at h; cases h
  | sh :: shs, a, h => by
    rw [Pan.memLoad.memLoadList] at h
    rw [Pan.sizeOfShape_comb_cons]
    cases hv : Pan.memLoad sh a ma mem with
    | none =>
      obtain ⟨i, hi, hw⟩ := memLoad_none ma mem sh a hv
      exact ⟨i, by omega, hw⟩
    | some v =>
      cases hvs : Pan.memLoad.memLoadList shs (a + 8 * BitVec.ofNat 64 (Pan.sizeOfShape sh))
          ma mem with
      | none =>
        obtain ⟨i, hi, hw⟩ := memLoadList_none ma mem shs _ hvs
        refine ⟨Pan.sizeOfShape sh + i, by omega, ?_⟩
        rw [word_mul_add, ← BitVec.add_assoc]
        exact hw
      | some vs => rw [hv, hvs] at h; cases h
end

theorem exists_mem_eval_none {t : CrepState} {l : List Crep.Exp} {f : Nat → Option WordLab}
    {n i : Nat} (h : l.map (Crep.eval t) = (List.range n).map f) (hi : i < n) (hf : f i = none) :
    ∃ c ∈ l, Crep.eval t c = none := by
  have : f i ∈ (List.range n).map f := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  rw [← h] at this
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp this
  exact ⟨c, hc, hce.trans hf⟩

theorem crep_evalList_none {t : CrepState} {l : List Crep.Exp} {c : Crep.Exp} (hc : c ∈ l)
    (h : Crep.eval t c = none) : Crep.evalList t l = none := by
  induction l with
  | nil => cases hc
  | cons x xs ih =>
    rw [Crep.evalList]
    cases hc with
    | head => rw [h]; rfl
    | tail _ hc' =>
      cases Crep.eval t x with
      | none => rfl
      | some v => simp [ih hc']

mutual
/-- **A failing checked expression fails in crepLang.** If panLang cannot evaluate a checked
expression, one of the crepLang expressions it is translated to cannot be evaluated either. -/
theorem compileExp_fail {Γ : ShapeEnv} {ctxt : Context} {s : PanState} {t : CrepState}
    (hs : state_rel s t) (hl : locals_rel ctxt s.locals t.locals) (hΓ : TypedLocals Γ s.locals) :
    (e : Pan.Exp) → (sh : Pan.Shape) → typeExp Γ e = some sh → Pan.eval s e = none →
    ∃ c ∈ (compileExp ctxt e).1, Crep.eval t c = none
  | .Const _, _, _, h | .BaseAddr, _, _, h | .TopAddr, _, _, h | .BytesInWord, _, _, h => by
    rw [Pan.eval] at h; cases h
  | .Var .Local x, sh, ht, h => by
    rw [typeExp] at ht
    obtain ⟨v, hv, _⟩ := hΓ x sh ht
    rw [Pan.eval] at h
    simp only [Pan.lookupKVar] at h
    rw [hv] at h; cases h
  | .Var .Global _, sh, ht, _ => by rw [typeExp] at ht; cases ht
  | .Struct es, sh, ht, h => by
    rw [typeExp] at ht
    rw [Pan.eval] at h
    cases hes : typeExps Γ es with
    | none => rw [hes] at ht; cases ht
    | some shs =>
      cases hvs : Pan.evalList s es with
      | none =>
        rw [compileExp]
        exact compileExps_fail hs hl hΓ es shs hes hvs
      | some vs => rw [hvs] at h; cases h
  | .Field i e, sh, ht, h => by
    have hm : memFree (.Field i e) = true := by
      rw [typeExp] at ht
      rw [memFree]
      split at ht
      · by_cases hm : memFree e = true
        · exact hm
        · simp [hm] at ht
      · cases ht
    obtain ⟨v, hv⟩ := eval_memFree hΓ _ sh ht hm
    rw [hv] at h; cases h
  | .Load sh' a, sh, ht, h => by
    have ht' := ht
    rw [typeExp] at ht'
    split at ht'
    · rename_i hc
      cases ht'
      rw [Bool.and_eq_true, Bool.or_eq_true, isOne_iff, bne_iff_ne, ne_eq] at hc
      by_cases hz : Pan.sizeOfShape sh' = 0
      · have hm : memFree (.Load sh' a) = true := by
          rw [memFree, Bool.and_eq_true, beq_iff_eq]
          exact ⟨hz, hc.2.resolve_left (fun h => h hz)⟩
        obtain ⟨v, hv⟩ := eval_memFree hΓ _ _ ht hm
        rw [hv] at h; cases h
      · obtain ⟨ea, hea⟩ := compileExp_one (compileExp_typed (varsAgree_of hΓ hl) a _ hc.1)
        rw [compileExp, hea]
        simp only
        rw [Pan.eval] at h
        cases hav : Pan.eval s a with
        | none =>
          obtain ⟨c, hc', hce⟩ := compileExp_fail hs hl hΓ a _ hc.1 hav
          rw [hea] at hc'
          simp only [List.mem_singleton] at hc'
          subst hc'
          obtain ⟨n, hn⟩ : ∃ n, Pan.sizeOfShape sh' = n + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hz).symm⟩
          rw [hn]
          refine ⟨.Load c, by simp [loadShape], ?_⟩
          rw [Crep.eval, hce]; rfl
        | some av =>
          rw [hav] at h
          obtain ⟨w, rfl⟩ := shapeOf_eq_one (eval_shape hΓ a _ av hc.1 hav)
          simp only [Option.bind_eq_bind, Option.bind_some] at h
          obtain ⟨a', ha', hea'⟩ := (compile_exp_val_rel hs hl a _ hav
            (localisedExp_of_typeExp Γ a _ hc.1)).word
          rw [hea] at ha'
          cases ha'
          obtain ⟨i, hi, hw⟩ := memLoad_none _ _ sh' w h
          refine exists_mem_eval_none (eval_loadShape t ea w hea' _ 0) hi ?_
          have h0 : (0 : Word) + 8 * BitVec.ofNat 64 i = 8 * BitVec.ofNat 64 i := BitVec.zero_add _
          rw [← hs.1, ← hs.2.1, h0]
          exact hw
    · cases ht'
  | .Load32 _, sh, ht, _ | .LoadByte _, sh, ht, _ => by rw [typeExp] at ht; cases ht
  | .Op op es, sh, ht, h => by
    rw [typeExp] at ht
    split at ht
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      obtain ⟨heads, hh, hmem⟩ := compileOnes_heads (varsAgree_of hΓ hl) es hc.1
      rw [compileExp]; simp only [hh]
      rw [Pan.eval] at h
      cases hvs : Pan.evalList s es with
      | none =>
        obtain ⟨e, he, c, hc', hce⟩ := compileOnes_fail hs hl hΓ es hc.1 hvs
        refine ⟨.Op op heads, by simp, ?_⟩
        rw [Crep.eval, crep_evalList_none (hmem e he c hc') hce]; rfl
      | some vs =>
        exfalso
        rw [hvs] at h
        obtain ⟨ws, hws, hlen⟩ := evalList_ones hΓ hc.1 hvs
        simp only [Option.bind_eq_bind, Option.bind_some, hws] at h
        cases op with
        | Sub =>
          have h2 : es.length = 2 := by simpa [opArity] using hc.2
          rw [h2] at hlen
          match ws, hlen with
          | [x, y], _ => simp [wordOp] at h
        | Add | And | Or | Xor => simp [wordOp] at h
    · cases ht
  | .PanopMul es, sh, ht, h => by
    rw [typeExp] at ht
    split at ht
    · rename_i hc
      rw [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨heads, hh, hmem⟩ := compileOnes_heads (varsAgree_of hΓ hl) es hc.1
      rw [compileExp]; simp only [hh]
      rw [Pan.eval] at h
      cases hvs : Pan.evalList s es with
      | none =>
        obtain ⟨e, he, c, hc', hce⟩ := compileOnes_fail hs hl hΓ es hc.1 hvs
        refine ⟨.CrepopMul heads, by simp, ?_⟩
        rw [Crep.eval, crep_evalList_none (hmem e he c hc') hce]; rfl
      | some vs =>
        exfalso
        rw [hvs] at h
        obtain ⟨ws, hws, hlen⟩ := evalList_ones hΓ hc.1 hvs
        simp only [Option.bind_eq_bind, Option.bind_some, hws] at h
        rw [hc.2] at hlen
        match ws, hlen with
        | [x, y], _ => simp [wordMul] at h
    · cases ht
  | .Cmp cmp l r, sh, ht, h => by
    rw [typeExp] at ht
    split at ht
    · rename_i hc
      rw [Bool.and_eq_true, isOne_iff, isOne_iff] at hc
      have hA := varsAgree_of hΓ hl
      obtain ⟨a, ha⟩ := compileExp_one (compileExp_typed hA l _ hc.1)
      obtain ⟨b, hb⟩ := compileExp_one (compileExp_typed hA r _ hc.2)
      rw [compileExp, ha, hb]
      simp only [List.mem_singleton, exists_eq_left]
      rw [Pan.eval] at h
      cases hlv : Pan.eval s l with
      | none =>
        obtain ⟨c, hc', hce⟩ := compileExp_fail hs hl hΓ l _ hc.1 hlv
        rw [ha] at hc'; simp only [List.mem_singleton] at hc'; subst hc'
        rw [Crep.eval, hce]; rfl
      | some lv =>
        obtain ⟨lw, rfl⟩ := shapeOf_eq_one (eval_shape hΓ l _ lv hc.1 hlv)
        cases hrv : Pan.eval s r with
        | none =>
          obtain ⟨c, hc', hce⟩ := compileExp_fail hs hl hΓ r _ hc.2 hrv
          rw [hb] at hc'; simp only [List.mem_singleton] at hc'; subst hc'
          obtain ⟨a', ha', hea'⟩ := (compile_exp_val_rel hs hl l _ hlv
            (localisedExp_of_typeExp Γ l _ hc.1)).word
          rw [ha] at ha'; cases ha'
          rw [Crep.eval, hea', hce]; rfl
        | some rv =>
          obtain ⟨rw', rfl⟩ := shapeOf_eq_one (eval_shape hΓ r _ rv hc.2 hrv)
          rw [hlv, hrv] at h; simp [Pan.asWord] at h
    · cases ht
  | .Shift sf e n, sh, ht, h => by
    rw [typeExp] at ht
    split at ht
    · rename_i hc
      rw [Bool.and_eq_true, isOne_iff, decide_eq_true_iff] at hc
      obtain ⟨a, ha⟩ := compileExp_one (compileExp_typed (varsAgree_of hΓ hl) e _ hc.1)
      rw [compileExp, ha]
      simp only [List.mem_singleton, exists_eq_left]
      rw [Pan.eval] at h
      cases hev : Pan.eval s e with
      | none =>
        obtain ⟨c, hc', hce⟩ := compileExp_fail hs hl hΓ e _ hc.1 hev
        rw [ha] at hc'; simp only [List.mem_singleton] at hc'; subst hc'
        rw [Crep.eval, hce]; rfl
      | some ev =>
        exfalso
        obtain ⟨w, rfl⟩ := shapeOf_eq_one (eval_shape hΓ e _ ev hc.1 hev)
        rw [hev] at h
        simp only [Pan.asWord, Option.bind_eq_bind, Option.bind_some] at h
        unfold wordShift at h
        split at h
        · rename_i hb
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hb
          omega
        · simp at h
    · cases ht

theorem compileExps_fail {Γ : ShapeEnv} {ctxt : Context} {s : PanState} {t : CrepState}
    (hs : state_rel s t) (hl : locals_rel ctxt s.locals t.locals) (hΓ : TypedLocals Γ s.locals) :
    (es : List Pan.Exp) → (shs : List Pan.Shape) → typeExps Γ es = some shs →
    Pan.evalList s es = none →
    ∃ c ∈ (es.map (compileExp ctxt)).foldr (fun item rest => item.1 ++ rest) [],
      Crep.eval t c = none
  | [], _, _, h => by rw [Pan.evalList] at h; cases h
  | e :: es, shs, ht, h => by
    rw [typeExps] at ht
    rw [Pan.evalList] at h
    cases he : typeExp Γ e with
    | none => rw [he] at ht; cases ht
    | some sh =>
      cases hes : typeExps Γ es with
      | none => rw [he, hes] at ht; cases ht
      | some shs' =>
        simp only [List.map_cons, List.foldr_cons, List.mem_append]
        cases hv : Pan.eval s e with
        | none =>
          obtain ⟨c, hc, hce⟩ := compileExp_fail hs hl hΓ e sh he hv
          exact ⟨c, Or.inl hc, hce⟩
        | some v =>
          cases hvs : Pan.evalList s es with
          | none =>
            obtain ⟨c, hc, hce⟩ := compileExps_fail hs hl hΓ es shs' hes hvs
            exact ⟨c, Or.inr hc, hce⟩
          | some vs => rw [hv, hvs] at h; cases h

theorem compileOnes_fail {Γ : ShapeEnv} {ctxt : Context} {s : PanState} {t : CrepState}
    (hs : state_rel s t) (hl : locals_rel ctxt s.locals t.locals) (hΓ : TypedLocals Γ s.locals) :
    (es : List Pan.Exp) → typeOnes Γ es = true → Pan.evalList s es = none →
    ∃ e ∈ es, ∃ c ∈ (compileExp ctxt e).1, Crep.eval t c = none
  | [], _, h => by rw [Pan.evalList] at h; cases h
  | e :: es, ht, h => by
    rw [typeOnes, Bool.and_eq_true, isOne_iff] at ht
    rw [Pan.evalList] at h
    cases hv : Pan.eval s e with
    | none =>
      obtain ⟨c, hc, hce⟩ := compileExp_fail hs hl hΓ e _ ht.1 hv
      exact ⟨e, by simp, c, hc, hce⟩
    | some v =>
      cases hvs : Pan.evalList s es with
      | none =>
        obtain ⟨e', he', c, hc, hce⟩ := compileOnes_fail hs hl hΓ es ht.2 hvs
        exact ⟨e', by simp [he'], c, hc, hce⟩
      | some vs => rw [hv, hvs] at h; cases h
end

/-! ## crepLang idioms that fail -/

/-- Nested declarations fail when one of the declared expressions fails. -/
theorem evaluate_nestedDecs_fail (ns : List Nat) :
    ∀ (es : List Crep.Exp) (t : CrepState) (p : Crep.Prog), ns.length = es.length →
      (∀ n ∈ ns, ∀ e ∈ es, n ∉ varExp e) → (∃ c ∈ es, Crep.eval t c = none) →
      ∃ r, Crep.evaluate (nestedDecs ns es p) t = .ok (some .Error, r) := by
  induction ns with
  | nil =>
    intro es t p hlen _ hc
    cases es with
    | nil => obtain ⟨c, hc, _⟩ := hc; cases hc
    | cons _ _ => simp at hlen
  | cons n ns ih =>
    intro es t p hlen hfresh hc
    cases es with
    | nil => simp at hlen
    | cons e es =>
      simp only [nestedDecs]
      rw [evaluate_dec]
      cases he : Crep.eval t e with
      | none => exact ⟨t, rfl⟩
      | some v =>
        simp only
        obtain ⟨c, hcm, hce⟩ := hc
        have hc' : ∃ c ∈ es, Crep.eval { t with locals := insert n v t.locals } c = none := by
          cases hcm with
          | head => rw [he] at hce; cases hce
          | tail _ hcm' =>
            exact ⟨c, hcm', by
              rw [eval_insert_of_not_mem t n v c (hfresh n (by simp) c (List.mem_cons_of_mem _ hcm'))]
              exact hce⟩
        obtain ⟨r, hr⟩ := ih es { t with locals := insert n v t.locals } p (by simpa using hlen)
          (fun n' hn' e' he' => hfresh n' (by simp [hn']) e' (by simp [he'])) hc'
        rw [hr]
        exact ⟨_, rfl⟩

/-- Nested assignments of expressions that mention none of the assigned variables fail when one
of the expressions fails. -/
theorem evaluate_nestedAssign_fail (ns : List Nat) :
    ∀ (es : List Crep.Exp) (t : CrepState), ns.length = es.length →
      (∀ n ∈ ns, (lookup n t.locals).isSome) → (∀ n ∈ ns, ∀ e ∈ es, n ∉ varExp e) →
      (∃ c ∈ es, Crep.eval t c = none) →
      ∃ r, Crep.evaluate (nestedSeq ((ns.zip es).map (fun item => Crep.Prog.Assign item.1 item.2)))
        t = .ok (some .Error, r) := by
  induction ns with
  | nil =>
    intro es t hlen _ _ hc
    cases es with
    | nil => obtain ⟨c, hc, _⟩ := hc; cases hc
    | cons _ _ => simp at hlen
  | cons n ns ih =>
    intro es t hlen hsome hfresh hc
    cases es with
    | nil => simp at hlen
    | cons e es =>
      simp only [List.zip_cons_cons, List.map_cons, nestedSeq]
      rw [evaluate_seq, evaluate_assign]
      cases he : Crep.eval t e with
      | none => exact ⟨_, rfl⟩
      | some v =>
        obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp (hsome n (by simp))
        simp only [hold]
        rw [fixClock_of_le (old := t) (new := { t with locals := insert n v t.locals })
          (Nat.le_refl _)]
        obtain ⟨c, hcm, hce⟩ := hc
        have hc' : ∃ c ∈ es, Crep.eval { t with locals := insert n v t.locals } c = none := by
          cases hcm with
          | head => rw [he] at hce; cases hce
          | tail _ hcm' =>
            exact ⟨c, hcm', by
              rw [eval_insert_of_not_mem t n v c (hfresh n (by simp) c (List.mem_cons_of_mem _ hcm'))]
              exact hce⟩
        exact ih es { t with locals := insert n v t.locals } (by simpa using hlen)
          (fun n' hn' => by
            show (lookup n' (insert n v t.locals)).isSome
            rw [lookup_insert]
            split
            · rfl
            · exact hsome n' (by simp [hn']))
          (fun n' hn' e' he' => hfresh n' (by simp [hn']) e' (by simp [he'])) hc'

/-- The stores the translation emits fail where `Pan.memStores` fails. -/
theorem evaluate_stores_fail (adv : Nat) (addr : Word) (temps : List Nat) :
    ∀ (ws : List WordLab) (t : CrepState) (off : Word),
      lookup adv t.locals = some (.Word addr) →
      temps.map (fun n => lookup n t.locals) = ws.map some →
      Pan.memStores (addr + off) ws t.memaddrs t.memory = none →
      ∃ r, Crep.evaluate (nestedSeq (stores (.Var adv) (temps.map Crep.Exp.Var) off)) t =
        .ok (some .Error, r) := by
  induction temps with
  | nil =>
    intro ws t off _ hws hm
    cases ws with
    | cons _ _ => simp at hws
    | nil => simp [Pan.memStores] at hm
  | cons n temps ih =>
    intro ws t off hadv hws hm
    cases ws with
    | nil => simp at hws
    | cons w ws =>
      simp only [List.map_cons, List.cons.injEq] at hws
      simp only [Pan.memStores] at hm
      have hdest : Crep.eval t (if off == 0 then Crep.Exp.Var adv
          else Crep.Exp.Op .Add [.Var adv, .Const off]) = some (.Word (addr + off)) := by
        by_cases h0 : off = 0
        · subst h0
          simp [Crep.eval, hadv]
        · have hb : (off == 0) = false := by simpa using h0
          rw [hb]
          simp [Crep.eval, Crep.evalList, hadv, wordOp]
      have hsrc : Crep.eval t (.Var n) = some w := by rw [Crep.eval]; exact hws.1
      simp only [List.map_cons, stores, nestedSeq]
      rw [evaluate_seq, Crep.evaluate, hdest]
      simp only [hsrc]
      cases hu : memStoreWord t.memaddrs t.memory (addr + off) w with
      | none => exact ⟨_, rfl⟩
      | some updated =>
        rw [hu] at hm
        simp only [Option.bind_eq_bind, Option.bind_some] at hm
        simp only
        rw [fixClock_of_le (old := t) (new := { t with memory := updated }) (Nat.le_refl _)]
        exact ih ws { t with memory := updated } (off + 8) hadv hws.2
          (by rw [← BitVec.add_assoc]; exact hm)

end PanZk.Pancake.Compile
