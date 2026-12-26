import PanZk.Pancake.CompileProof.Return
import PanZk.Pancake.CompileProof.Assign

/-! What the `Call` and `DecCall` cases share: one-step equations for calls in both
languages, the evaluation of compiled arguments, the callee found by `code_rel`, the
relation between the callee's initial locals, and reading a returned value back from the
globals. -/

namespace PanZk.Pancake.Compile

/-- What a panLang `Call` does with the callee's result (the tail of `Pan.evaluate`). -/
def panCallRet (returnPart : Pan.CallType) (s st : PanState)
    (calleeResult : Option PanResult) : Pan.EvalResult :=
  match calleeResult with
  | none | some .Break | some .Continue => .ok (some .Error, st)
  | some (.Return returnValue) =>
      match returnPart with
      | none => .ok (some (.Return returnValue), Pan.emptyLocals st)
      | some (none, _) => .ok (none, { st with locals := s.locals })
      | some (some target, _) =>
          if Pan.isValidValue s target.kind target.name returnValue then
            .ok (none, Pan.setKVar target.kind target.name returnValue
              { st with locals := s.locals })
          else .ok (some .Error, st)
  | some (.Exception event exceptionValue) =>
      match returnPart with
      | none => .ok (some (.Exception event exceptionValue), Pan.emptyLocals st)
      | some (_, none) => .ok (some (.Exception event exceptionValue), Pan.emptyLocals st)
      | some (_, some (expected, var, handler)) =>
          if event == expected then
            match lookup event s.eshapes with
            | some shape =>
                if Pan.shapeEq (Pan.shapeOf exceptionValue) shape &&
                    Pan.isValidValue s .Local var exceptionValue then
                  Pan.evaluate handler
                    (Pan.setKVar .Local var exceptionValue { st with locals := s.locals })
                else .ok (some .Error, st)
            | none => .ok (some .Error, st)
          else .ok (some (.Exception event exceptionValue), Pan.emptyLocals st)
  | some result => .ok (some result, Pan.emptyLocals st)

theorem pan_evaluate_call (rt : Pan.CallType) (f : Name) (args : List Pan.Exp) (s : PanState) :
    Pan.evaluate (.Call rt f args) s =
      match Pan.evalList s args with
      | none => .ok (some .Error, s)
      | some values =>
        match Pan.lookupCode s.code f values with
        | none => .ok (some .Error, s)
        | some (body, newLocals) =>
          if s.clock == 0 then .ok (some .TimeOut, Pan.emptyLocals s)
          else
            match Pan.evaluate body { Pan.decClock s with locals := newLocals } with
            | .error m => .error m
            | .ok (calleeResult, rawState) =>
              panCallRet rt s
                (Pan.fixClock { Pan.decClock s with locals := newLocals } rawState) calleeResult := by
  rw [Pan.evaluate]
  cases Pan.evalList s args with
  | none => rfl
  | some values =>
    simp only
    cases Pan.lookupCode s.code f values with
    | none => rfl
    | some pr =>
      obtain ⟨body, newLocals⟩ := pr
      simp only
      split
      · rfl
      · cases Pan.evaluate body { Pan.decClock s with locals := newLocals } with
        | error m => rfl
        | ok pr => obtain ⟨r, raw⟩ := pr; rfl

/-- What a panLang `DecCall` does with the callee's result. -/
def panDecCallRet (returnVar : Name) (shape : Pan.Shape) (continuation : Pan.Prog)
    (s st : PanState) (calleeResult : Option PanResult) : Pan.EvalResult :=
  match calleeResult with
  | none | some .Break | some .Continue => .ok (some .Error, st)
  | some (.Return returnValue) =>
      if Pan.shapeEq (Pan.shapeOf returnValue) shape then
        match Pan.evaluate continuation
            (Pan.setKVar .Local returnVar returnValue { st with locals := s.locals }) with
        | .error m => .error m
        | .ok (result, finalState) =>
          .ok (result, { finalState with
            locals := Pan.restoreLocal s.locals returnVar finalState.locals })
      else .ok (some .Error, st)
  | some result => .ok (some result, Pan.emptyLocals st)

theorem pan_evaluate_decCall (v : Name) (shape : Pan.Shape) (f : Name) (args : List Pan.Exp)
    (p : Pan.Prog) (s : PanState) :
    Pan.evaluate (.DecCall v shape f args p) s =
      match Pan.evalList s args with
      | none => .ok (some .Error, s)
      | some values =>
        match Pan.lookupCode s.code f values with
        | none => .ok (some .Error, s)
        | some (body, newLocals) =>
          if s.clock == 0 then .ok (some .TimeOut, Pan.emptyLocals s)
          else
            match Pan.evaluate body { Pan.decClock s with locals := newLocals } with
            | .error m => .error m
            | .ok (calleeResult, rawState) =>
              panDecCallRet v shape p s
                (Pan.fixClock { Pan.decClock s with locals := newLocals } rawState) calleeResult := by
  rw [Pan.evaluate]
  cases Pan.evalList s args with
  | none => rfl
  | some values =>
    simp only
    cases Pan.lookupCode s.code f values with
    | none => rfl
    | some pr =>
      obtain ⟨body, newLocals⟩ := pr
      simp only
      split
      · rfl
      · cases Pan.evaluate body { Pan.decClock s with locals := newLocals } with
        | error m => rfl
        | ok pr =>
          obtain ⟨r, raw⟩ := pr
          cases r with
          | none => rfl
          | some r' =>
            cases r' with
            | Return rv =>
              simp only [panDecCallRet, bind, Except.bind]
              split
              · generalize Pan.evaluate p _ = ev
                cases ev with
                | error m => rfl
                | ok pr => rfl
              · rfl
            | _ => rfl

/-- What a crepLang `Call` does with the callee's result. -/
def crepCallRet (returnPart : Option Crep.ReturnPart) (s st : CrepState)
    (calleeResult : Option CrepResult) : Crep.EvalResult :=
  match calleeResult with
  | none | some .Break | some .Continue => .ok (some .Error, st)
  | some (.Return returnValue) =>
      match returnPart with
      | none => .ok (some (.Return returnValue), Crep.emptyLocals st)
      | some (none, continuation, _) =>
          Crep.evaluate continuation { st with locals := s.locals }
      | some (some target, continuation, _) =>
          match lookup target s.locals with
          | some _ => Crep.evaluate continuation
              { st with locals := insert target returnValue s.locals }
          | none => .ok (some .Error, st)
  | some (.Exception event) =>
      match returnPart with
      | none => .ok (some (.Exception event), Crep.emptyLocals st)
      | some (_, _, none) => .ok (some (.Exception event), Crep.emptyLocals st)
      | some (_, _, some (expected, handler)) =>
          if event == expected then Crep.evaluate handler { st with locals := s.locals }
          else .ok (some (.Exception event), Crep.emptyLocals st)
  | some result => .ok (some result, Crep.emptyLocals st)

theorem evaluate_call (rp : Option Crep.ReturnPart) (f : Name) (args : List Crep.Exp)
    (s : CrepState) :
    Crep.evaluate (.Call rp f args) s =
      match Crep.evalList s args with
      | none => .ok (some .Error, s)
      | some values =>
        match Crep.lookupCode s.code f values with
        | none => .ok (some .Error, s)
        | some (body, newLocals) =>
          if s.clock == 0 then .ok (some .TimeOut, Crep.emptyLocals s)
          else
            match Crep.evaluate body { Crep.decClock s with locals := newLocals } with
            | .error m => .error m
            | .ok (calleeResult, rawState) =>
              crepCallRet rp s
                (Crep.fixClock { Crep.decClock s with locals := newLocals } rawState)
                calleeResult := by
  rw [Crep.evaluate]
  cases Crep.evalList s args with
  | none => rfl
  | some values =>
    simp only
    cases Crep.lookupCode s.code f values with
    | none => rfl
    | some pr =>
      obtain ⟨body, newLocals⟩ := pr
      simp only
      split
      · rfl
      · cases Crep.evaluate body { Crep.decClock s with locals := newLocals } with
        | error m => rfl
        | ok pr => obtain ⟨r, raw⟩ := pr; rfl

theorem nodup_take_drop_disjoint {ns : List Nat} (h : ns.Nodup) (k n : Nat)
    (h1 : n ∈ ns.take k) (h2 : n ∈ ns.drop k) : False := by
  rw [← List.take_append_drop k ns] at h
  exact (List.nodup_append.mp h).2.2 n h1 n h2 rfl

/-- The crepLang variables that `makeVarMap` gives two parameters are sublists of the
variable list and do not overlap. -/
theorem varMap_slices (names : List Name) :
    ∀ (shs : List Pan.Shape) (ns : List Nat), ns.Nodup →
      (∀ x a xs, lookup x (names.zip (shs.zip (withShape shs ns))) = some (a, xs) →
        xs.Sublist ns) ∧
      (∀ x y a b xs ys, lookup x (names.zip (shs.zip (withShape shs ns))) = some (a, xs) →
        lookup y (names.zip (shs.zip (withShape shs ns))) = some (b, ys) →
        (∃ n, n ∈ xs ∧ n ∈ ys) → x = y) := by
  induction names with
  | nil => intro shs ns _; simp [lookup]
  | cons name names ih =>
    intro shs ns hnd
    cases shs with
    | nil => simp [withShape, lookup]
    | cons sh shs =>
      obtain ⟨ih1, ih2⟩ := ih shs (ns.drop (Pan.sizeOfShape sh))
        (List.Nodup.sublist (List.drop_sublist _ _) hnd)
      have hlk : ∀ x a xs,
          lookup x ((name :: names).zip ((sh :: shs).zip (withShape (sh :: shs) ns))) =
            some (a, xs) →
          (x = name ∧ xs = ns.take (Pan.sizeOfShape sh)) ∨
          (x ≠ name ∧ lookup x (names.zip (shs.zip
            (withShape shs (ns.drop (Pan.sizeOfShape sh))))) = some (a, xs)) := by
        intro x a xs h
        simp only [withShape, List.zip_cons_cons, lookup] at h
        by_cases hx : x = name
        · subst hx
          simp only [beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          exact Or.inl ⟨rfl, h.2.symm⟩
        · have hb : (x == name) = false := by simpa using hx
          rw [hb] at h
          exact Or.inr ⟨hx, h⟩
      refine ⟨?_, ?_⟩
      · intro x a xs h
        rcases hlk x a xs h with ⟨_, rfl⟩ | ⟨_, h'⟩
        · exact List.take_sublist _ _
        · exact (ih1 x a xs h').trans (List.drop_sublist _ _)
      · intro x y a b xs ys hx hy ⟨n, hnx, hny⟩
        rcases hlk x a xs hx with ⟨rfl, rfl⟩ | ⟨_, hx'⟩
        · rcases hlk y b ys hy with ⟨rfl, _⟩ | ⟨_, hy'⟩
          · rfl
          · exact (nodup_take_drop_disjoint hnd _ n hnx ((ih1 y b ys hy').subset hny)).elim
        · rcases hlk y b ys hy with ⟨rfl, rfl⟩ | ⟨_, hy'⟩
          · exact (nodup_take_drop_disjoint hnd _ n hny ((ih1 x a xs hx').subset hnx)).elim
          · exact ih2 x y a b xs ys hx' hy' ⟨n, hnx, hny⟩

/-- **The parameters of a compiled function are at most its `vmax`**: `compileFunction` maps them to the
variables `0, 1, …` below their total size. -/
theorem ctxt_max_makeVarMap (params : List Pan.Param) :
    ctxt_max (Pan.sizeOfShape (.Comb (params.map Pan.Param.shape)) - 1) (makeVarMap params) := by
  intro x a xs h n hn
  have := ((varMap_slices (params.map Pan.Param.name) (params.map Pan.Param.shape) _
    (nodup_genList 0 (Pan.sizeOfShape (.Comb (params.map Pan.Param.shape))))).1 x a xs h).subset hn
  rw [mem_genList] at this
  omega

/-- A parameter bound to a value is mapped by `makeVarMap` to variables holding its words. -/
theorem varMap_lookup (names : List Name) :
    ∀ (vs : List Pan.Value) (ns : List Nat) (tl : List (Nat × WordLab)),
      names.length = vs.length →
      ns.map (fun n => lookup n tl) = (Pan.flatten (.Struct vs)).map some →
      ∀ vname v, lookup vname (names.zip vs) = some v →
        ∃ xs, lookup vname (names.zip ((vs.map Pan.shapeOf).zip
            (withShape (vs.map Pan.shapeOf) ns))) = some (Pan.shapeOf v, xs) ∧
          xs.map (fun n => lookup n tl) = (Pan.flatten v).map some := by
  induction names with
  | nil => intro vs ns tl _ _ vname v h; simp [lookup] at h
  | cons name names ih =>
    intro vs ns tl hlen hmap vname v h
    cases vs with
    | nil => simp at hlen
    | cons v0 vs =>
      rw [Pan.flatten_struct_cons, List.map_append] at hmap
      have hk : (Pan.flatten v0).length = Pan.sizeOfShape (Pan.shapeOf v0) := Pan.length_flatten v0
      simp only [List.zip_cons_cons, lookup] at h
      simp only [List.map_cons, withShape, List.zip_cons_cons, lookup]
      by_cases hx : vname = name
      · subst hx
        simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h ⊢
        subst h
        refine ⟨_, rfl, ?_⟩
        rw [List.map_take, hmap, List.take_append_of_le_length (by simp [hk]),
          List.take_of_length_le (by simp [hk])]
      · have hb : (vname == name) = false := by simpa using hx
        rw [hb] at h ⊢
        simp only [Bool.false_eq_true, ite_false] at h ⊢
        apply ih vs _ tl (by simpa using hlen) _ vname v h
        rw [List.map_drop, hmap, List.drop_append_of_le_length (by simp [hk]),
          List.drop_of_length_le (by simp [hk])]
        rfl

/-- The callee's initial locals are related under the context its body was compiled in. -/
theorem callee_locals_rel (params : List Pan.Param) (vs : List Pan.Value)
    (funcs : List (Name × List Pan.Param)) (eids : List (Name × Word))
    (hd : (params.map Pan.Param.name).Nodup) (hlen : params.length = vs.length)
    (hsh : vs.map Pan.shapeOf = params.map Pan.Param.shape) :
    locals_rel ⟨makeVarMap params, funcs, eids,
        Pan.sizeOfShape (.Comb (params.map Pan.Param.shape)) - 1⟩
      ((params.map Pan.Param.name).zip vs)
      ((genList 0 (Pan.sizeOfShape (.Comb (params.map Pan.Param.shape)))).zip
        (Pan.flatten (.Struct vs))) := by
  have hN : (genList 0 (Pan.sizeOfShape (.Comb (params.map Pan.Param.shape)))).length =
      (Pan.flatten (.Struct vs)).length := by
    rw [length_genList, Pan.length_flatten, Pan.shapeOf_struct, hsh]
  obtain ⟨sl1, sl2⟩ := varMap_slices (params.map Pan.Param.name) (params.map Pan.Param.shape)
    _ (nodup_genList 0 (Pan.sizeOfShape (.Comb (params.map Pan.Param.shape))))
  refine ⟨⟨?_, ?_⟩, ctxt_max_makeVarMap params, keysDistinct_zip _ _ hd, ?_⟩
  · intro x a xs h
    exact List.Nodup.sublist (sl1 x a xs h) (nodup_genList _ _)
  · exact sl2
  · intro vname v h
    have := varMap_lookup (params.map Pan.Param.name) vs _ _ (by simpa using hlen)
      (lookup_zip_of_nodup _ _ hN (nodup_genList _ _)) vname v h
    rw [hsh] at this
    exact this

theorem all_shapeEq_zip (params : List Pan.Param) :
    ∀ (vs : List Pan.Value), params.length = vs.length →
      (params.zip vs).all (fun item => Pan.shapeEq item.1.shape (Pan.shapeOf item.2)) = true →
      vs.map Pan.shapeOf = params.map Pan.Param.shape := by
  induction params with
  | nil => intro vs hlen _; cases vs <;> simp_all
  | cons p ps ih =>
    intro vs hlen h
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      simp only [List.map_cons]
      rw [ih vs (by simpa using hlen) h.2, Pan.shapeEq_eq _ _ h.1]

theorem pan_lookupCode_some {code : List (Name × Pan.Function)} {f : Name}
    {vs : List Pan.Value} {body : Pan.Prog} {nl : List (Name × Pan.Value)}
    (h : Pan.lookupCode code f vs = some (body, nl)) :
    ∃ fn, lookup f code = some fn ∧ body = fn.body ∧
      nl = (fn.params.map Pan.Param.name).zip vs ∧
      (fn.params.map Pan.Param.name).Nodup ∧ fn.params.length = vs.length ∧
      vs.map Pan.shapeOf = fn.params.map Pan.Param.shape := by
  unfold Pan.lookupCode at h
  cases hf : lookup f code with
  | none => rw [hf] at h; simp at h
  | some fn =>
    rw [hf] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨fn, rfl, h.1.symm, h.2.symm, (allDistinct_iff_nodup _).mp hcond.1.1, hcond.1.2,
        all_shapeEq_zip _ _ hcond.1.2 hcond.2⟩
    · cases h

/-- Entering a call: the compiled arguments evaluate to the flattened argument values, the
crepLang code holds the compiled callee, and the callee's initial locals are related. -/
theorem call_setup {ctxt : Context} {s : PanState} {t : CrepState} {args : List Pan.Exp}
    {vs : List Pan.Value} {f : Name} {body : Pan.Prog} {nl : List (Name × Pan.Value)}
    (hs : state_rel s t) (hc : code_rel ctxt s.code t.code)
    (hl : locals_rel ctxt s.locals t.locals) (hargs : Pan.evalList s args = some vs)
    (hloc : localisedExps args = true) (hlc : Pan.lookupCode s.code f vs = some (body, nl)) :
    ∃ (nctxt : Context) (tl' : List (Nat × WordLab)),
      nctxt.funcs = ctxt.funcs ∧ nctxt.eids = ctxt.eids ∧ localisedProg body = true ∧
      Crep.evalList t ((args.map (compileExp ctxt)).foldr (fun item rest => item.1 ++ rest) []) =
        some (Pan.flatten (.Struct vs)) ∧
      Crep.lookupCode t.code f (Pan.flatten (.Struct vs)) = some (compile nctxt body, tl') ∧
      locals_rel nctxt nl tl' := by
  obtain ⟨fn, hfn, rfl, rfl, hd, hlen, hsh⟩ := pan_lookupCode_some hlc
  obtain ⟨hlp, _, htc⟩ := hc f fn hfn
  have hflat := (flat_rel (compile_exps_val_rel hs hl args vs hargs hloc)).1
  refine ⟨⟨makeVarMap fn.params, ctxt.funcs, ctxt.eids,
      Pan.sizeOfShape (.Comb (fn.params.map Pan.Param.shape)) - 1⟩, _, rfl, rfl, hlp,
    (evalList_eq_some_iff _ _ _).mpr hflat, ?_,
    callee_locals_rel fn.params vs ctxt.funcs ctxt.eids hd hlen hsh⟩
  unfold Crep.lookupCode
  rw [htc]
  have hN : (genList 0 (Pan.sizeOfShape (.Comb (fn.params.map Pan.Param.shape)))).length =
      (Pan.flatten (.Struct vs)).length := by
    rw [length_genList, Pan.length_flatten, Pan.shapeOf_struct, hsh]
  have hnd := (allDistinct_iff_nodup _).mpr
    (nodup_genList 0 (Pan.sizeOfShape (.Comb (fn.params.map Pan.Param.shape))))
  simp [compileFunction, hN, hnd]

theorem eval_loadGlobals (t : CrepState) (n : Nat) :
    ∀ (a : BitVec 5), (loadGlobals a n).map (Crep.eval t) =
      (List.range n).map (fun i => lookup (a + BitVec.ofNat 5 i) t.globals) := by
  induction n with
  | zero => intro a; simp [loadGlobals]
  | succ n ih =>
    intro a
    rw [List.range_succ_eq_map]
    simp only [loadGlobals, List.map_cons, List.map_map, List.cons.injEq]
    refine ⟨by simp [Crep.eval], ?_⟩
    rw [ih]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, word5_add_succ]

theorem varExp_loadGlobals (n : Nat) :
    ∀ (a : BitVec 5), ∀ e ∈ loadGlobals a n, varExp e = [] := by
  induction n with
  | zero => intro a e he; simp [loadGlobals] at he
  | succ n ih =>
    intro a e he
    simp only [loadGlobals, List.mem_cons] at he
    cases he with
    | inl h => subst h; simp [varExp]
    | inr h => exact ih _ e h

theorem length_loadGlobals (n : Nat) : ∀ (a : BitVec 5), (loadGlobals a n).length = n := by
  induction n with
  | zero => intro a; simp [loadGlobals]
  | succ n ih => intro a; simp [loadGlobals, ih]

/-- Reading a value back from the globals it was returned or raised in. -/
theorem eval_loadGlobals_of_lookup {t : CrepState} {v : Pan.Value}
    (h : globals_lookup t v = (Pan.flatten v).map some) :
    (loadGlobals 0 (Pan.sizeOfShape (Pan.shapeOf v))).map (Crep.eval t) =
      (Pan.flatten v).map some := by
  rw [eval_loadGlobals, ← h]
  unfold globals_lookup
  apply List.map_congr_left
  intro i _
  simp

end PanZk.Pancake.Compile
