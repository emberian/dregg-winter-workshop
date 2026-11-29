import PanZk.Pancake.CompileProof.CallSetup

/-! The `DecCall` case. The translation has two forms, by whether the declared variable has
size one (the callee's word is returned into a declared variable) or not (the value is read
back from the globals by nested declarations). `decCall_core` does the panLang side once,
against a description of the crepLang side that both forms satisfy. -/

namespace PanZk.Pancake.Compile

abbrev dcNames (ctxt : Context) (sh : Pan.Shape) : List Nat :=
  genList (ctxt.vmax + 1) (Pan.sizeOfShape sh)

abbrev dcNext (ctxt : Context) (v : Name) (sh : Pan.Shape) : Context :=
  { ctxt with vars := insert v (sh, dcNames ctxt sh) ctxt.vars,
              vmax := ctxt.vmax + Pan.sizeOfShape sh }

abbrev dcArgs (ctxt : Context) (args : List Pan.Exp) : List Crep.Exp :=
  (args.map (compileExp ctxt)).foldr (fun item rest => item.1 ++ rest) []

theorem compile_decCall_one (ctxt : Context) (v : Name) (sh : Pan.Shape) (f : Name)
    (args : List Pan.Exp) (p : Pan.Prog) (h : Pan.sizeOfShape sh = 1) :
    compile ctxt (.DecCall v sh f args p) =
      .Dec (ctxt.vmax + 1) (.Const 0)
        (.Call (some (some (ctxt.vmax + 1), compile (dcNext ctxt v sh) p, none)) f
          (dcArgs ctxt args)) := by
  rw [compile]
  cases sh with
  | One => simp [wrapRt, retVar, genList, Pan.sizeOfShape_one, dcNext, dcNames, dcArgs]
  | Comb shs => simp [wrapRt, retVar, h, genList, dcNext, dcNames, dcArgs]

theorem compile_decCall_many (ctxt : Context) (v : Name) (sh : Pan.Shape) (f : Name)
    (args : List Pan.Exp) (p : Pan.Prog) (h : Pan.sizeOfShape sh ≠ 1) :
    compile ctxt (.DecCall v sh f args p) =
      .Call (some (none, nestedDecs (dcNames ctxt sh)
          (loadGlobals 0 (dcNames ctxt sh).length) (compile (dcNext ctxt v sh) p), none)) f
        (dcArgs ctxt args) := by
  rw [compile]
  cases sh with
  | One => exact absurd Pan.sizeOfShape_one h
  | Comb shs => simp [wrapRt, retVar, h, dcNext, dcNames, dcArgs]

theorem varsLe_flat {ct : Context} (hm : ctxt_max ct.vmax ct.vars) (args : List Pan.Exp) :
    VarsLe ct (dcArgs ct args) := by
  induction args with
  | nil => intro e he; simp at he
  | cons a as ih =>
    intro e he
    simp only [dcArgs, List.map_cons, List.foldr_cons, List.mem_append] at he
    cases he with
    | inl h => exact compileExp_varsLe hm a e h
    | inr h => exact ih e h

/-- A crepLang call whose arguments and callee are known. -/
theorem evaluate_call_of (rp : Option Crep.ReturnPart) (f : Name) (cargs : List Crep.Exp)
    (t : CrepState) (L : List (Nat × WordLab)) (flat : List WordLab) (cbody : Crep.Prog)
    (tl' : List (Nat × WordLab))
    (hel : Crep.evalList { t with locals := L } cargs = some flat)
    (hlk : Crep.lookupCode t.code f flat = some (cbody, tl')) :
    Crep.evaluate (.Call rp f cargs) { t with locals := L } =
      if t.clock == 0 then .ok (some .TimeOut, Crep.emptyLocals { t with locals := L })
      else
        match Crep.evaluate cbody { Crep.decClock t with locals := tl' } with
        | .error m => .error m
        | .ok (r, raw) =>
          crepCallRet rp { t with locals := L }
            (Crep.fixClock { Crep.decClock t with locals := tl' } raw) r := by
  rw [evaluate_call, hel]
  simp only
  rw [show ({ t with locals := L } : CrepState).code = t.code from rfl, hlk]
  rfl

theorem decCall_core (v : Name) (sh : Pan.Shape) (f : Name) (args : List Pan.Exp)
    (p : Pan.Prog) (s : PanState)
    (ihbody : ∀ p' s', s'.clock < s.clock → CorrectAt p' s')
    (ihp : ∀ s', s'.clock ≤ s.clock → CorrectAt p s')
    (ctxt : Context) (t : CrepState) (res : Option PanResult) (s1 : PanState)
    (hev : Pan.evaluate (.DecCall v sh f args p) s = .ok (res, s1)) (hres : res ≠ some .Error)
    (hs : state_rel s t) (hc : code_rel ctxt s.code t.code)
    (he : excp_rel ctxt.eids s.eshapes) (hl : locals_rel ctxt s.locals t.locals)
    (hloc : localisedProg (.DecCall v sh f args p) = true)
    (ro : Option Nat) (cont : Crep.Prog) (L : List (Nat × WordLab))
    (fin : CrepState → CrepState)
    (H1 : ∀ r st, Crep.evaluate (.Call (some (ro, cont, none)) f (dcArgs ctxt args))
        { t with locals := L } = .ok (r, st) →
      Crep.evaluate (compile ctxt (.DecCall v sh f args p)) t = .ok (r, fin st))
    (hfin : ∀ st : CrepState, ∃ X, fin st = { st with locals := X } ∧
      ∀ m, m ∉ dcNames ctxt sh → lookup m X = lookup m st.locals)
    (hL : Crep.evalList { t with locals := L } (dcArgs ctxt args) =
      Crep.evalList t (dcArgs ctxt args))
    (H5 : ∀ (cst : CrepState) (rv : Pan.Value) (r1 : Option CrepResult),
      Pan.shapeOf rv = sh →
      (Pan.sizeOfShape (Pan.shapeOf rv) = 0 → r1 = some (.Return (.Word 0))) →
      (Pan.sizeOfShape (Pan.shapeOf rv) = 1 →
        r1 = (Pan.flatten rv).head?.map CrepResult.Return) →
      (1 < Pan.sizeOfShape (Pan.shapeOf rv) →
        r1 = some (.Return (.Word 0)) ∧
        globals_lookup cst rv = (Pan.flatten rv).map some ∧
        Pan.sizeOfShape (Pan.shapeOf rv) ≤ 32) →
      ∃ tcl, (∀ n, lookup n tcl =
          lookup n (insertMany (dcNames ctxt sh) (Pan.flatten rv) t.locals)) ∧
        ∀ r2 t2, Crep.evaluate (compile (dcNext ctxt v sh) p) { cst with locals := tcl } =
            .ok (r2, t2) →
          ∃ X, crepCallRet (some (ro, cont, none)) { t with locals := L } cst r1 =
              .ok (r2, { t2 with locals := X }) ∧
            ∀ m, m ∉ dcNames ctxt sh → lookup m X = lookup m t2.locals) :
    ∃ res1 t1, Crep.evaluate (compile ctxt (.DecCall v sh f args p)) t = .ok (res1, t1) ∧
      state_rel s1 t1 ∧ code_rel ctxt s1.code t1.code ∧ excp_rel ctxt.eids s1.eshapes ∧
      res_rel ctxt t s1 t1 res res1 := by
  rw [pan_evaluate_decCall] at hev
  simp only [localisedProg, Bool.and_eq_true] at hloc
  cases hvs : Pan.evalList s args with
  | none => rw [hvs] at hev; cases hev; exact absurd rfl hres
  | some vs =>
    rw [hvs] at hev
    simp only at hev
    cases hlc : Pan.lookupCode s.code f vs with
    | none => rw [hlc] at hev; cases hev; exact absurd rfl hres
    | some pr =>
      obtain ⟨body, nl⟩ := pr
      rw [hlc] at hev
      simp only at hev
      obtain ⟨nctxt, tl', hfu, hei, hlocb, hel, hlk, hlr⟩ := call_setup hs hc hl hvs hloc.1 hlc
      have hel' : Crep.evalList { t with locals := L } (dcArgs ctxt args) =
          some (Pan.flatten (.Struct vs)) := by rw [hL]; exact hel
      have hclk : s.clock = t.clock := hs.2.2.2.1
      by_cases h0 : s.clock = 0
      · have h0' : t.clock = 0 := by rw [← hclk]; exact h0
        simp only [h0, beq_self_eq_true, ite_true] at hev
        cases hev
        have hc0 : Crep.evaluate (.Call (some (ro, cont, none)) f (dcArgs ctxt args))
            { t with locals := L } =
            .ok (some .TimeOut, Crep.emptyLocals { t with locals := L }) := by
          rw [evaluate_call_of _ f _ t L _ _ _ hel' hlk]
          simp [h0']
        obtain ⟨X, hX, _⟩ := hfin (Crep.emptyLocals { t with locals := L })
        refine ⟨some .TimeOut, fin (Crep.emptyLocals { t with locals := L }), H1 _ _ hc0,
          ?_, ?_, he, rfl⟩
        · rw [hX]; exact hs
        · rw [hX]; exact hc
      · have h0' : ¬ t.clock = 0 := by rw [← hclk]; exact h0
        have hb0 : (s.clock == 0) = false := by simpa using h0
        have hb0' : (t.clock == 0) = false := by simpa using h0'
        rw [hb0] at hev
        simp only [Bool.false_eq_true, ite_false] at hev
        have hdec : ({ Pan.decClock s with locals := nl } : PanState).clock < s.clock := by
          show s.clock - 1 < s.clock
          omega
        cases hb : Pan.evaluate body { Pan.decClock s with locals := nl } with
        | error m => rw [hb] at hev; cases hev
        | ok pr =>
          obtain ⟨r, raw⟩ := pr
          rw [hb] at hev
          simp only at hev
          have hne : r ≠ some .Error := by
            rintro rfl
            simp only [panDecCallRet] at hev
            cases hev
            exact hres rfl
          obtain ⟨r1, traw, hcb, hs1, hc1, he1, hr1⟩ :=
            ihbody body { Pan.decClock s with locals := nl } hdec nctxt
              { Crep.decClock t with locals := tl' } r raw hb hne
              (state_rel_locals (state_rel_decClock hs) nl tl') (code_rel_ctxt hfu hei hc)
              (by rw [hei]; exact he) hlr hlocb
          have hst : state_rel (Pan.fixClock { Pan.decClock s with locals := nl } raw)
              (Crep.fixClock { Crep.decClock t with locals := tl' } traw) :=
            state_rel_fixClock (state_rel_locals (state_rel_decClock hs) nl tl') hs1
          have hc1' : code_rel ctxt raw.code traw.code := code_rel_ctxt hfu.symm hei.symm hc1
          have he1' : excp_rel ctxt.eids raw.eshapes := by rw [← hei]; exact he1
          have hcall : Crep.evaluate (.Call (some (ro, cont, none)) f (dcArgs ctxt args))
              { t with locals := L } =
              crepCallRet (some (ro, cont, none)) { t with locals := L }
                (Crep.fixClock { Crep.decClock t with locals := tl' } traw) r1 := by
            rw [evaluate_call_of _ f _ t L _ _ _ hel' hlk]
            simp only [hb0', Bool.false_eq_true, ite_false, hcb]
          have habr : ∀ c : CrepResult, r1 = some c →
              crepCallRet (some (ro, cont, none)) { t with locals := L }
                (Crep.fixClock { Crep.decClock t with locals := tl' } traw) (some c) =
                .ok (some c, Crep.emptyLocals
                  (Crep.fixClock { Crep.decClock t with locals := tl' } traw)) →
              state_rel s1 (Crep.emptyLocals
                (Crep.fixClock { Crep.decClock t with locals := tl' } traw)) →
              code_rel ctxt s1.code traw.code → excp_rel ctxt.eids s1.eshapes →
              (∀ T : CrepState, T.globals = traw.globals → res_rel ctxt t s1 T res (some c)) →
              ∃ res1 t1, Crep.evaluate (compile ctxt (.DecCall v sh f args p)) t =
                  .ok (res1, t1) ∧
                state_rel s1 t1 ∧ code_rel ctxt s1.code t1.code ∧
                excp_rel ctxt.eids s1.eshapes ∧ res_rel ctxt t s1 t1 res res1 := by
            intro c hr hcr hsr hcode hex hrr
            obtain ⟨X, hX, _⟩ := hfin (Crep.emptyLocals
              (Crep.fixClock { Crep.decClock t with locals := tl' } traw))
            refine ⟨some c, fin (Crep.emptyLocals
                (Crep.fixClock { Crep.decClock t with locals := tl' } traw)),
              H1 _ _ (by rw [hcall, hr, hcr]), ?_, ?_, hex, hrr _ (by rw [hX]; rfl)⟩
            · rw [hX]; exact hsr
            · rw [hX]; exact hcode
          cases r with
          | none => simp only [panDecCallRet] at hev; cases hev; exact absurd rfl hres
          | some r' =>
            cases r' with
            | Error => exact absurd rfl hne
            | Break => simp only [panDecCallRet] at hev; cases hev; exact absurd rfl hres
            | Continue => simp only [panDecCallRet] at hev; cases hev; exact absurd rfl hres
            | TimeOut =>
              simp only [panDecCallRet] at hev
              cases hev
              simp only [res_rel] at hr1
              exact habr .TimeOut hr1 rfl hst hc1' he1' (fun _ _ => rfl)
            | FinalFFI fe =>
              simp only [panDecCallRet] at hev
              cases hev
              simp only [res_rel] at hr1
              exact habr (.FinalFFI fe) hr1 rfl hst hc1' he1' (fun _ _ => rfl)
            | Exception eid ev =>
              simp only [panDecCallRet] at hev
              cases hev
              simp only [res_rel] at hr1
              rw [hei] at hr1
              cases hlk2 : lookup eid ctxt.eids with
              | none => rw [hlk2] at hr1; exact hr1.elim
              | some n =>
                rw [hlk2] at hr1
                refine habr (.Exception n) hr1.1 rfl hst hc1' he1' ?_
                intro T hT
                simp only [res_rel, hlk2]
                refine ⟨by first | rfl | trivial, ?_⟩
                unfold globals_lookup
                rw [hT]
                exact hr1.2
            | Return rv =>
              simp only [panDecCallRet] at hev
              by_cases hse : Pan.shapeEq (Pan.shapeOf rv) sh = true
              · simp only [hse, ite_true] at hev
                have hsh := Pan.shapeEq_eq _ _ hse
                subst hsh
                cases hp : Pan.evaluate p (Pan.setKVar .Local v rv
                    { Pan.fixClock { Pan.decClock s with locals := nl } raw with
                      locals := s.locals }) with
                | error m => rw [hp] at hev; cases hev
                | ok pr =>
                  obtain ⟨r2p, fs⟩ := pr
                  rw [hp] at hev
                  simp only at hev
                  cases hev
                  simp only [res_rel] at hr1
                  obtain ⟨tcl, htcl, hk⟩ := H5
                    (Crep.fixClock { Crep.decClock t with locals := tl' } traw) rv r1 rfl
                    hr1.1 hr1.2.1 hr1.2.2
                  have hfresh : ∀ n ∈ dcNames ctxt (Pan.shapeOf rv), ctxt.vmax < n := by
                    intro n hn; rw [mem_genList] at hn; omega
                  have hl' := locals_rel_dec_entry hl v rv (dcNames ctxt (Pan.shapeOf rv))
                    (Pan.sizeOfShape (Pan.shapeOf rv)) (nodup_genList _ _)
                    (by rw [length_genList, Pan.length_flatten]) hfresh
                    (by intro n hn; rw [mem_genList] at hn; omega)
                  have hl'' : locals_rel (dcNext ctxt v (Pan.shapeOf rv))
                      (insert v rv s.locals) tcl :=
                    locals_rel_congr hl' (fun n _ _ => htcl n)
                  obtain ⟨r2, t2, hcp, hs2, hc2, he2, hr2⟩ :=
                    ihp (Pan.setKVar .Local v rv
                        { Pan.fixClock { Pan.decClock s with locals := nl } raw with
                          locals := s.locals })
                      (by
                        show min (s.clock - 1) raw.clock ≤ s.clock
                        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _))
                      (dcNext ctxt v (Pan.shapeOf rv))
                      { Crep.fixClock { Crep.decClock t with locals := tl' } traw with
                        locals := tcl }
                      res fs hp hres (state_rel_locals hst _ _)
                      (code_rel_ctxt rfl rfl hc1') he1' hl'' hloc.2
                  obtain ⟨X, hX, hXl⟩ := hk r2 t2 hcp
                  obtain ⟨Y, hY, hYl⟩ := hfin { t2 with locals := X }
                  refine ⟨r2, fin { t2 with locals := X }, H1 _ _ (by rw [hcall, hX]),
                    ?_, ?_, he2, ?_⟩
                  · rw [hY]; exact hs2
                  · rw [hY]; exact code_rel_ctxt rfl rfl hc2
                  · rw [hY]
                    refine res_rel_map hr2 rfl rfl ?_
                    intro hlo
                    refine locals_out_dec_exit (ev := Pan.flatten rv) hl hfresh hlo.1 ?_ ?_
                    · intro n x hn hout hlkk
                      exact hlo.2 n x hn hout (by
                        show lookup n tcl = some x
                        rw [htcl n]; exact hlkk)
                    · intro m hm
                      rw [hYl m hm]
                      exact hXl m hm
              · simp only [hse] at hev
                cases hev
                exact absurd rfl hres

theorem correct_decCall (v : Name) (sh : Pan.Shape) (f : Name) (args : List Pan.Exp) (p : Pan.Prog)
    (s : PanState)
    (ihbody : ∀ p' s', s'.clock < s.clock → CorrectAt p' s')
    (ihp : ∀ s', s'.clock ≤ s.clock → CorrectAt p s') :
    CorrectAt (.DecCall v sh f args p) s := by
  intro ctxt t res s1 hev hres hs hc he hl hloc
  by_cases hsz : Pan.sizeOfShape sh = 1
  · have hgen : dcNames ctxt sh = [ctxt.vmax + 1] := by simp [dcNames, genList, hsz]
    refine decCall_core v sh f args p s ihbody ihp ctxt t res s1 hev hres hs hc he hl hloc
      (some (ctxt.vmax + 1)) (compile (dcNext ctxt v sh) p)
      (insert (ctxt.vmax + 1) (.Word 0) t.locals)
      (fun st => { st with locals := Crep.restoreLocal t.locals (ctxt.vmax + 1) st.locals })
      ?_ ?_ ?_ ?_
    · intro r st h
      rw [compile_decCall_one ctxt v sh f args p hsz, evaluate_dec]
      simp only [Crep.eval]
      rw [h]
    · intro st
      refine ⟨_, rfl, ?_⟩
      intro m hm
      rw [hgen] at hm
      exact lookup_restoreLocal_ne (by simpa using hm) _ _
    · exact evalList_locals_congr t _ t.locals _ (fun e he m hm =>
        lookup_insert_ne (by
          have := varsLe_flat hl.2.1 args e he m hm
          omega) _ _)
    · intro cst rv r1 hsh _ h1 _
      have hsz' : Pan.sizeOfShape (Pan.shapeOf rv) = 1 := by rw [hsh]; exact hsz
      have hlen := Pan.length_flatten rv
      rw [hsz'] at hlen
      obtain ⟨w, hfl⟩ : ∃ w, Pan.flatten rv = [w] := by
        cases hf : Pan.flatten rv with
        | nil => rw [hf] at hlen; simp at hlen
        | cons w ws =>
          cases ws with
          | nil => exact ⟨w, rfl⟩
          | cons _ _ => rw [hf] at hlen; simp at hlen
      have hr1 : r1 = some (.Return w) := by rw [h1 hsz', hfl]; rfl
      subst hr1
      refine ⟨insert (ctxt.vmax + 1) w (insert (ctxt.vmax + 1) (.Word 0) t.locals), ?_, ?_⟩
      · intro n
        rw [hgen, hfl]
        simp only [insertMany]
        rw [lookup_insert, lookup_insert, lookup_insert]
        split <;> rfl
      · intro r2 t2 hcp
        refine ⟨t2.locals, ?_, fun _ _ => rfl⟩
        simp only [crepCallRet, lookup_insert_self]
        exact hcp
  · refine decCall_core v sh f args p s ihbody ihp ctxt t res s1 hev hres hs hc he hl hloc
      none (nestedDecs (dcNames ctxt sh) (loadGlobals 0 (dcNames ctxt sh).length)
        (compile (dcNext ctxt v sh) p)) t.locals id ?_ ?_ rfl ?_
    · intro r st h
      rw [compile_decCall_many ctxt v sh f args p hsz]
      exact h
    · intro st
      exact ⟨st.locals, rfl, fun _ _ => rfl⟩
    · intro cst rv r1 hsh h0 _ h2
      have hsz' : Pan.sizeOfShape (Pan.shapeOf rv) ≠ 1 := by rw [hsh]; exact hsz
      refine ⟨insertMany (dcNames ctxt sh) (Pan.flatten rv) t.locals, fun _ => rfl, ?_⟩
      intro r2 t2 hcp
      have hr1 : r1 = some (.Return (.Word 0)) := by
        by_cases c0 : Pan.sizeOfShape (Pan.shapeOf rv) = 0
        · exact h0 c0
        · exact (h2 (by omega)).1
      subst hr1
      have hmap : (loadGlobals 0 (dcNames ctxt sh).length).map
          (Crep.eval { cst with locals := t.locals }) = (Pan.flatten rv).map some := by
        rw [length_genList, ← hsh]
        by_cases c0 : Pan.sizeOfShape (Pan.shapeOf rv) = 0
        · have hlen := Pan.length_flatten rv
          rw [c0] at hlen
          rw [c0, List.eq_nil_of_length_eq_zero hlen]
          simp [loadGlobals]
        · exact eval_loadGlobals_of_lookup (t := { cst with locals := t.locals })
            (h2 (by omega)).2.1
      obtain ⟨X, hX, hXl⟩ := evaluate_nestedDecs (dcNames ctxt sh) _ (Pan.flatten rv)
        { cst with locals := t.locals } (compile (dcNext ctxt v sh) p) r2 t2 hmap
        (by rw [length_loadGlobals])
        (fun n _ e he => by rw [varExp_loadGlobals _ _ e he]; simp) hcp
      exact ⟨X, hX, hXl⟩

end PanZk.Pancake.Compile
