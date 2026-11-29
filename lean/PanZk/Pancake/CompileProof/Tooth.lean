import PanZk.Pancake.CompileProof

/-! Counterexamples showing that hypotheses of `pc_compile_correct` are needed: without them
the compiled program computes a different result. -/

namespace PanZk.Pancake.Compile.Tooth

def panState : PanState :=
  { locals := [("x", .Val (.Word 1)), ("y", .Val (.Word 2))], globals := [("g", .Val (.Word 5))],
    eshapes := [], memaddrs := [], memory := [], sh_memaddrs := [], clock := 0, be := false,
    base_addr := 0, top_addr := 0, code := [], ffi := 0, io_events := [] }

def crepState : CrepState :=
  { locals := [(0, .Word 1), (1, .Word 2)], globals := [], memaddrs := [], memory := [],
    sh_memaddrs := [], clock := 0, be := false, base_addr := 0, top_addr := 0, code := [],
    ffi := 0, io_events := [] }

/-- The variable map that matches the two states. -/
def goodCtxt : Context :=
  { vars := [("x", (.One, [0])), ("y", (.One, [1]))], funcs := [], eids := [], vmax := 1 }

/-- The same map with the two crepLang variables swapped. -/
def badCtxt : Context :=
  { vars := [("x", (.One, [1])), ("y", (.One, [0]))], funcs := [], eids := [], vmax := 1 }

theorem state_rel_tooth : state_rel panState crepState :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem code_rel_tooth (ctxt : Context) : code_rel ctxt panState.code crepState.code := by
  intro f fn h
  simp [panState, lookup] at h

theorem excp_rel_tooth : excp_rel [] panState.eshapes := by
  refine ⟨fun e => by simp [panState, lookup], fun e e' n h => by simp [lookup] at h⟩

theorem lookup_goodVars {x : Name} {a : Pan.Shape} {xs : List Nat}
    (h : lookup x goodCtxt.vars = some (a, xs)) :
    (x = "x" ∧ a = .One ∧ xs = [0]) ∨ (x = "y" ∧ a = .One ∧ xs = [1]) := by
  simp only [goodCtxt, lookup] at h
  by_cases hx : x = "x"
  · subst hx
    simp at h
    exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
  · by_cases hy : x = "y"
    · subst hy
      simp at h
      exact Or.inr ⟨rfl, h.1.symm, h.2.symm⟩
    · simp [hx, hy] at h

/-- The matching map satisfies `locals_rel`, so the theorem applies to it. -/
theorem locals_rel_good : locals_rel goodCtxt panState.locals crepState.locals := by
  refine ⟨⟨?_, ?_⟩, ?_, by simp [KeysDistinct, panState], ?_⟩
  · intro x a xs h
    rcases lookup_goodVars h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  · intro x y a b xs ys hx hy ⟨n, h1, h2⟩
    rcases lookup_goodVars hx with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
      rcases lookup_goodVars hy with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> simp_all
  · intro x a xs h n hn
    rcases lookup_goodVars h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp_all [goodCtxt]
  · intro vname v h
    simp only [panState, lookup] at h
    by_cases hx : vname = "x"
    · subst hx
      simp at h
      subst h
      exact ⟨[0], by simp [goodCtxt, lookup, Pan.shapeOf_val],
        by simp [crepState, lookup, Pan.flatten_val]⟩
    · by_cases hy : vname = "y"
      · subst hy
        simp at h
        subst h
        exact ⟨[1], by simp [goodCtxt, lookup, Pan.shapeOf_val],
          by simp [crepState, lookup, Pan.flatten_val]⟩
      · simp [hx, hy] at h

/-- The swapped map does not satisfy `locals_rel`. -/
theorem not_locals_rel_bad : ¬ locals_rel badCtxt panState.locals crepState.locals := by
  intro h
  obtain ⟨ns, h1, h2⟩ := h.2.2.2 "x" (.Val (.Word 1)) (by simp [panState, lookup])
  simp [badCtxt, lookup] at h1
  rw [← h1.2] at h2
  simp [crepState, lookup, Pan.flatten_val] at h2

def retX : Pan.Prog := .Return (.Var .Local "x")

theorem pan_retX :
    Pan.evaluate retX panState = .ok (some (.Return (.Val (.Word 1))), Pan.emptyLocals panState) := by
  rw [retX, Pan.evaluate]
  simp [Pan.eval, Pan.lookupKVar, panState, lookup, Pan.shapeOf_val, Pan.sizeOfShape_one]

/-- With the matching map every hypothesis of `pc_compile_correct` holds, and it gives the
value of `x`. -/
theorem good_map_correct :
    ∃ t1, Crep.evaluate (compile goodCtxt retX) crepState = .ok (some (.Return (.Word 1)), t1) := by
  obtain ⟨res1, t1, hev, _, _, _, hr⟩ := pc_compile_correct retX panState crepState goodCtxt _ _
    pan_retX (by simp) state_rel_tooth (code_rel_tooth _)
    excp_rel_tooth locals_rel_good (by simp [retX, localisedProg, localisedExp])
  simp only [res_rel] at hr
  have := hr.2.1 (by rw [Pan.shapeOf_val, Pan.sizeOfShape_one])
  simp [Pan.flatten_val] at this
  exact ⟨t1, by rw [hev, this]; rfl⟩

/-- With the swapped map, which fails only `locals_rel`, the compiled `return x` returns the
value of `y`, and the result correspondence fails. -/
theorem wrong_map_caught :
    Crep.evaluate (compile badCtxt retX) crepState =
        .ok (some (.Return (.Word 2)), Crep.emptyLocals crepState) ∧
      ¬ res_rel badCtxt crepState (Pan.emptyLocals panState) (Crep.emptyLocals crepState)
        (some (.Return (.Val (.Word 1)))) (some (.Return (.Word 2))) := by
  constructor
  · rw [retX, compile]
    simp [compileExp, badCtxt, lookup, Pan.sizeOfShape_one, Crep.evaluate, Crep.eval, crepState]
  · intro h
    simp only [res_rel] at h
    have := h.2.1 (by rw [Pan.shapeOf_val, Pan.sizeOfShape_one])
    simp [Pan.flatten_val] at this

def assignZ : Pan.Prog := .Assign .Local "z" (.Const 1)

/-- A panLang program that fails, here an assignment to an undeclared variable, can compile
to a crepLang program that does not: `res ≠ some Error` cannot be dropped. -/
theorem error_not_preserved :
    localisedProg assignZ = true ∧
      Pan.evaluate assignZ panState = .ok (some .Error, panState) ∧
      Crep.evaluate (compile goodCtxt assignZ) crepState = .ok (none, crepState) := by
  refine ⟨by simp [assignZ, localisedProg, localisedExp], ?_, ?_⟩
  · rw [assignZ, Pan.evaluate]
    simp [Pan.eval, Pan.isValidValue, Pan.lookupKVar, panState, lookup]
  · rw [assignZ, compile]
    simp [goodCtxt, lookup, Crep.evaluate]

def retG : Pan.Prog := .Return (.Var .Global "g")

/-- A program that reads a global is not localised, and its translation returns 0 instead
of the global's value: `localisedProg` cannot be dropped. -/
theorem global_not_preserved :
    localisedProg retG = false ∧
      Pan.evaluate retG panState =
        .ok (some (.Return (.Val (.Word 5))), Pan.emptyLocals panState) ∧
      Crep.evaluate (compile goodCtxt retG) crepState =
        .ok (some (.Return (.Word 0)), Crep.emptyLocals crepState) ∧
      ¬ res_rel goodCtxt crepState (Pan.emptyLocals panState) (Crep.emptyLocals crepState)
        (some (.Return (.Val (.Word 5)))) (some (.Return (.Word 0))) := by
  refine ⟨by simp [retG, localisedProg, localisedExp], ?_, ?_, ?_⟩
  · rw [retG, Pan.evaluate]
    simp [Pan.eval, Pan.lookupKVar, panState, lookup, Pan.shapeOf_val, Pan.sizeOfShape_one]
  · rw [retG, compile]
    simp [compileExp, Pan.sizeOfShape_one, Crep.evaluate, Crep.eval]
  · intro h
    simp only [res_rel] at h
    have := h.2.1 (by rw [Pan.shapeOf_val, Pan.sizeOfShape_one])
    simp [Pan.flatten_val] at this

/-- A call whose return target `r` has no variable-map entry and whose handled event `E` has
no identifier. -/
def callNoIds : Pan.Prog :=
  .Call (some (some ⟨.Local, "r"⟩, some ("E", "v", .Skip))) "f" []

def emptyCtxt : Context := { vars := [], funcs := [], eids := [], vmax := 0 }

/-- As upstream `pan_to_crep` does, the translation emits a tail call here. -/
theorem compile_callNoIds : compile emptyCtxt callNoIds = .Call none "f" [] := by
  rw [callNoIds, compile]
  simp [emptyCtxt, lookup, wrapRt]

/-- A crepLang state whose code has `f` return 7. -/
def callState : CrepState :=
  { crepState with clock := 1, code := [("f", ⟨[], .Return (.Const 7)⟩)] }

/-- The tail call passes the callee's return value on. -/
theorem tail_call_returns :
    ∃ t1, Crep.evaluate (.Call none "f" []) callState = .ok (some (.Return (.Word 7)), t1) := by
  rw [evaluate_call]
  simp [Crep.evalList, Crep.lookupCode, callState, lookup, allDistinct, crepCallRet,
    Crep.evaluate, Crep.eval]

/-- The call the port emitted before, with a return part and no handler, drops the callee's
return value and continues: the two translations differ on a normal return. -/
theorem old_call_continues :
    ∃ t1, Crep.evaluate (.Call (some (none, .Skip, none)) "f" []) callState = .ok (none, t1) := by
  rw [evaluate_call]
  simp [Crep.evalList, Crep.lookupCode, callState, lookup, allDistinct, crepCallRet,
    Crep.evaluate, Crep.eval]

end PanZk.Pancake.Compile.Tooth
