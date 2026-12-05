import PanZk.Compile.PanCorrect
import PanZk.Pancake.CompileProof.SafeProg

/-! # Soundness from panLang for checked programs

`pan_sound` concludes only about a panLang run that is assumed to exist and not to fail, because
the translation to crepLang is a forward simulation: a panLang program whose run fails can
translate to one whose run succeeds (`Tooth.error_not_preserved`). `PanSafe code start` is the
static check of `safeProg` (`SafeCheck.lean`) on the parameterless entry function, decided by
`panSafeB`. For a checked program the run exists (`entry_total`), and if it failed, the crepLang
run of the translation would fail too (`entry_error_reflected`), so it cannot be the run that
`execEntry_sound` gets from a satisfying witness.

* `pan_sound_strong`: if the descriptor is satisfiable for `sIn ↦ sOut` with `sOut.m.ok = true`
  and the program passes the check, then the panLang run of `start` from every ready state
  holding `sIn`'s memory and clock returns, with a value whose first word is `sOut.rv` (or a
  value that is not one word, and then `sOut.rv = 0`), and ends with `sOut`'s memory and clock.

The check rejects calls, exceptions, external calls, 32-bit and byte memory operations, globals
and shared memory, none of which a body `panEntry` accepts contains; it allows returned values of
up to 32 words, as panLang does (`panEntry` itself accepts only one). The failures it leaves to
the run are loads and stores outside `memaddrs`, and a body that ends without returning or with
`break` or `continue`; both are reflected (`entry_error_reflected`). `PanSafeTooth.lean` shows
that the clauses on assignments and fields cannot be dropped. -/

namespace PanZk.Compile.Proc

open PanZk.Pancake
open PanZk.Pancake.Compile
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld
open Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-- The entry function `start` is parameterless and its body passes `safeProg` with no locals
in scope. -/
def PanSafe (code : List (Name × Pan.Function)) (start : Name) : Prop :=
  ∃ fn, lookup start code = some fn ∧ fn.params = [] ∧ safeProg [] fn.body = true

/-- Decides `PanSafe`. -/
def panSafeB (code : List (Name × Pan.Function)) (start : Name) : Bool :=
  match lookup start code with
  | some fn => fn.params.isEmpty && safeProg [] fn.body
  | none => false

theorem panSafeB_iff (code : List (Name × Pan.Function)) (start : Name) :
    panSafeB code start = true ↔ PanSafe code start := by
  unfold panSafeB PanSafe
  cases h : lookup start code with
  | none => simp
  | some fn => simp [List.isEmpty_iff]

/-- **Soundness from panLang, for checked programs.** No run is assumed: the panLang call of the
entry function returns. -/
theorem pan_sound_strong (code : List (Name × Pan.Function)) (start : Name) (bound : Nat)
    (body : Stmt) (hentry : panEntry code start bound = some body) (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L []) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (sIn sOut : St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
    (hout : sOut.m.Shaped L) (hok : sOut.m.ok = true)
    (wit : TableAssignment) (hsat : Sat (panDescriptor L body) (panStatement L body sIn sOut) wit)
    (hsafe : PanSafe code start)
    (s : PanState) (hready : PanReady code s) (hholds : Holds L sIn s) :
    ∃ v s1, Pan.evaluate (.Call none start []) s = .ok (some (.Return v), s1) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧ s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  obtain ⟨fn, hfn, hp, hbody⟩ := hsafe
  obtain ⟨res, s1, hev⟩ := entry_total code start fn hfn hp hbody s hready.hcode
  have hres : res ≠ some .Error := by
    rintro rfl
    obtain ⟨t1, ht1⟩ := entry_error_reflected code start fn hfn hp hbody s (crepOf s code) s1
      (crepOf_state_rel s code) hready.hcode rfl hready.hlocals hready.localised hready.events
      hready.eshapes hev
    have hb := panEntry_boundsWord hentry hbound
    have hreg := compileRegion_sound (entryRegion L body) (entryRegion_isWord L body hwf hb) hcost
      (encodeP L sIn) (encodeP_lt L sIn) (encodeP L sOut) (encodeP_lt L sOut) wit hsat
    rw [entryRegion_eval L body sIn hin hwf hb] at hreg
    have heq : sOut = execEntry L body sIn :=
      encodeP_inj hout (execEntry_shaped L body sIn hin) hreg
    subst heq
    obtain ⟨cs', hcrep, _, _⟩ := execEntry_sound L start body sIn (crepOf s code) hwf hin hrun
      (crepOf_rel code hholds) (by simpa [crepOf] using panEntry_code hentry) hok
    rw [hcrep] at ht1
    cases ht1
  obtain ⟨v, rfl, hv⟩ := pan_sound code start bound body hentry hbound L hwf hcost sIn sOut hin
    hrun hout hok wit hsat s hready hholds res s1 hev hres
  exact ⟨v, s1, hev, hv⟩

/-! ## Static safety and unconditional soundness for parameterized entry functions -/

/-- The entry function `start` takes `nargs` distinct word-shaped parameters and its body passes
`safeProg` under that parameter environment. -/
def PanSafeParams (code : List (Name × Pan.Function)) (start : Name) (nargs : Nat) : Prop :=
  ∃ fn, lookup start code = some fn ∧
    fn.params.length = nargs ∧
    (fn.params.map Pan.Param.name).Nodup ∧
    (∀ p ∈ fn.params, p.shape = .One) ∧
    safeProg (fn.params.map fun p => (p.name, p.shape)) fn.body = true

/-- Decides `PanSafeParams`. -/
def panSafeParamsB (code : List (Name × Pan.Function)) (start : Name) (nargs : Nat) : Bool :=
  match lookup start code with
  | some fn =>
    (fn.params.length == nargs) &&
    allDistinct (fn.params.map Pan.Param.name) &&
    fn.params.all (fun p => Pan.shapeEq p.shape .One) &&
    safeProg (fn.params.map fun p => (p.name, p.shape)) fn.body
  | none => false

theorem panSafeParamsB_iff (code : List (Name × Pan.Function)) (start : Name) (nargs : Nat) :
    panSafeParamsB code start nargs = true ↔ PanSafeParams code start nargs := by
  unfold panSafeParamsB PanSafeParams
  cases h : lookup start code with
  | none => simp
  | some fn =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨⟨⟨hlen, hdist⟩, hall⟩, hsafe⟩
      refine ⟨hlen, (allDistinct_iff_nodup _).mp hdist, ?_, hsafe⟩
      intro p hp
      exact Pan.shapeEq_eq p.shape .One (List.all_eq_true.mp hall p hp)
    · rintro ⟨hlen, hnd, hone, hsafe⟩
      refine ⟨⟨⟨hlen, (allDistinct_iff_nodup _).mpr hnd⟩, ?_⟩, hsafe⟩
      exact List.all_eq_true.mpr fun p hp => by rw [hone p hp]; rfl

private theorem pan_evalList_consts (s : PanState) :
    ∀ (args : List Word),
      Pan.evalList s (args.map Pan.Exp.Const) = some (args.map fun w => Pan.Value.Val (.Word w))
  | [] => by simp [Pan.evalList]
  | w :: ws => by
    simp only [List.map_cons]
    rw [Pan.evalList]
    simp [Pan.eval, Pan.valWord, pan_evalList_consts s ws]

private theorem flatten_struct_words :
    ∀ (args : List Word),
      Pan.flatten (.Struct (args.map fun w => Pan.Value.Val (.Word w))) = args.map WordLab.Word
  | [] => by simp [Pan.flatten_struct_nil]
  | w :: ws => by
    rw [List.map_cons, Pan.flatten_struct_cons, flatten_struct_words ws]
    simp [Pan.flatten]

private theorem pan_lookupCode_params {code : List (Name × Pan.Function)} {start : Name}
    {fn : Pan.Function} {args : List Word}
    (hfn : lookup start code = some fn)
    (hlen : fn.params.length = args.length)
    (hnd : (fn.params.map Pan.Param.name).Nodup)
    (hone : ∀ p ∈ fn.params, p.shape = .One) :
    Pan.lookupCode code start (args.map fun w => Pan.Value.Val (.Word w)) =
      some (fn.body, (fn.params.map Pan.Param.name).zip (args.map fun w => Pan.Value.Val (.Word w))) := by
  have hall : (fn.params.zip (args.map fun w => Pan.Value.Val (.Word w))).all
      (fun item => Pan.shapeEq item.1.shape (Pan.shapeOf item.2)) = true := by
    refine List.all_eq_true.mpr fun item hi => ?_
    have h1 := List.of_mem_zip hi
    rw [hone item.1 h1.1]
    obtain ⟨w, _, hw⟩ := List.mem_map.mp h1.2
    rw [← hw]; rw [Pan.shapeOf]; exact shapeEq_refl _
  unfold Pan.lookupCode
  simp [hfn, (allDistinct_iff_nodup _).mpr hnd, hlen, hall]

private theorem typedLocals_params :
    ∀ (params : List Pan.Param) (args : List Word),
      params.length = args.length →
      (∀ p ∈ params, p.shape = .One) →
      TypedLocals (params.map fun p => (p.name, p.shape))
        ((params.map Pan.Param.name).zip (args.map fun w => Pan.Value.Val (.Word w)))
  | [], [], _, _ => typedLocals_nil _
  | p :: ps, w :: ws, hlen, hone => by
    intro x sh hx
    simp only [List.map_cons, List.zip_cons_cons, lookup] at hx ⊢
    by_cases hxp : x = p.name
    · subst hxp
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hx ⊢
      subst hx
      exact ⟨.Val (.Word w), rfl, by simp [Pan.shapeOf, hone p List.mem_cons_self]⟩
    · have hb : (x == p.name) = false := by simpa using hxp
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      exact typedLocals_params ps ws (by simpa using hlen)
        (fun q hq => hone q (List.mem_cons_of_mem _ hq)) x sh hx

/-- **The entry call of a checked parameterized function is defined.** -/
theorem entry_total_params (code : List (Name × Pan.Function)) (start : Name)
    (fn : Pan.Function) (args : List Word)
    (hfn : lookup start code = some fn)
    (hlen : fn.params.length = args.length)
    (hnd : (fn.params.map Pan.Param.name).Nodup)
    (hone : ∀ p ∈ fn.params, p.shape = .One)
    (hsafe : safeProg (fn.params.map fun p => (p.name, p.shape)) fn.body = true)
    (s : PanState) (hsc : s.code = code) :
    ∃ res s1, Pan.evaluate (.Call none start (args.map .Const)) s = .ok (res, s1) := by
  have hlc := pan_lookupCode_params (hsc ▸ hfn) hlen hnd hone
  rw [pan_evaluate_call, pan_evalList_consts]
  simp only [hlc]
  split
  · exact ⟨_, _, rfl⟩
  · obtain ⟨⟨r, raw⟩, hb⟩ := safe_total fn.body
      { Pan.decClock s with
          locals := (fn.params.map Pan.Param.name).zip (args.map fun w => Pan.Value.Val (.Word w)) }
      (fn.params.map fun p => (p.name, p.shape)) hsafe
    rw [hb]
    simp only
    cases r with
    | none => simp [panCallRet]
    | some r => cases r <;> simp [panCallRet]

private theorem localisedExps_consts' : ∀ (args : List Word),
    localisedExps (args.map Pan.Exp.Const) = true
  | [] => rfl
  | _ :: ws => by simp [localisedExps, localisedExp, localisedExps_consts' ws]

/-- **Failing checked parameterized entry calls fail in crepLang.** -/
theorem entry_error_reflected_params (code : List (Name × Pan.Function)) (start : Name)
    (fn : Pan.Function) (args : List Word)
    (hfn : lookup start code = some fn)
    (hlen : fn.params.length = args.length)
    (hnd : (fn.params.map Pan.Param.name).Nodup)
    (hone : ∀ p ∈ fn.params, p.shape = .One)
    (hsafe : safeProg (fn.params.map fun p => (p.name, p.shape)) fn.body = true)
    (s : PanState) (t : CrepState) (s1 : PanState)
    (hs : state_rel s t) (hsc : s.code = code) (htc : t.code = compileToCrep code)
    (hsl : s.locals = [])
    (hloc : ∀ item ∈ code, localisedProg item.2.body = true)
    (hsize : (progEvents code).length < 2 ^ 64)
    (hdom : ∀ e, (lookup e s.eshapes).isSome ↔ (lookup e (progEids code)).isSome)
    (hev : Pan.evaluate (.Call none start (args.map .Const)) s = .ok (some .Error, s1)) :
    ∃ t1, Crep.evaluate (.Call none start (args.map .Const)) t = .ok (some .Error, t1) := by
  have hc : code_rel (progCtxt code) s.code t.code := by
    rw [hsc, htc]; exact code_rel_progCtxt code hloc
  have he := excp_rel_progEids code s.eshapes hsize hdom
  have hl : locals_rel (progCtxt code) s.locals t.locals := by
    rw [hsl]; exact locals_rel_progCtxt code t.locals
  have hlc := pan_lookupCode_params (hsc ▸ hfn) hlen hnd hone
  have hevl := pan_evalList_consts s args
  obtain ⟨nctxt, tl', hf, heid, _, _, hclc, hl'⟩ :=
    call_setup (args := args.map .Const) hs hc hl hevl (localisedExps_consts' args) hlc
  rw [flatten_struct_words] at hclc
  rw [pan_evaluate_call, hevl] at hev
  simp only [hlc] at hev
  rw [evaluate_call, evalList_consts]
  simp only [hclc]
  have hclk : s.clock = t.clock := hs.2.2.2.1
  by_cases h0 : s.clock = 0
  · simp only [h0, beq_self_eq_true, ite_true] at hev
    cases hev
  · have hb0 : (s.clock == 0) = false := by simpa using h0
    have hb0' : (t.clock == 0) = false := by rw [← hclk]; exact hb0
    simp only [hb0, Bool.false_eq_true, ite_false] at hev
    simp only [hb0', Bool.false_eq_true, ite_false]
    let panLocs := (fn.params.map Pan.Param.name).zip (args.map fun w => Pan.Value.Val (.Word w))
    have hs' : state_rel { Pan.decClock s with locals := panLocs }
        { Crep.decClock t with locals := tl' } :=
      state_rel_locals (state_rel_decClock hs) _ _
    have hc' : code_rel nctxt ({ Pan.decClock s with locals := panLocs } : PanState).code
        ({ Crep.decClock t with locals := tl' } : CrepState).code := code_rel_ctxt hf heid hc
    have he' : excp_rel nctxt.eids ({ Pan.decClock s with locals := panLocs } : PanState).eshapes := by
      rw [heid]; exact he
    have hlp := localisedProg_of_safe fn.body (fn.params.map fun p => (p.name, p.shape)) hsafe
    cases hb : Pan.evaluate fn.body { Pan.decClock s with locals := panLocs } with
    | error m => rw [hb] at hev; cases hev
    | ok pr =>
      obtain ⟨r, raw⟩ := pr
      rw [hb] at hev
      simp only at hev
      cases r with
      | none =>
        obtain ⟨r1, t1, hcb, -, -, -, hr1⟩ := pc_compile_correct fn.body _ _ nctxt none raw hb
          (by simp) hs' hc' he' hl' hlp
        obtain ⟨rfl, -⟩ := hr1
        rw [hcb]; exact ⟨_, rfl⟩
      | some r' =>
        cases r' with
        | Break =>
          obtain ⟨r1, t1, hcb, -, -, -, hr1⟩ := pc_compile_correct fn.body _ _ nctxt _ raw hb
            (by simp) hs' hc' he' hl' hlp
          obtain ⟨rfl, -⟩ := hr1
          rw [hcb]; exact ⟨_, rfl⟩
        | Continue =>
          obtain ⟨r1, t1, hcb, -, -, -, hr1⟩ := pc_compile_correct fn.body _ _ nctxt _ raw hb
            (by simp) hs' hc' he' hl' hlp
          obtain ⟨rfl, -⟩ := hr1
          rw [hcb]; exact ⟨_, rfl⟩
        | Error =>
          obtain ⟨t1, hcb⟩ := safe_error_reflected fn.body _
            (fn.params.map fun p => (p.name, p.shape)) nctxt _ raw hsafe
            (typedLocals_params fn.params args hlen hone) hb hs' hc' he' hl'
          rw [hcb]; exact ⟨_, rfl⟩
        | TimeOut => simp [panCallRet] at hev
        | Return _ => simp [panCallRet] at hev
        | Exception _ _ => simp [panCallRet] at hev
        | FinalFFI _ => simp [panCallRet] at hev

/-- **Soundness from panLang for checked parameterized entry functions.**
Discharges both `hev` and `res ≠ some .Error` directly via `PanSafeParams`. -/
theorem pan_params_sound_strong (code : List (Name × Pan.Function)) (start : Name) (bound : Nat)
    (params : List Nat) (body : Stmt)
    (hentry : panEntryParams code start bound = some (params, body)) (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L params) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (args : List Word) (sIn sOut : St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
    (hout : sOut.m.Shaped L) (hok : sOut.m.ok = true)
    (wit : TableAssignment) (hsat : Sat (panDescriptor L body) (panStatement L body sIn sOut) wit)
    (hsafe : PanSafeParams code start args.length)
    (s : PanState) (hready : PanReady code s) (hholds : HoldsParams L params args sIn s) :
    ∃ v s1, Pan.evaluate (.Call none start (args.map .Const)) s = .ok (some (.Return v), s1) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧ s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  obtain ⟨fn, hfn, hlen, hnd, hone, hbody⟩ := hsafe
  obtain ⟨res, s1, hev⟩ := entry_total_params code start fn args hfn hlen hnd hone hbody s hready.hcode
  have hres : res ≠ some .Error := by
    rintro rfl
    obtain ⟨t1, ht1⟩ := entry_error_reflected_params code start fn args hfn hlen hnd hone hbody
      s (crepOf s code) s1 (crepOf_state_rel s code) hready.hcode rfl hready.hlocals
      hready.localised hready.events hready.eshapes hev
    have hb := panEntryParams_boundsWord hentry hbound
    have hreg := compileRegion_sound (entryRegion L body)
      (entryRegion_isWord_scope L params body hwf hb) hcost
      (encodeP L sIn) (encodeP_lt L sIn) (encodeP L sOut) (encodeP_lt L sOut) wit hsat
    rw [entryRegion_eval_scope L params body sIn hin hwf hb] at hreg
    have heq : sOut = execEntry L body sIn :=
      encodeP_inj hout (execEntry_shaped L body sIn hin) hreg
    subst heq
    obtain ⟨cs', hcrep, _, _⟩ := execEntry_params_sound L start params args body sIn (crepOf s code)
      hwf hin hrun hholds.1 (by simpa [crepOf] using panEntryParams_code hentry)
      (panEntryParams_nodup hentry) hholds.2.1 hholds.2.2 hok
    rw [hcrep] at ht1
    cases ht1
  obtain ⟨v, rfl, hv⟩ := pan_params_sound code start bound params body hentry hbound L hwf hcost
    args sIn sOut hin hrun hout hok wit hsat s hready hholds res s1 hev hres
  exact ⟨v, s1, hev, hv⟩

/-! ### Concrete parameterized entry example -/

/-- `fun add2(1 x, 1 y) { return x + y; }` -/
def addTwoCode : List (Name × Pan.Function) :=
  [("add2", ⟨[⟨"x", .One⟩, ⟨"y", .One⟩],
    .Return (.Op .Add [.Var .Local "x", .Var .Local "y"])⟩)]

/-- Concrete end-to-end witness that `addTwoCode` passes `panSafeParamsB` and `panEntryParams`,
and evaluates `add2(17, 25) = 42` in both `execEntry` and `Pan.evaluate`. -/
theorem addTwoCode_example :
    panSafeParamsB addTwoCode "add2" 2 = true ∧
    ∃ body, panEntryParams addTwoCode "add2" 0 = some ([0, 1], body) ∧
      (execEntry ⟨2, 0, 0⟩ body ⟨⟨[17#64, 25#64], [], 5#64, true⟩, false, 0, false, false⟩).m.ok = true ∧
      (execEntry ⟨2, 0, 0⟩ body ⟨⟨[17#64, 25#64], [], 5#64, true⟩, false, 0, false, false⟩).rv = 42#64 := by
  refine ⟨?_, .ret (.op .Add (.var 0) (.var 1)), ?_, by decide, by decide⟩
  · simp [panSafeParamsB, addTwoCode, lookup, allDistinct, Pan.shapeEq, safeProg, typeExp,
      typeOnes, isOne, opArity, Pan.sizeOfShape]
  · simp [panEntryParams, panEntryProgParams, addTwoCode, compileToCrep, compileFunction,
      makeVarMap, withShape, genList, Pan.sizeOfShape, compile, compileExp,
      cexpHeads, lookup, Stmt.ofCrep, FExp.ofCrep, expIds, nub]; decide

end PanZk.Compile.Proc
