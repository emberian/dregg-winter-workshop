import PanZk.Compile.ProcToRegion
import PanZk.Compile.ProcSem
import PanZk.Compile.PanEntry
import Dsig.Compiler.RegionDescriptor.Compile

/-! # From panLang to a dsig descriptor

A panLang program `code` with a parameterless entry function `start` is compiled in four proved
steps:

1. `compileToCrep` translates it to crepLang (`compile_prog_correct`, a port of CakeML's
   `pan_to_crep` correctness);
2. `panEntry` reads the translated entry function as a procedure body (`panEntry_code`), whose
   unrolled semantics `execEntry` agrees with the crepLang call (`execEntry_sound`,
   `execEntry_classify`);
3. `entryRegion` lowers the body to a dsig `Region` computing `execEntry` (`entryRegion_eval`);
4. dsig's `compileRegion` lowers the region to a `CanonicalDescriptor`
   (`compileRegion_sound`, `compileRegion_complete`, `compileRegion_valid`).

The statement of a run is the region's statement for the input words of a state `sIn` and the
output words of a state `sOut`: the variable slots, the memory cells, the clock, the flag `ok`,
and the returned word with the three completion flags.

* `pan_sound`: if the descriptor is satisfiable for `sIn ↦ sOut` with `sOut.m.ok = true`, then
  every panLang run of `start` from a state holding `sIn`'s memory and clock that does not fail
  returns a value whose first word is `sOut.rv` (or a value that is not one word, and then
  `sOut.rv = 0`), and ends with `sOut`'s memory and clock.
* `pan_complete`: if the panLang run returns, and its clock is within the loop bound, there is
  a final state `sOut` with `ok` set whose statement dsig's honest witness satisfies, and that
  `sOut` holds the run's returned word, final memory and clock as in `pan_sound`.

The hypothesis `res ≠ some .Error` of `pan_sound` is the one of `compile_prog_correct` and of
upstream `pan_to_crep`: the translation is only correct for programs whose panLang run does not
fail. `pan_sound_strong` (`PanSafe.lean`) assumes neither the run nor that it does not fail, for
programs that pass a static check. The Lean port of panLang's evaluator returns an error for shared-memory operations
(`ShMemLoad`, `ShMemStore`), which it does not model, so a run that uses them never satisfies
the hypothesis `Pan.evaluate … = .ok …` and is outside both theorems. -/

namespace PanZk.Compile.Proc

open PanZk.Pancake
open PanZk.Pancake.Compile
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld
open Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-- The descriptor of an entry function body. -/
def panDescriptor (L : Layout) (body : Stmt) : CanonicalDescriptor :=
  compileRegion (entryRegion L body)

/-- The public assignment claiming that the entry call takes `sIn` to `sOut`. -/
def panStatement (L : Layout) (body : Stmt) (sIn sOut : St) : TableAssignment :=
  regionStatement (entryRegion L body) (encodeP L sIn) (encodeP L sOut)

/-- The crepLang state the translated program runs from, for a panLang state `s`. -/
def crepOf (s : PanState) (code : List (Name × Pan.Function)) : CrepState :=
  { locals := [], globals := [], memaddrs := s.memaddrs, memory := s.memory,
    sh_memaddrs := s.sh_memaddrs, clock := s.clock, be := s.be, base_addr := s.base_addr,
    top_addr := s.top_addr, code := compileToCrep code, ffi := s.ffi, io_events := s.io_events }

/-- The panLang state `s` holds the memory and clock of `sIn` over the layout `L`. -/
def Holds (L : Layout) (sIn : St) (s : PanState) : Prop :=
  s.memaddrs = addrsFrom L.base sIn.m.mem.length ∧ s.memory = memFrom L.base sIn.m.mem ∧
    s.clock = sIn.m.clock.toNat

/-- What `compile_prog_correct` needs of the program and the initial panLang state. -/
structure PanReady (code : List (Name × Pan.Function)) (s : PanState) : Prop where
  hcode : s.code = code
  hlocals : s.locals = []
  localised : ∀ item ∈ code, localisedProg item.2.body = true
  events : (progEvents code).length < 2 ^ 64
  eshapes : ∀ e, (lookup e s.eshapes).isSome ↔ (lookup e (progEids code)).isSome

theorem crepOf_state_rel (s : PanState) (code : List (Name × Pan.Function)) :
    state_rel s (crepOf s code) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem crepOf_rel {L : Layout} {sIn : St} {s : PanState} (code : List (Name × Pan.Function))
    (h : Holds L sIn s) : Rel L [] sIn (crepOf s code) :=
  ⟨fun i => by simp [crepOf, lookup], h.1, h.2.1, h.2.2⟩

theorem execEntry_shaped (L : Layout) (body : Stmt) (s : St) (hs : s.m.Shaped L) :
    (execEntry L body s).m.Shaped L :=
  exec_shaped L body true _ hs

/-- **Soundness from panLang.** -/
theorem pan_sound (code : List (Name × Pan.Function)) (start : Name) (bound : Nat) (body : Stmt)
    (hentry : panEntry code start bound = some body) (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L []) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (sIn sOut : St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
    (hout : sOut.m.Shaped L) (hok : sOut.m.ok = true)
    (wit : TableAssignment) (hsat : Sat (panDescriptor L body) (panStatement L body sIn sOut) wit)
    (s : PanState) (hready : PanReady code s) (hholds : Holds L sIn s)
    (res : Option PanResult) (s1 : PanState)
    (hev : Pan.evaluate (.Call none start []) s = .ok (res, s1)) (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧ s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  have hb := panEntry_boundsWord hentry hbound
  have hreg := compileRegion_sound (entryRegion L body) (entryRegion_isWord L body hwf hb) hcost
    (encodeP L sIn) (encodeP_lt L sIn) (encodeP L sOut) (encodeP_lt L sOut) wit hsat
  rw [entryRegion_eval L body sIn hin hwf hb] at hreg
  have heq : sOut = execEntry L body sIn := encodeP_inj hout (execEntry_shaped L body sIn hin) hreg
  subst heq
  obtain ⟨cs', hcrep, _, hret⟩ := execEntry_sound L start body sIn (crepOf s code) hwf hin hrun
    (crepOf_rel code hholds) (by simpa [crepOf] using panEntry_code hentry) hok
  obtain ⟨res1, t1, hcrep', hrel1, hres1⟩ := compile_prog_correct code start s (crepOf s code)
    res s1 (crepOf_state_rel s code) hready.hcode rfl hready.hlocals hready.localised hready.events
    hready.eshapes hev hres
  rw [hcrep] at hcrep'
  injection hcrep' with e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  subst e1 e2
  obtain ⟨v, hv, hw⟩ := res_rel_return hres1
  obtain ⟨m1, m2, _, m4, _⟩ := hrel1
  exact ⟨v, hv, hw, m2.trans hret.2.1, m1.trans hret.2.2.1, m4.trans hret.2.2.2⟩

/-- A panLang `Return` is never translated to a crepLang `Error` or `TimeOut`. -/
theorem res_rel_return_not {ctxt : Context} {t t1 : CrepState} {s1 : PanState} {v : Pan.Value}
    {res1 : Option CrepResult} (h : res_rel ctxt t s1 t1 (some (.Return v)) res1) :
    res1 ≠ some .Error ∧ res1 ≠ some .TimeOut := by
  obtain ⟨h0, h1, h2⟩ := h
  rcases Nat.lt_trichotomy (Pan.sizeOfShape (Pan.shapeOf v)) 1 with hlt | heq | hgt
  · rw [h0 (by omega)]; exact ⟨by simp, by simp⟩
  · rw [h1 heq]
    cases (Pan.flatten v).head? <;> exact ⟨by simp, by simp⟩
  · rw [(h2 hgt).1]; exact ⟨by simp, by simp⟩

/-- **Completeness from panLang.** -/
theorem pan_complete (code : List (Name × Pan.Function)) (start : Name) (bound : Nat) (body : Stmt)
    (hentry : panEntry code start bound = some body) (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L []) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (sIn : St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true) (hokIn : sIn.m.ok = true)
    (hclock : sIn.m.clock.toNat ≤ bound)
    (s : PanState) (hready : PanReady code s) (hholds : Holds L sIn s)
    (v : Pan.Value) (s1 : PanState)
    (hev : Pan.evaluate (.Call none start []) s = .ok (some (.Return v), s1)) :
    ∃ sOut : St, sOut.m.Shaped L ∧ sOut.m.ok = true ∧
      Sat (panDescriptor L body) (panStatement L body sIn sOut)
        (regionWitness (entryRegion L body) (encodeP L sIn)) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧ s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  have hb := panEntry_boundsWord hentry hbound
  obtain ⟨res1, t1, hcrep, _, hres1⟩ := compile_prog_correct code start s (crepOf s code)
    _ s1 (crepOf_state_rel s code) hready.hcode rfl hready.hlocals hready.localised hready.events
    hready.eshapes hev (by simp)
  obtain ⟨hne, hnt⟩ := res_rel_return_not hres1
  rcases execEntry_classify L start body sIn (crepOf s code) t1 res1 hwf hin hrun hokIn
      (crepOf_rel code hholds) (by simpa [crepOf] using panEntry_code hentry)
      (panEntry_fits hentry hclock) hcrep with ⟨hok, _⟩ | he | ht
  · have hc := compileRegion_complete (entryRegion L body) (entryRegion_isWord L body hwf hb) hcost
      (encodeP L sIn) (encodeP_lt L sIn)
    rw [entryRegion_eval L body sIn hin hwf hb] at hc
    obtain ⟨v', hv', hw, hm⟩ := pan_sound code start bound body hentry hbound L hwf hcost sIn
      (execEntry L body sIn) hin hrun (execEntry_shaped L body sIn hin) hok _ hc s hready hholds
      _ s1 hev (by simp)
    cases hv'
    exact ⟨execEntry L body sIn, execEntry_shaped L body sIn hin, hok, hc, hw, hm⟩
  · exact absurd he hne
  · exact absurd ht hnt

/-- **Validity.** The descriptor passes dsig's schema validation. -/
theorem pan_valid (L : Layout) (body : Stmt) (hwf : body.WF L []) (hb : body.BoundsWord)
    (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24) :
    validateDescriptor (panDescriptor L body) = .ok () :=
  compileRegion_valid (entryRegion L body) (entryRegion_isWord L body hwf hb) hcost

/-! ## Parameterized entry functions (`fn.params != []`) -/

private theorem compile_args_consts (ctxt : Context) :
    ∀ (args : List Word),
      ((args.map Pan.Exp.Const).map (compileExp ctxt)).foldr (fun item rest => item.1 ++ rest) [] =
        args.map Crep.Exp.Const
  | [] => rfl
  | w :: ws => by
    simp only [List.map_cons, List.foldr_cons, compileExp, List.singleton_append]
    exact congrArg (Crep.Exp.Const w :: ·) (compile_args_consts ctxt ws)

theorem compile_call_consts (ctxt : Context) (start : Name) (args : List Word) :
    compile ctxt (.Call none start (args.map .Const)) = .Call none start (args.map .Const) := by
  rw [compile]
  exact congrArg (Crep.Prog.Call none start) (compile_args_consts ctxt args)

private theorem localisedExps_consts : ∀ (args : List Word),
    localisedExps (args.map Pan.Exp.Const) = true
  | [] => rfl
  | _ :: ws => by simp [localisedExps, localisedExp, localisedExps_consts ws]

/-- Whole-program translation correctness for a parameterized entry call
`.Call none start (args.map .Const)`. -/
theorem compile_prog_correct_params (code : List (Name × Pan.Function)) (start : Name)
    (args : List Word) (s : PanState) (t : CrepState) (res : Option PanResult) (s1 : PanState)
    (hs : state_rel s t) (hsc : s.code = code) (htc : t.code = compileToCrep code)
    (hsl : s.locals = [])
    (hloc : ∀ item ∈ code, localisedProg item.2.body = true)
    (hsize : (progEvents code).length < 2 ^ 64)
    (hdom : ∀ e, (lookup e s.eshapes).isSome ↔ (lookup e (progEids code)).isSome)
    (hev : Pan.evaluate (.Call none start (args.map .Const)) s = .ok (res, s1))
    (hres : res ≠ some .Error) :
    ∃ res1 t1, Crep.evaluate (.Call none start (args.map .Const)) t = .ok (res1, t1) ∧
      state_rel s1 t1 ∧ res_rel (progCtxt code) t s1 t1 res res1 := by
  have hcomp := compile_call_consts (progCtxt code) start args
  obtain ⟨res1, t1, h1, h2, _, _, h5⟩ := pc_compile_correct (.Call none start (args.map .Const)) s t
    (progCtxt code) res s1 hev hres hs
    (by rw [hsc, htc]; exact code_rel_progCtxt code hloc)
    (excp_rel_progEids code s.eshapes hsize hdom)
    (by rw [hsl]; exact locals_rel_progCtxt code t.locals)
    (by simp [localisedProg, localisedExps_consts])
  rw [hcomp] at h1
  exact ⟨res1, t1, h1, h2, h5⟩

/-- The panLang state `s` holds the memory and clock of `sIn`, and `sIn`'s parameter slots hold
the argument words `args`. -/
def HoldsParams (L : Layout) (params : List Nat) (args : List Word) (sIn : St)
    (s : PanState) : Prop :=
  Holds L sIn s ∧ params.length = args.length ∧
    ∀ k (hk : k < params.length), sIn.m.vars.getD params[k] 0 = args.getD k 0

/-- **Soundness from panLang for parameterized entry functions.** -/
theorem pan_params_sound (code : List (Name × Pan.Function)) (start : Name) (bound : Nat)
    (params : List Nat) (body : Stmt)
    (hentry : panEntryParams code start bound = some (params, body)) (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L params) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (args : List Word) (sIn sOut : St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
    (hout : sOut.m.Shaped L) (hok : sOut.m.ok = true)
    (wit : TableAssignment) (hsat : Sat (panDescriptor L body) (panStatement L body sIn sOut) wit)
    (s : PanState) (hready : PanReady code s) (hholds : HoldsParams L params args sIn s)
    (res : Option PanResult) (s1 : PanState)
    (hev : Pan.evaluate (.Call none start (args.map .Const)) s = .ok (res, s1))
    (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧ s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  have hb := panEntryParams_boundsWord hentry hbound
  have hreg := compileRegion_sound (entryRegion L body)
    (entryRegion_isWord_scope L params body hwf hb) hcost
    (encodeP L sIn) (encodeP_lt L sIn) (encodeP L sOut) (encodeP_lt L sOut) wit hsat
  rw [entryRegion_eval_scope L params body sIn hin hwf hb] at hreg
  have heq : sOut = execEntry L body sIn := encodeP_inj hout (execEntry_shaped L body sIn hin) hreg
  subst heq
  obtain ⟨cs', hcrep, _, hret⟩ := execEntry_params_sound L start params args body sIn (crepOf s code)
    hwf hin hrun hholds.1 (by simpa [crepOf] using panEntryParams_code hentry)
    (panEntryParams_nodup hentry) hholds.2.1 hholds.2.2 hok
  obtain ⟨res1, t1, hcrep', hrel1, hres1⟩ := compile_prog_correct_params code start args s
    (crepOf s code) res s1 (crepOf_state_rel s code) hready.hcode rfl hready.hlocals
    hready.localised hready.events hready.eshapes hev hres
  rw [hcrep] at hcrep'
  injection hcrep' with e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  subst e1 e2
  obtain ⟨v, hv, hw⟩ := res_rel_return hres1
  obtain ⟨m1, m2, _, m4, _⟩ := hrel1
  exact ⟨v, hv, hw, m2.trans hret.2.1, m1.trans hret.2.2.1, m4.trans hret.2.2.2⟩

/-- **Completeness from panLang for parameterized entry functions.** -/
theorem pan_params_complete (code : List (Name × Pan.Function)) (start : Name) (bound : Nat)
    (params : List Nat) (body : Stmt)
    (hentry : panEntryParams code start bound = some (params, body)) (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L params) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (args : List Word) (sIn : St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
    (hokIn : sIn.m.ok = true) (hclock : sIn.m.clock.toNat ≤ bound)
    (s : PanState) (hready : PanReady code s) (hholds : HoldsParams L params args sIn s)
    (v : Pan.Value) (s1 : PanState)
    (hev : Pan.evaluate (.Call none start (args.map .Const)) s = .ok (some (.Return v), s1)) :
    ∃ sOut : St, sOut.m.Shaped L ∧ sOut.m.ok = true ∧
      Sat (panDescriptor L body) (panStatement L body sIn sOut)
        (regionWitness (entryRegion L body) (encodeP L sIn)) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧ s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  have hb := panEntryParams_boundsWord hentry hbound
  obtain ⟨res1, t1, hcrep, _, hres1⟩ := compile_prog_correct_params code start args s
    (crepOf s code) _ s1 (crepOf_state_rel s code) hready.hcode rfl hready.hlocals
    hready.localised hready.events hready.eshapes hev (by simp)
  obtain ⟨hne, hnt⟩ := res_rel_return_not hres1
  rcases execEntry_params_classify L start params args body sIn (crepOf s code) t1 res1 hwf hin hrun
      hokIn hholds.1 (by simpa [crepOf] using panEntryParams_code hentry)
      (panEntryParams_nodup hentry) hholds.2.1 hholds.2.2
      (panEntryParams_fits hentry hclock) hcrep with ⟨hok, _⟩ | he | ht
  · have hc := compileRegion_complete (entryRegion L body)
      (entryRegion_isWord_scope L params body hwf hb) hcost
      (encodeP L sIn) (encodeP_lt L sIn)
    rw [entryRegion_eval_scope L params body sIn hin hwf hb] at hc
    obtain ⟨v', hv', hw, hm⟩ := pan_params_sound code start bound params body hentry hbound L hwf
      hcost args sIn (execEntry L body sIn) hin hrun (execEntry_shaped L body sIn hin) hok _ hc s
      hready hholds _ s1 hev (by simp)
    cases hv'
    exact ⟨execEntry L body sIn, execEntry_shaped L body sIn hin, hok, hc, hw, hm⟩
  · exact absurd he hne
  · exact absurd ht hnt

/-- **Validity** for a parameterized entry function. -/
theorem pan_params_valid (L : Layout) (params : List Nat) (body : Stmt) (hwf : body.WF L params)
    (hb : body.BoundsWord) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24) :
    validateDescriptor (panDescriptor L body) = .ok () :=
  compileRegion_valid (entryRegion L body) (entryRegion_isWord_scope L params body hwf hb) hcost

end PanZk.Compile.Proc
