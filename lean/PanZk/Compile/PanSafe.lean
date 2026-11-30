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

end PanZk.Compile.Proc
