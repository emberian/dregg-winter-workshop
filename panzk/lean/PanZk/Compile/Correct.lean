import PanZk.Compile.ToRegion
import PanZk.Compile.FragSem
import Dsig.Compiler.RegionDescriptor.Compile

/-! # The compiler and its correctness

A fragment statement is compiled in two steps that are proved separately:

* `fragRegion` (`ToRegion.lean`) translates it to dsig's `PureStmt` and lowers that with dsig's
  `lowerPanToRegion` to a `Region` on the state ports, and `fragRegion_eval` says the region
  computes the unrolled semantics `mexec`;
* dsig's `compileRegion` lowers the region to a `CanonicalDescriptor`, and
  `compileRegion_sound` / `compileRegion_complete` say the descriptor is satisfiable exactly
  for the region's input and output words.

With `mexec_sound` and `mexec_complete` this gives:

* `compile_sound`: if the descriptor is satisfiable with the words of `sIn` as public inputs
  and the words of `sOut` with `ok = 1` as public outputs, crepLang evaluates the program from
  `sIn` to `sOut` normally;
* `compile_complete`: a normal crepLang evaluation whose initial clock is within every loop
  bound has a final state for which dsig's honest witness satisfies the descriptor. -/

namespace PanZk.Compile

open PanZk.Pancake
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld
open Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-- The descriptor of a statement. -/
def compileDescriptor (L : Layout) (p : FStmt) : CanonicalDescriptor :=
  compileRegion (fragRegion L p)

/-- A structural bound on the number of table rows the statement needs. -/
def compileCost (L : Layout) (p : FStmt) : Nat := regionCost (fragRegion L p)

/-- The state with its flag set: what a statement is run from, and what it must end in. -/
def accepted (s : MSt) : MSt := { s with ok := true }

/-- The public input words of a statement run from `sIn`. -/
def inputWords (L : Layout) (sIn : MSt) : Fin (nPorts L) → Nat := encode L (accepted sIn)

/-- The public assignment claiming that the program takes `sIn` to `sOut` and ends normally. -/
def statementOf (L : Layout) (p : FStmt) (sIn sOut : MSt) : TableAssignment :=
  regionStatement (fragRegion L p) (inputWords L sIn) (encode L (accepted sOut))

theorem expOk_constsOk {k : Nat} : ∀ e : PureExp k, Sim.expOk e → e.constsOk
  | .const _, h => h
  | .var _, _ => trivial
  | .bin op a b, h => ⟨by cases op <;> simp_all [Sim.expOk, Sim.opOk, BOp.IsWord], expOk_constsOk a h.2.1, expOk_constsOk b h.2.2⟩

theorem stmtOk_constsOk {k : Nat} : ∀ st : PureStmt k, Sim.stmtOk st → st.constsOk
  | .assign _ e, h => expOk_constsOk e h
  | .seq a b, h => ⟨stmtOk_constsOk a h.1, stmtOk_constsOk b h.2⟩
  | .ite c t e, h => ⟨expOk_constsOk c h.1, stmtOk_constsOk t h.2.1, stmtOk_constsOk e h.2.2⟩
  | .rep _ b, h => stmtOk_constsOk b h.2

theorem zeros_isWord : ∀ n : Nat, (zeros n).IsWord
  | 0 => trivial
  | n + 1 => ⟨zeros_isWord n, (by decide : (0 : Nat) < W64)⟩

/-- The region of a statement uses only the constructors dsig's lowering handles. -/
theorem fragRegion_isWord (L : Layout) (p : FStmt) (hwf : p.WF L) (hb : p.BoundsWord) :
    (fragRegion L p).IsWord :=
  ⟨⟨trivial, zeros_isWord _⟩,
    lowerPanToRegion_isWord _ (stmtOk_constsOk _ (fragStmt_stmtOk L p hwf hb)), trivial⟩

/-- Every compiled descriptor passes dsig's schema validation, the check the Rust loader repeats. -/
theorem compile_valid (L : Layout) (p : FStmt) (hwf : p.WF L) (hb : p.BoundsWord)
    (hfit : compileCost L p ≤ 2 ^ 24) : validateDescriptor (compileDescriptor L p) = .ok () :=
  compileRegion_valid (fragRegion L p) (fragRegion_isWord L p hwf hb) hfit

/-- **Soundness.** A satisfying witness for the statement `sIn ↦ sOut` exists only if crepLang
evaluates the program from `sIn` to `sOut` and ends normally. -/
theorem compile_sound (L : Layout) (amb : CrepState) (p : FStmt) (sIn sOut : MSt)
    (hwf : p.WF L) (hb : p.BoundsWord) (hin : sIn.Shaped L) (hout : sOut.Shaped L)
    (hfit : compileCost L p ≤ 2 ^ 24) (wit : TableAssignment)
    (hsat : Sat (compileDescriptor L p) (statementOf L p sIn sOut) wit) :
    Crep.evaluate p.toCrep (sIn.toCrep amb L.base) = .ok (none, sOut.toCrep amb L.base) := by
  have hreg := compileRegion_sound (fragRegion L p) (fragRegion_isWord L p hwf hb) hfit
    (inputWords L sIn) (encode_lt L _) (encode L (accepted sOut)) (encode_lt L _) wit hsat
  rw [inputWords, fragRegion_eval L p (accepted sIn) hin hwf hb] at hreg
  obtain ⟨hv, hm, hc, hok⟩ := encode_inj (s := accepted sOut) hout
    (mexec_shaped L p true (accepted sIn) hin) hreg
  have h := mexec_sound L amb p (accepted sIn) hwf hin hok.symm
  simp only [MSt.toCrep] at h ⊢
  rw [show sOut.vars = _ from hv, show sOut.mem = _ from hm, show sOut.clock = _ from hc]
  exact h

/-- Acceptance by the executable unrolling certifies both its dynamic loop
budgets and the honest descriptor witness for the resulting state. -/
theorem compile_of_mexec_ok (L : Layout) (p : FStmt) (sIn : MSt)
    (hwf : p.WF L) (hb : p.BoundsWord) (hin : sIn.Shaped L)
    (cost : compileCost L p ≤ 2 ^ 24) (ok : (mexec L p true (accepted sIn)).ok = true) :
    p.FitsExec L (accepted sIn) ∧
      Sat (compileDescriptor L p) (statementOf L p sIn (mexec L p true (accepted sIn)))
        (regionWitness (fragRegion L p) (inputWords L sIn)) := by
  have hc := compileRegion_complete (fragRegion L p) (fragRegion_isWord L p hwf hb) cost
    (inputWords L sIn) (encode_lt L _)
  rw [inputWords, fragRegion_eval L p (accepted sIn) hin hwf hb] at hc
  have e : accepted (mexec L p true (accepted sIn)) = mexec L p true (accepted sIn) := by
    cases hmx : mexec L p true (accepted sIn) with
    | mk vars mem clock valid =>
      have : valid = true := by simpa [hmx] using ok
      simp [accepted, this]
  refine ⟨fitsExec_of_mexec_ok L p _ ok, ?_⟩
  simpa [statementOf, inputWords, compileDescriptor, e] using hc

/-- **Completeness.** If crepLang evaluates the program from `sIn` normally, and the initial
clock is within every loop bound, then the statement `sIn ↦ sOut` for the final state `sOut`
is satisfied by dsig's honest witness for the region. -/
theorem compile_complete (L : Layout) (amb : CrepState) (p : FStmt) (sIn : MSt)
    (hwf : p.WF L) (hb : p.BoundsWord) (hin : sIn.Shaped L) (hclock : p.Fits sIn.clock.toNat)
    (hfit : compileCost L p ≤ 2 ^ 24) (cs' : CrepState)
    (h : Crep.evaluate p.toCrep (sIn.toCrep amb L.base) = .ok (none, cs')) :
    ∃ sOut : MSt, sOut.Shaped L ∧ cs' = sOut.toCrep amb L.base ∧
      Sat (compileDescriptor L p) (statementOf L p sIn sOut)
        (regionWitness (fragRegion L p) (inputWords L sIn)) := by
  have hok := mexec_complete L amb p (accepted sIn) hwf hin rfl hclock cs' h
  have hsound := mexec_sound L amb p (accepted sIn) hwf hin hok
  have hm := mexec_shaped L p true (accepted sIn) hin
  refine ⟨mexec L p true (accepted sIn), hm, ?_, ?_⟩
  · have e : Crep.evaluate p.toCrep (sIn.toCrep amb L.base) =
        .ok (none, (mexec L p true (accepted sIn)).toCrep amb L.base) := hsound
    rw [h] at e
    injection e with e
    exact (Prod.mk.inj e).2
  · exact (compile_of_mexec_ok L p sIn hwf hb hin hfit hok).2

/-- **Per-loop tight completeness.** If crepLang evaluates `p` normally and each dynamic loop
execution stays within its own per-loop bound (`FitsExec`), then dsig's honest witness satisfies
the compiled descriptor — avoiding `clock^depth` unrolling blowup on nested loops. -/
theorem compile_complete_tight (L : Layout) (amb : CrepState) (p : FStmt) (sIn : MSt)
    (hwf : p.WF L) (hb : p.BoundsWord) (hin : sIn.Shaped L) (hfitExec : p.FitsExec L (accepted sIn))
    (hfit : compileCost L p ≤ 2 ^ 24) (cs' : CrepState)
    (h : Crep.evaluate p.toCrep (sIn.toCrep amb L.base) = .ok (none, cs')) :
    ∃ sOut : MSt, sOut.Shaped L ∧ cs' = sOut.toCrep amb L.base ∧
      Sat (compileDescriptor L p) (statementOf L p sIn sOut)
        (regionWitness (fragRegion L p) (inputWords L sIn)) := by
  have hok := mexec_complete_tight L amb p (accepted sIn) cs' hwf hin rfl hfitExec h
  have hsound := mexec_sound L amb p (accepted sIn) hwf hin hok
  have hm := mexec_shaped L p true (accepted sIn) hin
  refine ⟨mexec L p true (accepted sIn), hm, ?_, ?_⟩
  · have e : Crep.evaluate p.toCrep (sIn.toCrep amb L.base) =
        .ok (none, (mexec L p true (accepted sIn)).toCrep amb L.base) := hsound
    rw [h] at e
    injection e with e
    exact (Prod.mk.inj e).2
  · exact (compile_of_mexec_ok L p sIn hwf hb hin hfit hok).2

end PanZk.Compile
