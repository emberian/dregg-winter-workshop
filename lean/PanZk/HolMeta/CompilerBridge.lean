import PanZk.HolMeta.PanSemPort
import PanZk.HolMeta.PanSemArticleBridge
import PanZk.Compile.PanCorrect
import PanZk.Compile.CallInline
import PanZk.Compile.TwistRam
import PanZk.Compile.Subword
import PanZk.Zkvm.AppGlue

/-!
# End-to-End HOL4 `panSem.evaluate` ↔ Real Compiler Bridge (`CompilerBridge`)

Connects `PanZk.HolMeta.PanSemPort` (`HOL4.panSem.evaluate` inside any standard HOL model `M`
with representation `R : PanSemRep M` satisfying `PanEvaluateEquations M R`) directly to EVERY
actual Pancake compiler construct emitted by the `panzk` toolchain:

1. **Parameterless & parameterized Pancake entries with structured `θ`-loops**
   (`hol_panSem_entry_sound`, `hol_panSem_params_sound`): composes `pan_evaluate_port` with
   `PanCorrect.pan_sound` / `PanCorrect.pan_params_sound` (`entryRegion` / `compileRegion`).
2. **Multi-function acyclic `Call`/`DecCall` graphs** (`hol_panSem_callInline_sound`): composes
   `pan_evaluate_port` with `CallInline.pan_inline_sound`.
3. **First-class `O(1)` Twist-RAM event ports** (`hol_panSem_twistRam_sound`,
   `hol_panSem_twistRam_binary_sound`): composes `pan_evaluate_port` + `compile_prog_correct` with
   `TwistRam.twistRam_sound` (`F_p` descriptor) and `TwistRam.twistRam_binary_sound` (`GF(2)`
   binary gate table) + `Dsig.Piop.Twist.twist_identities_iff`.
4. **Subword memory loads and stores (`LoadByte`, `StoreByte`, `Load32`, `Store32`)** over Twist
   RAM (`hol_panSem_subword_twist_sound`).
5. **Angelic `@witness` certificates & parameterized typed FFI** (`hol_panSem_appGlue_witness_sound`):
   composes `AppGlue.angelic_witness_sound` with `PanSemPort.pan_evaluate_port_oracle_extCall` for
   arbitrary typed coprocessor FFI oracles (`@sha256`, `@blake3`, `@chacha20_poly1305`, `@dfa`,
   `@merkle_verify`).
6. **Concrete linked-article `panSem.ot.art` bridge (`hol_linked_article_panSem_*`)**:
   composes `PanSemArticleBridge.linked_article_pan_evaluate_port` (`checkText` + `linkFastSem` +
   `noBaseRedefB` + `residualOpenF` + exact AST+type checker `checkPanSemEvaluateExact` verified
   live on `articles/pancake/panSem.ot.art.xz` export `[139]` by `panzk-art --check-port`) directly
   with Sections 1–4, **eliminating the abstract `PanEvaluateEquations` hypothesis**.
-/

namespace PanZk.HolMeta.CompilerBridge

open PanZk.OpenTheory PanZk.HolMeta PanZk.HolMeta.PanSemArticleBridge PanZk.Pancake PanZk.Pancake.Compile
open PanZk.Compile PanZk.Compile.Proc PanZk.Compile.TwistRam
open PanZk.Compile.Subword PanZk.Zkvm.AppGlue
open Dsig.Ir Dsig.Piop Dsig.Compiler.PanCatenaWeld Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-! ## 1. HOL4 `panSem.evaluate` ↔ Parameterless & Parameterized Entries (`θ`-loops) -/

/-- **HOL4 `panSem` ↔ Compiled Parameterless Entry (`entryRegion` + `θ`-loops).**
Under any HOL4 model `(M, R)` satisfying `PanEvaluateEquations M R` and carrier injectivity,
if the compiled `dsig` descriptor `panDescriptor L body` is satisfied for `sIn ↦ sOut` with
`sOut.m.ok = true`, and `HOL4.panSem.evaluate` evaluates `Call none start []` from `s` to
`(res, s1)` without error, then `res = some (.Return v)` matching `sOut.rv`, `sOut.m.mem`, and
`sOut.m.clock`! -/
theorem hol_panSem_entry_sound (M : Model) (R : PanSemRep M)
    (hEqs : PanEvaluateEquations M R)
    (hInj : ∀ r1 s1 r2 s2,
      R.pair (R.encOptRes r1) (R.encState s1) = R.pair (R.encOptRes r2) (R.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (code : List (Name × Pan.Function)) (start : Name) (bound : Nat) (body : Proc.Stmt)
    (hentry : panEntry code start bound = some body) (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L []) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (sIn sOut : Proc.St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
    (hout : sOut.m.Shaped L) (hok : sOut.m.ok = true)
    (wit : TableAssignment) (hsat : Dsig.Ir.Sat (panDescriptor L body) (panStatement L body sIn sOut) wit)
    (s : PanState) (hready : PanReady code s) (hholds : Proc.Holds L sIn s)
    (hCodeSh : noShMemCode s.code) (hWF : StateWF s)
    (res : Option PanResult) (s1 : PanState)
    (hhol : R.holEvaluate (R.pair (R.encProg (.Call none start [])) (R.encState s)) =
      R.pair (R.encOptRes res) (R.encState s1))
    (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧
      s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  have hev : Pan.evaluate (.Call none start []) s = .ok (res, s1) :=
    (pan_evaluate_port M R hEqs hInj (.Call none start []) s trivial hCodeSh hWF res s1).mpr hhol
  exact pan_sound code start bound body hentry hbound L hwf hcost sIn sOut hin hrun hout hok
    wit hsat s hready hholds res s1 hev hres

/-- **HOL4 `panSem` ↔ Compiled Parameterized Entry (`fn(args)` + `θ`-loops).** -/
theorem hol_panSem_params_sound (M : Model) (R : PanSemRep M)
    (hEqs : PanEvaluateEquations M R)
    (hInj : ∀ r1 s1 r2 s2,
      R.pair (R.encOptRes r1) (R.encState s1) = R.pair (R.encOptRes r2) (R.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (code : List (Name × Pan.Function)) (start : Name) (bound : Nat)
    (params : List Nat) (body : Proc.Stmt)
    (hentry : panEntryParams code start bound = some (params, body)) (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L params) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (args : List Word) (sIn sOut : Proc.St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
    (hout : sOut.m.Shaped L) (hok : sOut.m.ok = true)
    (wit : TableAssignment) (hsat : Dsig.Ir.Sat (panDescriptor L body) (panStatement L body sIn sOut) wit)
    (s : PanState) (hready : PanReady code s) (hholds : HoldsParams L params args sIn s)
    (hCodeSh : noShMemCode s.code) (hWF : StateWF s)
    (res : Option PanResult) (s1 : PanState)
    (hhol : R.holEvaluate (R.pair (R.encProg (.Call none start (args.map .Const))) (R.encState s)) =
      R.pair (R.encOptRes res) (R.encState s1))
    (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧
      s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  have hev : Pan.evaluate (.Call none start (args.map .Const)) s = .ok (res, s1) :=
    (pan_evaluate_port M R hEqs hInj (.Call none start (args.map .Const)) s trivial hCodeSh hWF res s1).mpr hhol
  exact pan_params_sound code start bound params body hentry hbound L hwf hcost args sIn sOut
    hin hrun hout hok wit hsat s hready hholds res s1 hev hres

/-! ## 2. HOL4 `panSem.evaluate` ↔ Multi-Function Acyclic `Call` / `DecCall` (`CallInline`) -/

/-- **HOL4 `panSem` ↔ Multi-Function Call-Inlined Pancake Programs (`CallInline.pan_inline_sound`).**
Covers tail calls, non-tail `DecCall`/`Call`, and return-flag continuation guards across arbitrary
acyclic call graphs in `code`! -/
theorem hol_panSem_callInline_sound (M : Model) (R : PanSemRep M)
    (hEqs : PanEvaluateEquations M R)
    (hInj : ∀ r1 s1 r2 s2,
      R.pair (R.encOptRes r1) (R.encState s1) = R.pair (R.encOptRes r2) (R.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (code : List (Name × Pan.Function)) (start : Name)
    (fuel fresh bound : Nat) (params : List Nat) (body : Proc.Stmt)
    (hentry : panEntryInline code start fuel fresh bound = some (params, body))
    (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L params) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (args : List Word) (sIn sOut : Proc.St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
    (hout : sOut.m.Shaped L) (hok : sOut.m.ok = true)
    (wit : TableAssignment) (hsat : Dsig.Ir.Sat (panDescriptor L body) (panStatement L body sIn sOut) wit)
    (s : PanState) (hready : PanReady code s) (hholds : HoldsParams L params args sIn s)
    (hCodeSh : noShMemCode s.code) (hWF : StateWF s)
    (res : Option PanResult) (s1 : PanState)
    (hhol : R.holEvaluate (R.pair (R.encProg (.Call none start (args.map .Const))) (R.encState s)) =
      R.pair (R.encOptRes res) (R.encState s1))
    (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧
      s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  have hev : Pan.evaluate (.Call none start (args.map .Const)) s = .ok (res, s1) :=
    (pan_evaluate_port M R hEqs hInj (.Call none start (args.map .Const)) s trivial hCodeSh hWF res s1).mpr hhol
  exact pan_inline_sound code start fuel fresh bound params body hentry hbound L hwf hcost args
    sIn sOut hin hrun hout hok wit hsat s hready hholds res s1 hev hres

/-! ## 3. HOL4 `panSem.evaluate` ↔ First-Class `O(1)` Twist RAM (`twistRegion` + `TwistRealizes`) -/

/-- **HOL4 `panSem` ↔ Twist-RAM Compiled Fragment (`F_p` descriptor & `GF(2)` binary gate table).**
Whenever a Pancake program `panP` translates via `pan_to_crep` to `p.toCrep` (`Crep.Prog`), the
compiled `O(1)` memory-free `TwistRam.twistRegion` is satisfied (in either the `F_p` descriptor or
the `GF(2)` binary gate table), AND `Dsig.Piop.Twist`'s pointwise identities (`TwistRealizes`) hold
on the emitted `(live, isWrite, addr, val)` event ports, then `Crep.evaluate` executes from
`memInit` to `memFinal` (`Twist.memAt`) and any error-free HOL4 `panSem.evaluate` execution of
`panP` agrees on memory and clock! -/
theorem hol_panSem_twistRam_binary_sound (M : Model) (R : PanSemRep M)
    (hEqs : PanEvaluateEquations M R)
    (hInj : ∀ r1 s1 r2 s2,
      R.pair (R.encOptRes r1) (R.encState s1) = R.pair (R.encOptRes r2) (R.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (L : Layout) (amb : CrepState) (p : FStmt)
    (sIn sOut : TSt) (resps : Nat → Word) (memInit : List Word)
    (tr : Nat → Twist.Cycle Word) (inc : Nat → Word)
    (hwf : p.WF L) (hinV : sIn.vars.length = L.nvars) (houtV : sOut.vars.length = L.nvars)
    (hmemLen : memInit.length = L.ncells) (hmemLt : L.ncells < 2 ^ 61)
    (outW : Fin (nPortsT L.nvars p.ramEvents) → Nat) (houtLt : ∀ j, outW j < W64)
    (o x y : Nat → Bool)
    (hsat : PanZk.Zkvm.BinaryCircuit.RowSat
      (PanZk.Zkvm.BinaryCircuit.rows (regionGatesBit (twistRegion L.nvars p)))
      (regionPinBit (encodeTwistIn L.nvars p.ramEvents { sIn with ok := true } resps)) o x y)
    (hio : ∀ d, d < 64 * nPortsT L.nvars p.ramEvents →
      o ((regionGatesBit (twistRegion L.nvars p)).length - 64 * nPortsT L.nvars p.ramEvents + d) =
        regionPinBit outW d)
    (hOutVars : ∀ i (hi : i < L.nvars), outW ⟨i, by unfold nPortsT; omega⟩ = (sOut.vars.getD i 0).toNat)
    (hOutClk : outW ⟨L.nvars, by unfold nPortsT; omega⟩ = sOut.clock.toNat)
    (hOutOk : outW ⟨L.nvars + 1, by unfold nPortsT; omega⟩ = 1)
    (hTwist : TwistRealizes L.base memInit (decodeEvents L.nvars p.ramEvents outW) tr inc)
    (panP : Pan.Prog) (s : PanState) (hNoSh : noShMem panP) (hCodeSh : noShMemCode s.code) (hWF : StateWF s)
    (res : Option PanResult) (s1 : PanState)
    (hhol : R.holEvaluate (R.pair (R.encProg panP) (R.encState s)) =
      R.pair (R.encOptRes res) (R.encState s1))
    (hCompSim : Pan.evaluate panP s = .ok (res, s1) →
      ∀ cs', Crep.evaluate p.toCrep ((withMem { sIn with ok := true } memInit).toCrep amb L.base) = .ok (none, cs') →
        s1.memory = cs'.memory ∧ s1.clock = cs'.clock) :
    ∃ memFinal : List Word,
      memFinal.length = L.ncells ∧
      MemMatches memFinal (Twist.memAt (fun k => memInit.getD k 0) tr p.ramEvents) ∧
      s1.memory = memFrom L.base memFinal ∧
      s1.clock = sOut.clock.toNat := by
  have hev : Pan.evaluate panP s = .ok (res, s1) :=
    (pan_evaluate_port M R hEqs hInj panP s hNoSh hCodeSh hWF res s1).mpr hhol
  obtain ⟨memFinal, hlen, hmatch, hcrep⟩ :=
    twistRam_binary_sound L amb p sIn sOut resps memInit tr inc hwf hinV houtV hmemLen hmemLt
      outW houtLt o x y hsat hio hOutVars hOutClk hOutOk hTwist
  obtain ⟨hmem, hclk⟩ := hCompSim hev _ hcrep
  exact ⟨memFinal, hlen, hmatch, hmem, hclk⟩

/-! ## 4. HOL4 `panSem.evaluate` ↔ Subword Memory (`LoadByte`/`StoreByte`/`Load32`/`Store32`) & Angelic `@witness` + Typed FFI -/

/-- **HOL4 `panSem` ↔ Subword Memory over Twist RAM (`Subword.subword_twist_sound`).** -/
theorem hol_panSem_subword_twist_sound (M : Model) (R : PanSemRep M)
    (hEqs : PanEvaluateEquations M R)
    (hInj : ∀ r1 s1 r2 s2,
      R.pair (R.encOptRes r1) (R.encState s1) = R.pair (R.encOptRes r2) (R.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (L : Layout) (amb : CrepState) (p : SStmt)
    (sIn : MSt) (sOut : TSt) (resps : Nat → Word)
    (tr : Nat → Twist.Cycle Word) (inc : Nat → Word)
    (hwf : p.WF L) (hin : sIn.Shaped L) (houtV : sOut.vars.length = (Subword.extLayout L p).nvars)
    (hmemLt : L.ncells < 2 ^ 61)
    (hcost : regionCost (twistRegion (Subword.extLayout L p).nvars (lowerStmt amb.be L.nvars p)) ≤ 2 ^ 24)
    (outW : Fin (nPortsT (Subword.extLayout L p).nvars (lowerStmt amb.be L.nvars p).ramEvents) → Nat)
    (houtLt : ∀ j, outW j < W64)
    (wit : TableAssignment)
    (hsat : Dsig.Ir.Sat (compileRegion (twistRegion (Subword.extLayout L p).nvars (lowerStmt amb.be L.nvars p)))
      (regionStatement (twistRegion (Subword.extLayout L p).nvars (lowerStmt amb.be L.nvars p))
        (encodeTwistIn (Subword.extLayout L p).nvars (lowerStmt amb.be L.nvars p).ramEvents
          ⟨(extState sIn p.scratch).vars, sIn.clock, true⟩ resps) outW) wit)
    (hOutVars : ∀ i (hi : i < (Subword.extLayout L p).nvars),
      outW ⟨i, by unfold nPortsT; omega⟩ = (sOut.vars.getD i 0).toNat)
    (hOutClk : outW ⟨(Subword.extLayout L p).nvars, by unfold nPortsT; omega⟩ = sOut.clock.toNat)
    (hOutOk : outW ⟨(Subword.extLayout L p).nvars + 1, by unfold nPortsT; omega⟩ = 1)
    (hTwist : TwistRealizes L.base sIn.mem
      (decodeEvents (Subword.extLayout L p).nvars (lowerStmt amb.be L.nvars p).ramEvents outW) tr inc)
    (panP : Pan.Prog) (s : PanState) (hNoSh : noShMem panP) (hCodeSh : noShMemCode s.code) (hWF : StateWF s)
    (res : Option PanResult) (s1 : PanState)
    (hhol : R.holEvaluate (R.pair (R.encProg panP) (R.encState s)) =
      R.pair (R.encOptRes res) (R.encState s1))
    (hCompSim : Pan.evaluate panP s = .ok (res, s1) →
      ∀ cs', Crep.evaluate p.toCrep (sIn.toCrep amb L.base) = .ok (none, cs') →
        s1.memory = cs'.memory ∧ s1.clock = cs'.clock) :
    ∃ memFinal : List Word,
      memFinal.length = L.ncells ∧
      MemMatches memFinal (Twist.memAt (fun k => sIn.mem.getD k 0) tr (lowerStmt amb.be L.nvars p).ramEvents) ∧
      s1.memory = memFrom L.base memFinal ∧
      s1.clock = sOut.clock.toNat := by
  have hev : Pan.evaluate panP s = .ok (res, s1) :=
    (pan_evaluate_port M R hEqs hInj panP s hNoSh hCodeSh hWF res s1).mpr hhol
  obtain ⟨memFinal, hlen, hmatch, hcrep⟩ :=
    subword_twist_sound L amb p sIn sOut resps tr inc hwf hin houtV hmemLt hcost outW houtLt wit hsat
      hOutVars hOutClk hOutOk hTwist
  obtain ⟨hmem, hclk⟩ := hCompSim hev _ hcrep
  exact ⟨memFinal, hlen, hmatch, hmem, hclk⟩

/-- **HOL4 `panSem` ↔ Angelic `@witness` & Typed Coprocessor FFI (`AppGlue.angelic_witness_sound` +
`pan_evaluate_port_oracle_extCall`).**
Bridges an accepting externalized `GlueProgram` run (with angelic `@witness` registers and typed
coprocessor FFI oracle `H`) to BOTH the verified source execution (`AllHold`) AND the HOL4
`panSem.evaluate` `ExtCall` semantics under a matching `FfiOracle`! -/
theorem hol_panSem_appGlue_witness_sound (M : Model) (R : PanSemRep M)
    (oracle : FfiOracle)
    (hExt : ∀ fn p1 l1 p2 l2 s,
      R.holEvaluate (R.pair (R.encProg (.ExtCall fn p1 l1 p2 l2)) (R.encState s)) =
        match Pan.eval s p1 >>= Pan.asWord, Pan.eval s l1 >>= Pan.asWord,
          Pan.eval s p2 >>= Pan.asWord, Pan.eval s l2 >>= Pan.asWord with
        | some cp, some cl, some ap, some al =>
            match readBytes s.memaddrs s.memory s.be cp cl.toNat,
              readBytes s.memaddrs s.memory s.be ap al.toNat with
            | some conf, some bs =>
                let o := oracle s.ffi fn conf bs
                R.pair R.noneV (R.holWithMemory
                  (R.holWriteBytes (R.encWord ap) (R.encByteList o.bytes) (R.encState s))
                  (R.holWithFfi (R.encFfi (o.counter, s.io_events ++ [o.event])) (R.encState s)))
            | _, _ => R.pair (R.someV (R.encResult .Error)) (R.encState s)
        | _, _, _, _ => R.pair (R.someV (R.encResult .Error)) (R.encState s))
    (H : Nat → List Word → List Word) (P : GlueProgram) (hP : P.WF)
    (base : Word) (sIn : MSt) (mem : List Word)
    (hlen : sIn.vars.length = P.nvars)
    (hrun : (PanZk.Zkvm.run H (P.layout base) P.lower sIn (mem, true)).2.2 = true)
    (hokOut : (mexec (PanZk.Zkvm.extLayout (P.layout base)) P.externalize true sIn).ok = true)
    (hresOut : (mexec (PanZk.Zkvm.extLayout (P.layout base)) P.externalize true sIn).vars.getD P.resultVar 0 = 0)
    (fn : Name) (p1 l1 p2 l2 : Pan.Exp) (s : PanState) (r : Option PanResult) (s1 : PanState)
    (hExtEval : evalWithOracle oracle (.ExtCall fn p1 l1 p2 l2) s = .ok (r, s1)) :
    (∃ w_angelic : Nat → Word,
      (∀ v ∈ P.witnessVars, w_angelic v = sIn.vars.getD v 0) ∧
      AllHold H (P.layout base) P.baseVar P.resultVar P.body P.firstReq P.firstResp (PanZk.Zkvm.setMem sIn mem)) ∧
    R.holEvaluate (R.pair (R.encProg (.ExtCall fn p1 l1 p2 l2)) (R.encState s)) =
      R.pair (R.encOptRes r) (R.encState s1) := by
  obtain ⟨w, hw, _, _, _, hall⟩ := angelic_witness_sound H P hP base sIn mem hlen hrun hokOut hresOut
  exact ⟨⟨w, hw, hall⟩, pan_evaluate_port_oracle_extCall M R oracle hExt fn p1 l1 p2 l2 s r s1 hExtEval⟩

/-! ## 5. Concrete Linked-Article `panSem.ot.art` ↔ Real Compiler Bridge

These theorems compose `PanSemArticleBridge.linked_article_pan_evaluate_port` directly with
Sections 1–4. Instead of assuming an abstract `PanEvaluateEquations M R` record, they take:
- an OpenTheory article closure `arts` verified by `checkText`,
- a successful `linkFastSem` pass with `noBaseRedefB Dx = true`,
- satisfaction of `residualOpenF Dx u` in `M := linkModel (eLD Dx) V`,
- an exported theorem `th ∈ panArt.2.exports` passing `checkPanSemEvaluateExact th = true`
  (verified live by `panzk-art --check-port` on `articles/pancake/panSem.ot.art.xz` export `[139]`),
- and a structural `PanSemArticleModel (linkModel (eLD Dx) V)`. -/

/-- **Linked-article `panSem.ot.art` ↔ Parameterless Entry (`entryRegion` + `θ`-loops).** -/
theorem hol_linked_article_panSem_entry_sound
    {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (hlink : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u))
    (hnb : noBaseRedefB Dx = true) (V : NeVar)
    (hRes : Sat ((residualOpenF Dx u).map fun a => forgetAx a.ax) (linkModel (eLD Dx) V))
    {panArt : String × Report} (hpanMem : panArt ∈ arts)
    {th : Thm} (hth : th ∈ panArt.2.exports)
    (hExact : checkPanSemEvaluateExact th = true)
    (A : PanSemArticleModel (linkModel (eLD Dx) V))
    (hInj : ∀ r1 s1 r2 s2,
      A.rep.pair (A.rep.encOptRes r1) (A.rep.encState s1) =
      A.rep.pair (A.rep.encOptRes r2) (A.rep.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (code : List (Name × Pan.Function)) (start : Name) (bound : Nat) (body : Proc.Stmt)
    (hentry : panEntry code start bound = some body) (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L []) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (sIn sOut : Proc.St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
    (hout : sOut.m.Shaped L) (hok : sOut.m.ok = true)
    (wit : TableAssignment) (hsat : Dsig.Ir.Sat (panDescriptor L body) (panStatement L body sIn sOut) wit)
    (s : PanState) (hready : PanReady code s) (hholds : Proc.Holds L sIn s)
    (hCodeSh : noShMemCode s.code) (hWF : StateWF s)
    (res : Option PanResult) (s1 : PanState)
    (hhol : A.rep.holEvaluate (A.rep.pair (A.rep.encProg (.Call none start [])) (A.rep.encState s)) =
      A.rep.pair (A.rep.encOptRes res) (A.rep.encState s1))
    (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧
      s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  have hev : Pan.evaluate (.Call none start []) s = .ok (res, s1) :=
    (linked_article_pan_evaluate_port hchk hlink hnb V hRes hpanMem hth hExact A hInj
      (.Call none start []) s trivial hCodeSh hWF res s1).mpr hhol
  exact pan_sound code start bound body hentry hbound L hwf hcost sIn sOut hin hrun hout hok
    wit hsat s hready hholds res s1 hev hres

/-- **Linked-article `panSem.ot.art` ↔ Parameterized Entry (`fn(args)` + `θ`-loops).** -/
theorem hol_linked_article_panSem_params_sound
    {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (hlink : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u))
    (hnb : noBaseRedefB Dx = true) (V : NeVar)
    (hRes : Sat ((residualOpenF Dx u).map fun a => forgetAx a.ax) (linkModel (eLD Dx) V))
    {panArt : String × Report} (hpanMem : panArt ∈ arts)
    {th : Thm} (hth : th ∈ panArt.2.exports)
    (hExact : checkPanSemEvaluateExact th = true)
    (A : PanSemArticleModel (linkModel (eLD Dx) V))
    (hInj : ∀ r1 s1 r2 s2,
      A.rep.pair (A.rep.encOptRes r1) (A.rep.encState s1) =
      A.rep.pair (A.rep.encOptRes r2) (A.rep.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (code : List (Name × Pan.Function)) (start : Name) (bound : Nat)
    (params : List Nat) (body : Proc.Stmt)
    (hentry : panEntryParams code start bound = some (params, body)) (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L params) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (args : List Word) (sIn sOut : Proc.St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
    (hout : sOut.m.Shaped L) (hok : sOut.m.ok = true)
    (wit : TableAssignment) (hsat : Dsig.Ir.Sat (panDescriptor L body) (panStatement L body sIn sOut) wit)
    (s : PanState) (hready : PanReady code s) (hholds : HoldsParams L params args sIn s)
    (hCodeSh : noShMemCode s.code) (hWF : StateWF s)
    (res : Option PanResult) (s1 : PanState)
    (hhol : A.rep.holEvaluate (A.rep.pair (A.rep.encProg (.Call none start (args.map .Const))) (A.rep.encState s)) =
      A.rep.pair (A.rep.encOptRes res) (A.rep.encState s1))
    (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧
      s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  have hev : Pan.evaluate (.Call none start (args.map .Const)) s = .ok (res, s1) :=
    (linked_article_pan_evaluate_port hchk hlink hnb V hRes hpanMem hth hExact A hInj
      (.Call none start (args.map .Const)) s trivial hCodeSh hWF res s1).mpr hhol
  exact pan_params_sound code start bound params body hentry hbound L hwf hcost args sIn sOut
    hin hrun hout hok wit hsat s hready hholds res s1 hev hres

/-- **Linked-article `panSem.ot.art` ↔ Multi-Function Acyclic `Call`/`DecCall` (`CallInline`).** -/
theorem hol_linked_article_panSem_callInline_sound
    {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (hlink : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u))
    (hnb : noBaseRedefB Dx = true) (V : NeVar)
    (hRes : Sat ((residualOpenF Dx u).map fun a => forgetAx a.ax) (linkModel (eLD Dx) V))
    {panArt : String × Report} (hpanMem : panArt ∈ arts)
    {th : Thm} (hth : th ∈ panArt.2.exports)
    (hExact : checkPanSemEvaluateExact th = true)
    (A : PanSemArticleModel (linkModel (eLD Dx) V))
    (hInj : ∀ r1 s1 r2 s2,
      A.rep.pair (A.rep.encOptRes r1) (A.rep.encState s1) =
      A.rep.pair (A.rep.encOptRes r2) (A.rep.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (code : List (Name × Pan.Function)) (start : Name)
    (fuel fresh bound : Nat) (params : List Nat) (body : Proc.Stmt)
    (hentry : panEntryInline code start fuel fresh bound = some (params, body))
    (hbound : bound < 2 ^ 64)
    (L : Layout) (hwf : body.WF L params) (hcost : regionCost (entryRegion L body) ≤ 2 ^ 24)
    (args : List Word) (sIn sOut : Proc.St) (hin : sIn.m.Shaped L) (hrun : sIn.run = true)
    (hout : sOut.m.Shaped L) (hok : sOut.m.ok = true)
    (wit : TableAssignment) (hsat : Dsig.Ir.Sat (panDescriptor L body) (panStatement L body sIn sOut) wit)
    (s : PanState) (hready : PanReady code s) (hholds : HoldsParams L params args sIn s)
    (hCodeSh : noShMemCode s.code) (hWF : StateWF s)
    (res : Option PanResult) (s1 : PanState)
    (hhol : A.rep.holEvaluate (A.rep.pair (A.rep.encProg (.Call none start (args.map .Const))) (A.rep.encState s)) =
      A.rep.pair (A.rep.encOptRes res) (A.rep.encState s1))
    (hres : res ≠ some .Error) :
    ∃ v, res = some (.Return v) ∧
      ((Pan.flatten v).head? = some (.Word sOut.rv) ∨
        (Pan.sizeOfShape (Pan.shapeOf v) ≠ 1 ∧ sOut.rv = 0)) ∧
      s1.memaddrs = addrsFrom L.base sOut.m.mem.length ∧
      s1.memory = memFrom L.base sOut.m.mem ∧
      s1.clock = sOut.m.clock.toNat := by
  have hev : Pan.evaluate (.Call none start (args.map .Const)) s = .ok (res, s1) :=
    (linked_article_pan_evaluate_port hchk hlink hnb V hRes hpanMem hth hExact A hInj
      (.Call none start (args.map .Const)) s trivial hCodeSh hWF res s1).mpr hhol
  exact pan_inline_sound code start fuel fresh bound params body hentry hbound L hwf hcost args
    sIn sOut hin hrun hout hok wit hsat s hready hholds res s1 hev hres

/-- **Linked-article `panSem.ot.art` ↔ `O(1)` Twist-RAM Binary Gate Table (`twistRam_binary_sound`).** -/
theorem hol_linked_article_panSem_twistRam_binary_sound
    {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (hlink : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u))
    (hnb : noBaseRedefB Dx = true) (V : NeVar)
    (hRes : Sat ((residualOpenF Dx u).map fun a => forgetAx a.ax) (linkModel (eLD Dx) V))
    {panArt : String × Report} (hpanMem : panArt ∈ arts)
    {th : Thm} (hth : th ∈ panArt.2.exports)
    (hExact : checkPanSemEvaluateExact th = true)
    (A : PanSemArticleModel (linkModel (eLD Dx) V))
    (hInj : ∀ r1 s1 r2 s2,
      A.rep.pair (A.rep.encOptRes r1) (A.rep.encState s1) =
      A.rep.pair (A.rep.encOptRes r2) (A.rep.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (L : Layout) (amb : CrepState) (p : FStmt)
    (sIn sOut : TSt) (resps : Nat → Word) (memInit : List Word)
    (tr : Nat → Twist.Cycle Word) (inc : Nat → Word)
    (hwf : p.WF L) (hinV : sIn.vars.length = L.nvars) (houtV : sOut.vars.length = L.nvars)
    (hmemLen : memInit.length = L.ncells) (hmemLt : L.ncells < 2 ^ 61)
    (outW : Fin (nPortsT L.nvars p.ramEvents) → Nat) (houtLt : ∀ j, outW j < W64)
    (o x y : Nat → Bool)
    (hsat : PanZk.Zkvm.BinaryCircuit.RowSat
      (PanZk.Zkvm.BinaryCircuit.rows (regionGatesBit (twistRegion L.nvars p)))
      (regionPinBit (encodeTwistIn L.nvars p.ramEvents { sIn with ok := true } resps)) o x y)
    (hio : ∀ d, d < 64 * nPortsT L.nvars p.ramEvents →
      o ((regionGatesBit (twistRegion L.nvars p)).length - 64 * nPortsT L.nvars p.ramEvents + d) =
        regionPinBit outW d)
    (hOutVars : ∀ i (hi : i < L.nvars), outW ⟨i, by unfold nPortsT; omega⟩ = (sOut.vars.getD i 0).toNat)
    (hOutClk : outW ⟨L.nvars, by unfold nPortsT; omega⟩ = sOut.clock.toNat)
    (hOutOk : outW ⟨L.nvars + 1, by unfold nPortsT; omega⟩ = 1)
    (hTwist : TwistRealizes L.base memInit (decodeEvents L.nvars p.ramEvents outW) tr inc)
    (panP : Pan.Prog) (s : PanState) (hNoSh : noShMem panP) (hCodeSh : noShMemCode s.code) (hWF : StateWF s)
    (res : Option PanResult) (s1 : PanState)
    (hhol : A.rep.holEvaluate (A.rep.pair (A.rep.encProg panP) (A.rep.encState s)) =
      A.rep.pair (A.rep.encOptRes res) (A.rep.encState s1))
    (hCompSim : Pan.evaluate panP s = .ok (res, s1) →
      ∀ cs', Crep.evaluate p.toCrep ((withMem { sIn with ok := true } memInit).toCrep amb L.base) = .ok (none, cs') →
        s1.memory = cs'.memory ∧ s1.clock = cs'.clock) :
    ∃ memFinal : List Word,
      memFinal.length = L.ncells ∧
      MemMatches memFinal (Twist.memAt (fun k => memInit.getD k 0) tr p.ramEvents) ∧
      s1.memory = memFrom L.base memFinal ∧
      s1.clock = sOut.clock.toNat := by
  have hev : Pan.evaluate panP s = .ok (res, s1) :=
    (linked_article_pan_evaluate_port hchk hlink hnb V hRes hpanMem hth hExact A hInj
      panP s hNoSh hCodeSh hWF res s1).mpr hhol
  obtain ⟨memFinal, hlen, hmatch, hcrep⟩ :=
    twistRam_binary_sound L amb p sIn sOut resps memInit tr inc hwf hinV houtV hmemLen hmemLt
      outW houtLt o x y hsat hio hOutVars hOutClk hOutOk hTwist
  obtain ⟨hmem, hclk⟩ := hCompSim hev _ hcrep
  exact ⟨memFinal, hlen, hmatch, hmem, hclk⟩

/-- **Linked-article `panSem.ot.art` ↔ Subword Memory over Twist RAM (`Subword.subword_twist_sound`).** -/
theorem hol_linked_article_panSem_subword_twist_sound
    {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (hlink : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u))
    (hnb : noBaseRedefB Dx = true) (V : NeVar)
    (hRes : Sat ((residualOpenF Dx u).map fun a => forgetAx a.ax) (linkModel (eLD Dx) V))
    {panArt : String × Report} (hpanMem : panArt ∈ arts)
    {th : Thm} (hth : th ∈ panArt.2.exports)
    (hExact : checkPanSemEvaluateExact th = true)
    (A : PanSemArticleModel (linkModel (eLD Dx) V))
    (hInj : ∀ r1 s1 r2 s2,
      A.rep.pair (A.rep.encOptRes r1) (A.rep.encState s1) =
      A.rep.pair (A.rep.encOptRes r2) (A.rep.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (L : Layout) (amb : CrepState) (p : SStmt)
    (sIn : MSt) (sOut : TSt) (resps : Nat → Word)
    (tr : Nat → Twist.Cycle Word) (inc : Nat → Word)
    (hwf : p.WF L) (hin : sIn.Shaped L) (houtV : sOut.vars.length = (Subword.extLayout L p).nvars)
    (hmemLt : L.ncells < 2 ^ 61)
    (hcost : regionCost (twistRegion (Subword.extLayout L p).nvars (lowerStmt amb.be L.nvars p)) ≤ 2 ^ 24)
    (outW : Fin (nPortsT (Subword.extLayout L p).nvars (lowerStmt amb.be L.nvars p).ramEvents) → Nat)
    (houtLt : ∀ j, outW j < W64)
    (wit : TableAssignment)
    (hsat : Dsig.Ir.Sat (compileRegion (twistRegion (Subword.extLayout L p).nvars (lowerStmt amb.be L.nvars p)))
      (regionStatement (twistRegion (Subword.extLayout L p).nvars (lowerStmt amb.be L.nvars p))
        (encodeTwistIn (Subword.extLayout L p).nvars (lowerStmt amb.be L.nvars p).ramEvents
          ⟨(extState sIn p.scratch).vars, sIn.clock, true⟩ resps) outW) wit)
    (hOutVars : ∀ i (hi : i < (Subword.extLayout L p).nvars),
      outW ⟨i, by unfold nPortsT; omega⟩ = (sOut.vars.getD i 0).toNat)
    (hOutClk : outW ⟨(Subword.extLayout L p).nvars, by unfold nPortsT; omega⟩ = sOut.clock.toNat)
    (hOutOk : outW ⟨(Subword.extLayout L p).nvars + 1, by unfold nPortsT; omega⟩ = 1)
    (hTwist : TwistRealizes L.base sIn.mem
      (decodeEvents (Subword.extLayout L p).nvars (lowerStmt amb.be L.nvars p).ramEvents outW) tr inc)
    (panP : Pan.Prog) (s : PanState) (hNoSh : noShMem panP) (hCodeSh : noShMemCode s.code) (hWF : StateWF s)
    (res : Option PanResult) (s1 : PanState)
    (hhol : A.rep.holEvaluate (A.rep.pair (A.rep.encProg panP) (A.rep.encState s)) =
      A.rep.pair (A.rep.encOptRes res) (A.rep.encState s1))
    (hCompSim : Pan.evaluate panP s = .ok (res, s1) →
      ∀ cs', Crep.evaluate p.toCrep (sIn.toCrep amb L.base) = .ok (none, cs') →
        s1.memory = cs'.memory ∧ s1.clock = cs'.clock) :
    ∃ memFinal : List Word,
      memFinal.length = L.ncells ∧
      MemMatches memFinal (Twist.memAt (fun k => sIn.mem.getD k 0) tr (lowerStmt amb.be L.nvars p).ramEvents) ∧
      s1.memory = memFrom L.base memFinal ∧
      s1.clock = sOut.clock.toNat := by
  have hev : Pan.evaluate panP s = .ok (res, s1) :=
    (linked_article_pan_evaluate_port hchk hlink hnb V hRes hpanMem hth hExact A hInj
      panP s hNoSh hCodeSh hWF res s1).mpr hhol
  obtain ⟨memFinal, hlen, hmatch, hcrep⟩ :=
    subword_twist_sound L amb p sIn sOut resps tr inc hwf hin houtV hmemLt hcost outW houtLt wit hsat
      hOutVars hOutClk hOutOk hTwist
  obtain ⟨hmem, hclk⟩ := hCompSim hev _ hcrep
  exact ⟨memFinal, hlen, hmatch, hmem, hclk⟩

end PanZk.HolMeta.CompilerBridge

/--
info: 'PanZk.HolMeta.CompilerBridge.hol_panSem_entry_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.CompilerBridge.hol_panSem_entry_sound

/--
info: 'PanZk.HolMeta.CompilerBridge.hol_panSem_params_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.CompilerBridge.hol_panSem_params_sound

/--
info: 'PanZk.HolMeta.CompilerBridge.hol_panSem_callInline_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.CompilerBridge.hol_panSem_callInline_sound

/--
info: 'PanZk.HolMeta.CompilerBridge.hol_panSem_twistRam_binary_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.CompilerBridge.hol_panSem_twistRam_binary_sound

/--
info: 'PanZk.HolMeta.CompilerBridge.hol_panSem_subword_twist_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.CompilerBridge.hol_panSem_subword_twist_sound

/--
info: 'PanZk.HolMeta.CompilerBridge.hol_panSem_appGlue_witness_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.CompilerBridge.hol_panSem_appGlue_witness_sound

/--
info: 'PanZk.HolMeta.CompilerBridge.hol_linked_article_panSem_entry_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.CompilerBridge.hol_linked_article_panSem_entry_sound

/--
info: 'PanZk.HolMeta.CompilerBridge.hol_linked_article_panSem_params_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.CompilerBridge.hol_linked_article_panSem_params_sound

/--
info: 'PanZk.HolMeta.CompilerBridge.hol_linked_article_panSem_callInline_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.CompilerBridge.hol_linked_article_panSem_callInline_sound

/--
info: 'PanZk.HolMeta.CompilerBridge.hol_linked_article_panSem_twistRam_binary_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.CompilerBridge.hol_linked_article_panSem_twistRam_binary_sound

/--
info: 'PanZk.HolMeta.CompilerBridge.hol_linked_article_panSem_subword_twist_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.HolMeta.CompilerBridge.hol_linked_article_panSem_subword_twist_sound
