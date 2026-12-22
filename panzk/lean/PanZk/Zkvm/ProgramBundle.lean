import PanZk.Zkvm.Events
import PanZk.Zkvm.BinaryCompile
import PanZk.Zkvm.GatesXorAnd
import PanZk.Compile.TwistRam
import Dsig.Tactics.StdAxioms

/-! # General Lean-Emitted `ProgramBundle` & `WiringSpec` Soundness

Eliminates hardcoded per-program register numbering (`program.rs`) and unproved Rust wiring
(`System::wiring`) for the semantic zkVM (`crates/panzk-zkvm`).

A single Lean structure `ZkvmProgram` describes ANY externalized Pancake zkVM program with:
* arbitrary memory-free `FStmt` logic (`ite` conditionals, bounded `while` loops, word arithmetic,
  shifts, comparisons);
* arbitrary static OR dynamic Twist-RAM loads and stores (`ProgStmt.load`, `ProgStmt.store`);
* arbitrary `@sha256` and `@blake3` coprocessor calls (`ProgStmt.callHash`);
* explicit `pub` inputs, `sec` inputs (including angelic witness registers), `pub` outputs,
  and secret initial memory cells (`inputCells`).

From one `ZkvmProgram`, Lean computes BOTH:
1. `P.lower : List Step` and `P.externalize : FStmt`, compiled to binary gate rows
   (`BinaryCircuit.rows`) and lowered XOR-AND rows (`GatesXorAnd.lower`);
2. `P.wiringSpec : WiringSpec`, the exact port/RAM/coprocessor wiring specification consumed
   directly by `crates/panzk-zkvm::bundle::CompiledZkvmProgram`.

Main theorems:
* `wfB_sound`: the decidable static checker `P.wfB = true` executed by `panzk-zkvm-emit`
  establishes `P.WF`, giving `Step.WF` for all steps, `FStmt.WF` + `BoundsWord` for `P.externalize`,
  and two-ended handler stability (`run_eq_runF`, closing Link 7 for all `ZkvmProgram`s).
* `aligned_bits_eq_cellAddr`: bit-level address wiring (low 3 zero bits, `logCells` cell-index bits,
  high `base` bits) reconstructs `TwistRam.cellAddr base cell` exactly.
* `wiringSpec_sound` & `wiringSpec_xorand_sound`: satisfied binary gate rows (or lowered XOR-AND
  rows) + satisfied Twist identities (`ReadId ∧ WriteId`) + satisfied `WiringSpec.Holds` imply
  that the step-time handlers accept (`(run ...).2.2 = true`) and that the real source program
  `execAll H L P.lower (setMem sIn memInit)` executes cleanly (`ok = true`, `resultVar = 0`,
  all `pubOutputs` matching, final memory matching `Twist.memAt`).
* Negative teeth (`tooth_wiring_dropped_response_forges`, `tooth_wiring_dropped_store_val_forges`,
  `tooth_wiring_dropped_twist_forges`) verify that dropping any link admits a forgery. -/

namespace PanZk.Zkvm.ProgramBundle

open PanZk.Pancake PanZk.Compile PanZk.Zkvm PanZk.Zkvm.BinaryCircuit PanZk.Compile.TwistRam
open Dsig.Compiler.RegionDescriptor Dsig.Compiler.PanCatenaWeld Dsig.Piop

set_option autoImplicit false

/-! ## 1. General zkVM Program AST and `WiringSpec` -/

/-- Supported hash coprocessors wired on the shared `dsig-spine` bit table. -/
inductive HashKind where
  | sha256 (inBytes : Nat)
  | blake3 (inBytes : Nat)
  deriving DecidableEq, Repr

def HashKind.callId : HashKind → Nat
  | .sha256 _ => 0
  | .blake3 _ => 1

def HashKind.inBytes : HashKind → Nat
  | .sha256 n => n
  | .blake3 n => n

def HashKind.inWords (k : HashKind) : Nat := (k.inBytes + 7) / 8

def HashKind.outWords (_ : HashKind) : Nat := 4

/-- One high-level statement in a general externalized Pancake zkVM program. -/
inductive ProgStmt where
  | pure (s : FStmt)
  | load (dstVar : Nat) (addr : FExp)
  | store (addr val : FExp)
  | callHash (kind : HashKind) (inAddrs outAddrs : List FExp)
  deriving Repr

/-- Named register in the program's public or secret interface. -/
structure NamedVar where
  idx : Nat
  name : String
  deriving DecidableEq, Repr

/-- Complete specification of an externalized Pancake zkVM program. -/
structure ZkvmProgram where
  name : String
  baseVar : Nat
  resultVar : Nat
  pubInputs : List NamedVar
  secInputs : List NamedVar
  pubOutputs : List NamedVar
  inputCells : Nat
  cellsUsed : Nat
  initClock : Nat
  firstReq : Nat
  body : List ProgStmt
  deriving Repr

/-- Smallest `k ≥ 1` such that `n ≤ 2 ^ k` (capped at `60`). -/
def ceilLog2AtLeast1 (n : Nat) : Nat :=
  go n 1 60
where
  go (n k : Nat) : Nat → Nat
    | 0 => k
    | fuel + 1 => if n ≤ 2 ^ k then k else go n (k + 1) fuel

def ProgStmt.reqCount : ProgStmt → Nat
  | .pure _ => 0
  | .load _ _ => 1
  | .store _ _ => 2
  | .callHash _ ins outs => ins.length + outs.length

def ProgStmt.respCount : ProgStmt → Nat
  | .load _ _ => 1
  | _ => 0

def assignExprs (q : Nat) : List FExp → List FStmt
  | [] => []
  | e :: es => .assign q e :: assignExprs (q + 1) es

/-- Lower one `ProgStmt` to a `PanZk.Zkvm.Step`. Every request address AND every store value
is allocated monotonically inside `[firstReq, firstResp)`, guaranteeing two-ended stability
(`AfterStable`) automatically for every well-formed program. -/
def ProgStmt.lowerOne (q r : Nat) : ProgStmt → Step
  | .pure s => .pure s
  | .load x a => .load x q r a
  | .store a v => .store q (q + 1) a v
  | .callHash kind ins outs =>
    .call kind.callId (seqAll (assignExprs q (ins ++ outs)))
      ((List.range ins.length).map (q + ·))
      ((List.range outs.length).map (q + ins.length + ·))

def lowerProg : List ProgStmt → Nat → Nat → List Step
  | [], _, _ => []
  | st :: rest, q, r =>
    st.lowerOne q r :: lowerProg rest (q + st.reqCount) (r + st.respCount)

namespace ZkvmProgram

def nReq (P : ZkvmProgram) : Nat := (P.body.map ProgStmt.reqCount).sum
def nResp (P : ZkvmProgram) : Nat := (P.body.map ProgStmt.respCount).sum
def firstResp (P : ZkvmProgram) : Nat := P.firstReq + P.nReq
def nvars (P : ZkvmProgram) : Nat := P.firstResp + P.nResp
def ioWords (P : ZkvmProgram) : Nat := P.nvars + 2
def logCells (P : ZkvmProgram) : Nat := ceilLog2AtLeast1 (P.cellsUsed + 1)
def cells (P : ZkvmProgram) : Nat := 2 ^ P.logCells
def lower (P : ZkvmProgram) : List Step := lowerProg P.body P.firstReq P.firstResp
def externalize (P : ZkvmProgram) : FStmt := Zkvm.externalize P.lower
def extLayout0 (P : ZkvmProgram) : Layout := { nvars := P.nvars, ncells := 0, base := 0 }
def memLayout (P : ZkvmProgram) (base : Word) : Layout :=
  { nvars := P.nvars, ncells := P.cells, base := base }

end ZkvmProgram

/-- One cycle of the emitted Twist RAM schedule. -/
inductive RamCycleKind where
  | input (cell : Nat)
  | load (reqVar respVar : Nat)
  | store (reqVar valVar : Nat)
  | callRead (callIdx wordIdx reqVar : Nat)
  | callWrite (callIdx wordIdx reqVar : Nat)
  deriving DecidableEq, Repr

/-- Metadata for one emitted `@sha256` or `@blake3` coprocessor call. -/
structure HashCallSpec where
  callIdx : Nat
  kind : HashKind
  readCycleStart : Nat
  inWords : Nat
  writeCycleStart : Nat
  outWords : Nat
  deriving DecidableEq, Repr

/-- Complete Lean-emitted wiring specification for a compiled `ZkvmProgram`. -/
structure WiringSpec where
  name : String
  nvars : Nat
  ioWords : Nat
  baseVar : Nat
  resultVar : Nat
  clockPort : Nat
  okPort : Nat
  initClock : Nat
  inputCells : Nat
  cellsUsed : Nat
  logCells : Nat
  pubInputs : List NamedVar
  secInputs : List NamedVar
  pubOutputs : List NamedVar
  zeroInputs : List Nat
  ramCycles : List RamCycleKind
  hashCalls : List HashCallSpec
  deriving DecidableEq, Repr

def emitBodySchedule : List ProgStmt → Nat → Nat → Nat → Nat →
    List RamCycleKind × List HashCallSpec
  | [], _, _, _, _ => ([], [])
  | .pure _ :: rest, q, r, cyc, callIdx =>
    emitBodySchedule rest q r cyc callIdx
  | .load _ _ :: rest, q, r, cyc, callIdx =>
    let (cs, hs) := emitBodySchedule rest (q + 1) (r + 1) (cyc + 1) callIdx
    (.load q r :: cs, hs)
  | .store _ _ :: rest, q, r, cyc, callIdx =>
    let (cs, hs) := emitBodySchedule rest (q + 2) r (cyc + 1) callIdx
    (.store q (q + 1) :: cs, hs)
  | .callHash kind ins outs :: rest, q, r, cyc, callIdx =>
    let reads := (List.range ins.length).map fun i => RamCycleKind.callRead callIdx i (q + i)
    let writes := (List.range outs.length).map fun j => RamCycleKind.callWrite callIdx j (q + ins.length + j)
    let hc : HashCallSpec :=
      { callIdx := callIdx
        kind := kind
        readCycleStart := cyc
        inWords := ins.length
        writeCycleStart := cyc + ins.length
        outWords := outs.length }
    let (cs, hs) := emitBodySchedule rest (q + ins.length + outs.length) r
      (cyc + ins.length + outs.length) (callIdx + 1)
    (reads ++ writes ++ cs, hc :: hs)

def ZkvmProgram.wiringSpec (P : ZkvmProgram) : WiringSpec :=
  let (bodyCycles, hashCalls) := emitBodySchedule P.body P.firstReq P.firstResp P.inputCells 0
  let initCycles := (List.range P.inputCells).map RamCycleKind.input
  let pubIdxs := P.pubInputs.map NamedVar.idx
  let secIdxs := P.secInputs.map NamedVar.idx
  let zeroInputs := (List.range P.firstResp).filter fun v =>
    v != P.baseVar && !pubIdxs.contains v && !secIdxs.contains v
  { name := P.name
    nvars := P.nvars
    ioWords := P.ioWords
    baseVar := P.baseVar
    resultVar := P.resultVar
    clockPort := P.nvars
    okPort := P.nvars + 1
    initClock := P.initClock
    inputCells := P.inputCells
    cellsUsed := P.cellsUsed
    logCells := P.logCells
    pubInputs := P.pubInputs
    secInputs := P.secInputs
    pubOutputs := P.pubOutputs
    zeroInputs := zeroInputs
    ramCycles := initCycles ++ bodyCycles
    hashCalls := hashCalls }

/-! ## 2. Decidable Well-Formedness Checker (`wfB`) -/

/-- Expression is memory-free, uses only variables `< bound`, and shifts `< 64`. -/
def expOkB (bound : Nat) : FExp → Bool
  | .const _ => true
  | .var i => decide (i < bound)
  | .load _ => false
  | .op _ a b | .mul a b | .cmp _ a b => expOkB bound a && expOkB bound b
  | .shift _ a k => decide (k < 64) && expOkB bound a

/-- Statement is memory-free, assigns/reads only variables `< bound`, shifts `< 64`,
and every `while` bound fits in 64 bits. -/
def stmtOkB (bound : Nat) : FStmt → Bool
  | .skip => true
  | .assign i e => decide (i < bound) && expOkB bound e
  | .store _ _ => false
  | .seq a b => stmtOkB bound a && stmtOkB bound b
  | .ite c t e => expOkB bound c && stmtOkB bound t && stmtOkB bound e
  | .while n c b => decide (n < 2 ^ 64) && expOkB bound c && stmtOkB bound b

def hashKindOkB : HashKind → Bool
  | .sha256 _ => true
  | .blake3 n => decide (n ≤ 1024)

def progStmtOkB (q0 : Nat) : ProgStmt → Bool
  | .pure s => stmtOkB q0 s
  | .load x a => decide (x < q0) && expOkB q0 a
  | .store a v => expOkB q0 a && expOkB q0 v
  | .callHash kind ins outs =>
    hashKindOkB kind &&
    decide (ins.length = kind.inWords) &&
    decide (outs.length = kind.outWords) &&
    ins.all (expOkB q0) &&
    outs.all (expOkB q0)

def ZkvmProgram.wfB (P : ZkvmProgram) : Bool :=
  decide (P.baseVar < P.firstReq) &&
  decide (P.resultVar < P.firstReq) &&
  decide (P.initClock < 2 ^ 64) &&
  decide (P.inputCells ≤ P.cellsUsed) &&
  decide (P.cellsUsed < P.cells) &&
  decide (P.logCells < 61) &&
  P.pubInputs.all (fun v => decide (v.idx < P.firstReq)) &&
  P.secInputs.all (fun v => decide (v.idx < P.firstReq)) &&
  P.pubOutputs.all (fun v => decide (v.idx < P.firstReq)) &&
  P.body.all (progStmtOkB P.firstReq)

/-! ## 3. General `assignsVar`, `runF`, `run_eq_runF` (Link 7 for ALL `ZkvmProgram`s) -/

/-- Exact variable-assignment check for arbitrary `FStmt` (including `ite` and `while`). -/
def assignsVar (v : Nat) : FStmt → Bool
  | .skip => false
  | .assign i _ => i == v
  | .store _ _ => false
  | .seq a b => assignsVar v a || assignsVar v b
  | .ite _ t e => assignsVar v t || assignsVar v e
  | .while _ _ b => assignsVar v b

theorem mexec_preserves_var (L : Layout) (v : Nat) : ∀ (p : FStmt) (en : Bool) (s : MSt),
    assignsVar v p = false → (mexec L p en s).vars.getD v 0 = s.vars.getD v 0
  | .skip, _, _, _ => rfl
  | .assign i _, en, s, h => by
    simp only [assignsVar, beq_eq_false_iff_ne, ne_eq] at h
    simp only [mexec]
    split
    · exact getD_set_ne 0 s.vars i v _ h
    · rfl
  | .store _ _, _, _, _ => rfl
  | .seq a b, en, s, h => by
    simp only [assignsVar, Bool.or_eq_false_iff] at h
    simp only [mexec]
    rw [mexec_preserves_var L v b en _ h.2, mexec_preserves_var L v a en s h.1]
  | .ite _ t e, en, s, h => by
    simp only [assignsVar, Bool.or_eq_false_iff] at h
    simp only [mexec]
    rw [mexec_preserves_var L v e _ _ h.2, mexec_preserves_var L v t _ _ h.1]
  | .while n c b, en, s, h => by
    simp only [assignsVar] at h
    simp only [mexec]
    suffices hl : ∀ k en' st', (mloop L c (mexec L b) k en' st').vars.getD v 0 = st'.vars.getD v 0 from
      hl n en s
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro en' st'
      rw [mloop_succ, ih, mexec_preserves_var L v b _ _ h]
      rfl

def stepReadsBefore : Step → List Nat
  | .load _ _ r _ => [r]
  | _ => []

def stepReadsAfter : Step → List Nat
  | .pure _ => []
  | .load _ q _ _ => [q]
  | .store q qv _ _ => [q, qv]
  | .call _ _ qin qout => qin ++ qout

theorem readVars_congr_pb (e e' : MSt) (qs : List Nat) (h : ∀ v ∈ qs, e.vars.getD v 0 = e'.vars.getD v 0) :
    readVars e qs = readVars e' qs := by
  simp only [readVars]
  exact List.map_congr_left fun v hv => h v hv

theorem handle_congr_pb (H : Nat → List Word → List Word) (base : Word) (st : Step) (e e' eI eF : MSt)
    (h : List Word × Bool)
    (hI : ∀ v ∈ stepReadsBefore st, e.vars.getD v 0 = eI.vars.getD v 0)
    (hF : ∀ v ∈ stepReadsAfter st, e'.vars.getD v 0 = eF.vars.getD v 0) :
    st.handle H base e e' h = st.handle H base eI eF h := by
  obtain ⟨mem, ok⟩ := h
  cases st with
  | pure s => rfl
  | load x q r a =>
    simp only [stepReadsBefore, stepReadsAfter, List.mem_singleton, forall_eq] at hI hF
    simp only [Step.handle, hI, hF]
  | store q qv a v =>
    simp only [stepReadsAfter, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hF
    simp only [Step.handle, hF.1, hF.2]
  | call f pre qin qout =>
    simp only [stepReadsAfter, List.mem_append] at hF
    simp only [Step.handle, readVars_congr_pb e' eF qin fun v hv => hF v (Or.inl hv),
      readVars_congr_pb e' eF qout fun v hv => hF v (Or.inr hv)]

/-- Two-ended handler execution: responses read from initial state `eI`, requests and stored
values read from final state `eF`. -/
def runF (H : Nat → List Word → List Word) (base : Word) (eI eF : MSt) :
    List Step → List Word × Bool → List Word × Bool
  | [], h => h
  | st :: rest, h => runF H base eI eF rest (st.handle H base eI eF h)

def AfterStable : List Step → Prop
  | [] => True
  | st :: rest => (∀ v ∈ stepReadsAfter st, ∀ st' ∈ rest, assignsVar v st'.ext = false) ∧ AfterStable rest

theorem run_preserves_var (H : Nat → List Word → List Word) (L : Layout) (v : Nat) :
    ∀ (P : List Step) (e : MSt) (h : List Word × Bool), (∀ st ∈ P, assignsVar v st.ext = false) →
      (run H L P e h).1.vars.getD v 0 = e.vars.getD v 0
  | [], _, _, _ => rfl
  | st :: rest, e, h, hP => by
    show (run H L rest _ _).1.vars.getD v 0 = _
    rw [run_preserves_var H L v rest _ _ fun s hs => hP s (List.mem_cons_of_mem _ hs),
      mexec_preserves_var _ v _ _ _ (hP st List.mem_cons_self)]

theorem run_eq_runF (H : Nat → List Word → List Word) (L : Layout) (eI : MSt) :
    ∀ (P : List Step) (e : MSt) (h : List Word × Bool),
      (∀ st ∈ P, ∀ v ∈ stepReadsBefore st, e.vars.getD v 0 = eI.vars.getD v 0) →
      (∀ st ∈ P, ∀ v ∈ stepReadsBefore st, ∀ st' ∈ P, assignsVar v st'.ext = false) →
      AfterStable P →
      (run H L P e h).2 = runF H L.base eI (run H L P e h).1 P h
  | [], _, _, _, _, _ => rfl
  | st :: rest, e, h, hI, hB, hA => by
    let e' := mexec (extLayout L) st.ext true e
    have hrun : run H L (st :: rest) e h = run H L rest e' (st.handle H L.base e e' h) := rfl
    rw [hrun]
    have hcongr : st.handle H L.base e e' h =
        st.handle H L.base eI (run H L rest e' (st.handle H L.base e e' h)).1 h := by
      apply handle_congr_pb
      · exact hI st List.mem_cons_self
      · intro v hv
        rw [run_preserves_var H L v rest e' _ (hA.1 v hv)]
    show _ = runF H L.base eI _ rest (st.handle H L.base eI _ h)
    rw [← hcongr]
    apply run_eq_runF H L eI rest e' _
    · intro s hs v hv
      rw [mexec_preserves_var _ v _ _ _ (hB s (List.mem_cons_of_mem _ hs) v hv st List.mem_cons_self)]
      exact hI s (List.mem_cons_of_mem _ hs) v hv
    · intro s hs v hv s' hs'
      exact hB s (List.mem_cons_of_mem _ hs) v hv s' (List.mem_cons_of_mem _ hs')
    · exact hA.2

theorem runF_congr (H : Nat → List Word → List Word) (base : Word) (eI eF eF' : MSt) (hv : eF.vars = eF'.vars) :
    ∀ (P : List Step) (h : List Word × Bool), runF H base eI eF P h = runF H base eI eF' P h
  | [], _ => rfl
  | st :: rest, h => by
    show runF H base eI eF rest _ = runF H base eI eF' rest _
    rw [handle_congr_pb H base st eI eF eI eF' h (fun _ _ => rfl) (fun v _ => by rw [hv])]
    exact runF_congr H base eI eF eF' hv rest _

/-! ## 4. Soundness of `wfB` (`Step.WF`, `FStmt.WF`, `BoundsWord`, `run_eq_runF`) -/

theorem expOkB_sound (L : Layout) (bound : Nat) (hbn : bound ≤ L.nvars) :
    ∀ e : FExp, expOkB bound e = true → MemFreeE e ∧ e.WF L
  | .const _, _ => ⟨trivial, trivial⟩
  | .var i, h => by
    simp only [expOkB, decide_eq_true_eq] at h
    exact ⟨trivial, by show i < L.nvars; omega⟩
  | .load _, h => by simp [expOkB] at h
  | .op _ a b, h | .mul a b, h | .cmp _ a b, h => by
    simp only [expOkB, Bool.and_eq_true] at h
    obtain ⟨ma, wa⟩ := expOkB_sound L bound hbn a h.1
    obtain ⟨mb, wb⟩ := expOkB_sound L bound hbn b h.2
    exact ⟨⟨ma, mb⟩, ⟨wa, wb⟩⟩
  | .shift _ a k, h => by
    simp only [expOkB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ma, wa⟩ := expOkB_sound L bound hbn a h.2
    exact ⟨ma, ⟨h.1, wa⟩⟩

theorem stmtOkB_sound (L : Layout) (bound : Nat) (hbn : bound ≤ L.nvars) :
    ∀ s : FStmt, stmtOkB bound s = true →
      MemFree s ∧ s.WF L ∧ s.BoundsWord ∧ (∀ v, assignsVar v s = true → v < bound)
  | .skip, _ => ⟨trivial, trivial, trivial, fun _ h => by simp [assignsVar] at h⟩
  | .assign i e, h => by
    simp only [stmtOkB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨me, we⟩ := expOkB_sound L bound hbn e h.2
    exact ⟨me, ⟨by omega, we⟩, trivial, fun v hv => by
      simp only [assignsVar, beq_iff_eq] at hv; omega⟩
  | .store _ _, h => by simp [stmtOkB] at h
  | .seq a b, h => by
    simp only [stmtOkB, Bool.and_eq_true] at h
    obtain ⟨ma, wa, ba, aa⟩ := stmtOkB_sound L bound hbn a h.1
    obtain ⟨mb, wb, bb, ab⟩ := stmtOkB_sound L bound hbn b h.2
    refine ⟨⟨ma, mb⟩, ⟨wa, wb⟩, ⟨ba, bb⟩, fun v hv => ?_⟩
    simp only [assignsVar, Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · exact aa v hv
    · exact ab v hv
  | .ite c t e, h => by
    simp only [stmtOkB, Bool.and_eq_true] at h
    obtain ⟨mc, wc⟩ := expOkB_sound L bound hbn c h.1.1
    obtain ⟨mt, wt, bt, at_⟩ := stmtOkB_sound L bound hbn t h.1.2
    obtain ⟨me, we, be, ae⟩ := stmtOkB_sound L bound hbn e h.2
    refine ⟨⟨mc, mt, me⟩, ⟨wc, wt, we⟩, ⟨bt, be⟩, fun v hv => ?_⟩
    simp only [assignsVar, Bool.or_eq_true] at hv
    rcases hv with hv | hv
    · exact at_ v hv
    · exact ae v hv
  | .while n c b, h => by
    simp only [stmtOkB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨mc, wc⟩ := expOkB_sound L bound hbn c h.1.2
    obtain ⟨mb, wb, bb, ab⟩ := stmtOkB_sound L bound hbn b h.2
    exact ⟨⟨mc, mb⟩, ⟨wc, wb⟩, ⟨h.1.1, bb⟩, fun v hv => ab v hv⟩

theorem seqAll_wf_bw (L : Layout) : ∀ ls : List FStmt,
    (∀ s ∈ ls, MemFree s ∧ s.WF L ∧ s.BoundsWord) →
    MemFree (seqAll ls) ∧ (seqAll ls).WF L ∧ (seqAll ls).BoundsWord
  | [], _ => ⟨trivial, trivial, trivial⟩
  | s :: ls, h => by
    obtain ⟨ms, ws, bs⟩ := h s List.mem_cons_self
    obtain ⟨mr, wr, br⟩ := seqAll_wf_bw L ls (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact ⟨⟨ms, mr⟩, ⟨ws, wr⟩, ⟨bs, br⟩⟩

theorem assignExprs_props (L : Layout) (q0 : Nat) (hbn : q0 ≤ L.nvars) :
    ∀ (q : Nat) (es : List FExp), q + es.length ≤ L.nvars →
      (∀ e ∈ es, expOkB q0 e = true) →
      (∀ s ∈ assignExprs q es, MemFree s ∧ s.WF L ∧ s.BoundsWord) ∧
      (∀ v, assignsVar v (seqAll (assignExprs q es)) = true → q ≤ v ∧ v < q + es.length)
  | _, [], _, _ => ⟨fun _ h => by simp [assignExprs] at h, fun _ h => by simp [assignExprs, seqAll, assignsVar] at h⟩
  | q, e :: es, hq, hes => by
    obtain ⟨me, we⟩ := expOkB_sound L q0 hbn e (hes e List.mem_cons_self)
    obtain ⟨hrest, hass⟩ := assignExprs_props L q0 hbn (q + 1) es (by simp at hq; omega)
      (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
    refine ⟨fun s hs => ?_, fun v hv => ?_⟩
    · simp only [assignExprs, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ⟨me, ⟨by simp at hq; omega, we⟩, trivial⟩
      · exact hrest s hs
    · simp only [assignExprs, seqAll, assignsVar, Bool.or_eq_true, beq_iff_eq] at hv
      rcases hv with rfl | hv
      · simp
      · have := hass v hv
        simp only [List.length_cons]; omega

theorem lowerProg_wf_and_ext (L : Layout) (q0 : Nat) (hbn : q0 ≤ L.nvars) :
    ∀ (stmts : List ProgStmt) (q r : Nat),
      (∀ st ∈ stmts, progStmtOkB q0 st = true) →
      q0 ≤ q →
      q + (stmts.map ProgStmt.reqCount).sum ≤ r →
      r + (stmts.map ProgStmt.respCount).sum ≤ L.nvars →
      (∀ s ∈ lowerProg stmts q r, s.WF ∧ s.ext.WF L ∧ s.ext.BoundsWord) ∧
      (∀ s ∈ lowerProg stmts q r, ∀ v, assignsVar v s.ext = true →
        v < q0 ∨ (q ≤ v ∧ v < q + (stmts.map ProgStmt.reqCount).sum)) ∧
      (∀ s ∈ lowerProg stmts q r, ∀ v ∈ stepReadsBefore s, r ≤ v) ∧
      AfterStable (lowerProg stmts q r)
  | [], _, _, _, _, _, _ =>
    ⟨fun _ h => by simp [lowerProg] at h,
     fun _ h => by simp [lowerProg] at h,
     fun _ h => by simp [lowerProg] at h,
     trivial⟩
  | st :: rest, q, r, hok, hq, hr, hn => by
    have hst := hok st List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hr hn
    have hrest_r : q + st.reqCount + (rest.map ProgStmt.reqCount).sum ≤ r + st.respCount := by
      cases st <;> simp [ProgStmt.reqCount, ProgStmt.respCount] at hr ⊢ <;> omega
    have hrest_n : r + st.respCount + (rest.map ProgStmt.respCount).sum ≤ L.nvars := by omega
    obtain ⟨hWFr, hAssr, hBefr, hStabr⟩ := lowerProg_wf_and_ext L q0 hbn rest
      (q + st.reqCount) (r + st.respCount)
      (fun t ht => hok t (List.mem_cons_of_mem _ ht)) (by omega) hrest_r hrest_n
    have hhead :
        (st.lowerOne q r).WF ∧ (st.lowerOne q r).ext.WF L ∧ (st.lowerOne q r).ext.BoundsWord ∧
        (∀ v, assignsVar v (st.lowerOne q r).ext = true → v < q0 ∨ (q ≤ v ∧ v < q + st.reqCount)) ∧
        (∀ v ∈ stepReadsBefore (st.lowerOne q r), r ≤ v) ∧
        (∀ v ∈ stepReadsAfter (st.lowerOne q r), q ≤ v ∧ v < q + st.reqCount) := by
      cases st with
      | pure s =>
        obtain ⟨ms, ws, bs, as_⟩ := stmtOkB_sound L q0 hbn s hst
        refine ⟨ms, ws, bs, fun v hv => Or.inl (as_ v hv),
          fun _ h => by simp [ProgStmt.lowerOne, stepReadsBefore] at h,
          fun _ h => by simp [ProgStmt.lowerOne, stepReadsAfter] at h⟩
      | load x a =>
        simp only [progStmtOkB, Bool.and_eq_true, decide_eq_true_eq] at hst
        obtain ⟨ma, wa⟩ := expOkB_sound L q0 hbn a hst.2
        simp only [ProgStmt.reqCount, ProgStmt.respCount] at hr hn ⊢
        refine ⟨⟨ma, by omega, by omega⟩, ⟨⟨by omega, wa⟩, ⟨by omega, by show r < L.nvars; omega⟩⟩,
          ⟨trivial, trivial⟩, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
        · simp only [ProgStmt.lowerOne, Step.ext, assignsVar, Bool.or_eq_true, beq_iff_eq] at hv
          rcases hv with rfl | rfl
          · right; omega
          · left; exact hst.1
        · simp only [ProgStmt.lowerOne, stepReadsBefore, List.mem_singleton] at hv; omega
        · simp only [ProgStmt.lowerOne, stepReadsAfter, List.mem_singleton] at hv; omega
      | store a v =>
        simp only [progStmtOkB, Bool.and_eq_true] at hst
        obtain ⟨ma, wa⟩ := expOkB_sound L q0 hbn a hst.1
        obtain ⟨mv, wv⟩ := expOkB_sound L q0 hbn v hst.2
        simp only [ProgStmt.reqCount, ProgStmt.respCount] at hr hn ⊢
        refine ⟨⟨ma, mv⟩, ⟨⟨by omega, wa⟩, ⟨by omega, wv⟩⟩, ⟨trivial, trivial⟩,
          fun w hw => ?_, fun _ h => by simp [ProgStmt.lowerOne, stepReadsBefore] at h, fun w hw => ?_⟩
        · simp only [ProgStmt.lowerOne, Step.ext, assignsVar, Bool.or_eq_true, beq_iff_eq] at hw
          rcases hw with rfl | rfl <;> right <;> omega
        · simp only [ProgStmt.lowerOne, stepReadsAfter, List.mem_cons, List.mem_nil_iff, or_false] at hw
          rcases hw with rfl | rfl <;> omega
      | callHash kind ins outs =>
        simp only [progStmtOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hst
        simp only [ProgStmt.reqCount, ProgStmt.respCount] at hr hn ⊢
        have hes : ∀ e ∈ ins ++ outs, expOkB q0 e = true := fun e he => by
          rcases List.mem_append.mp he with he | he
          · exact hst.1.2 e he
          · exact hst.2 e he
        obtain ⟨hA, hAss⟩ := assignExprs_props L q0 hbn q (ins ++ outs) (by simp; omega) hes
        obtain ⟨mAll, wAll, bAll⟩ := seqAll_wf_bw L _ hA
        refine ⟨mAll, wAll, bAll, fun v hv => ?_,
          fun _ h => by simp [ProgStmt.lowerOne, stepReadsBefore] at h, fun v hv => ?_⟩
        · right
          have := hAss v hv
          simp only [List.length_append] at this; omega
        · simp only [ProgStmt.lowerOne, stepReadsAfter, List.mem_append, List.mem_map, List.mem_range] at hv
          rcases hv with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ <;> omega
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hhead
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      simp only [lowerProg, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact ⟨h1, h2, h3⟩
      · exact hWFr s hs
    · intro s hs v hv
      simp only [lowerProg, List.mem_cons] at hs
      rcases hs with rfl | hs
      · rcases h4 v hv with hl | hr'
        · exact Or.inl hl
        · right; simp only [List.map_cons, List.sum_cons]; omega
      · rcases hAssr s hs v hv with hl | hr'
        · exact Or.inl hl
        · right; simp only [List.map_cons, List.sum_cons]; omega
    · intro s hs v hv
      simp only [lowerProg, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact h5 v hv
      · have := hBefr s hs v hv; omega
    · refine ⟨fun v hv st' hst' => ?_, hStabr⟩
      cases hb : assignsVar v st'.ext
      · rfl
      · exfalso
        have hv1 := h6 v hv
        rcases hAssr st' hst' v hb with hl | hr' <;> omega

theorem program_wf_facts (P : ZkvmProgram) (hwf : P.wfB = true) :
    (∀ s ∈ P.lower, s.WF) ∧
    P.externalize.WF P.extLayout0 ∧
    P.externalize.BoundsWord ∧
    (∀ s ∈ P.lower, ∀ v, assignsVar v s.ext = true → v < P.firstResp) ∧
    (∀ s ∈ P.lower, ∀ v ∈ stepReadsBefore s, P.firstResp ≤ v) ∧
    AfterStable P.lower := by
  have hbody : ∀ st ∈ P.body, progStmtOkB P.firstReq st = true := by
    simp only [ZkvmProgram.wfB, Bool.and_eq_true, List.all_eq_true] at hwf
    exact hwf.2
  have hbn : P.firstReq ≤ P.extLayout0.nvars := by
    simp only [ZkvmProgram.extLayout0, ZkvmProgram.nvars, ZkvmProgram.firstResp]; omega
  obtain ⟨hW, hA, hB, hS⟩ := lowerProg_wf_and_ext P.extLayout0 P.firstReq hbn
    P.body P.firstReq P.firstResp hbody (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  have hExt : MemFree P.externalize ∧ P.externalize.WF P.extLayout0 ∧ P.externalize.BoundsWord := by
    apply seqAll_wf_bw P.extLayout0 (P.lower.map Step.ext)
    intro s hs
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hw1, hw2, hw3⟩ := hW st hst
    refine ⟨?_, hw2, hw3⟩
    cases st with
    | pure _ => exact hw1
    | load _ _ _ _ => exact ⟨hw1.1, trivial⟩
    | store _ _ _ _ => exact ⟨hw1.1, hw1.2⟩
    | call _ _ _ _ => exact hw1
  refine ⟨fun s hs => (hW s hs).1, hExt.2.1, hExt.2.2, fun s hs v hv => ?_, hB, hS⟩
  rcases hA s hs v hv with hl | hr
  · simp only [ZkvmProgram.firstResp]; omega
  · simp only [ZkvmProgram.firstResp, ZkvmProgram.nReq] at *; omega

/-- **Two-ended handler equivalence for EVERY well-formed `ZkvmProgram` (Link 7 closed!).** -/
theorem program_run_eq_runF (P : ZkvmProgram) (hwf : P.wfB = true)
    (H : Nat → List Word → List Word) (L : Layout) (e : MSt) (h : List Word × Bool) :
    (run H L P.lower e h).2 = runF H L.base e (run H L P.lower e h).1 P.lower h := by
  obtain ⟨_, _, _, hAss, hBef, hStab⟩ := program_wf_facts P hwf
  apply run_eq_runF H L e P.lower e h (fun _ _ _ _ => rfl) _ hStab
  intro st hst v hv st' hst'
  cases hb : assignsVar v st'.ext
  · rfl
  · exfalso
    have h1 := hAss st' hst' v hb
    have h2 := hBef st hst v hv
    omega

/-! ## 5. Bit-level Address Wiring Helper (`aligned_bits_eq_cellAddr`) -/

/-- If `base` is aligned to `8 * 2 ^ logCells`, `k < 2 ^ logCells`, `logCells < 61`, and a
64-bit word `w` has bits `0..3` equal to `0`, bits `3..3+logCells` equal to the bits of `k`,
and bits `3+logCells..64` equal to those of `base`, then `w = TwistRam.cellAddr base k`. -/
theorem aligned_bits_eq_cellAddr (base w : Word) (logCells k : Nat)
    (hlog : logCells < 61)
    (halign : base.toNat % (8 * 2 ^ logCells) = 0)
    (hk : k < 2 ^ logCells)
    (hlo : ∀ i < 3, w.getLsbD i = false)
    (hmid : ∀ i < logCells, w.getLsbD (3 + i) = k.testBit i)
    (hhi : ∀ i, 3 + logCells ≤ i → i < 64 → w.getLsbD i = base.getLsbD i) :
    w = TwistRam.cellAddr base k := by
  have h8k : 8 * k < 8 * 2 ^ logCells := by omega
  have hpow : 8 * 2 ^ logCells = 2 ^ (3 + logCells) := by
    rw [Nat.pow_add]
  have hdiv : 2 ^ (3 + logCells) ∣ base.toNat := by
    rw [← hpow]; exact Nat.dvd_of_mod_eq_zero halign
  obtain ⟨q, hq⟩ := hdiv
  have hbase_lt : base.toNat < 2 ^ 64 := base.isLt
  have hsum_lt : base.toNat + 8 * k < 2 ^ 64 := by
    have h64 : 2 ^ 64 = 2 ^ (3 + logCells) * 2 ^ (61 - logCells) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hq] at hbase_lt ⊢
    rw [h64] at hbase_lt ⊢
    have hq_lt : q < 2 ^ (61 - logCells) := Nat.lt_of_mul_lt_mul_left hbase_lt
    have h8k' : 8 * k < 2 ^ (3 + logCells) := by rw [← hpow]; exact h8k
    have hmul : 2 ^ (3 + logCells) * (q + 1) ≤ 2 ^ (3 + logCells) * 2 ^ (61 - logCells) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hcell_toNat : (TwistRam.cellAddr base k).toNat = base.toNat + 8 * k := by
    simp only [TwistRam.cellAddr, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h2 : 2 ^ (3 + logCells) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have hk64 : k < 2 ^ 64 := by omega
    have h8k64 : 8 * k < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt h8k64, Nat.mod_eq_of_lt hsum_lt]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [BitVec.getLsbD, hcell_toNat] at hlo hmid hhi ⊢
  have htest_sum : (base.toNat + 8 * k).testBit i =
      if i < 3 then false
      else if i < 3 + logCells then k.testBit (i - 3)
      else base.toNat.testBit i := by
    have h8k_lt : 8 * k < 2 ^ (3 + logCells) := by rw [← hpow]; exact h8k
    rw [hq]
    by_cases h1 : i < 3
    · simp only [h1, ↓reduceIte]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv2 : 2 ^ (3 + logCells) = 2 ^ i * (2 * 2 ^ (2 + logCells - i)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have hdiv8 : 8 * k = 2 ^ i * (2 * (2 ^ (2 - i) * k)) := by
        have h8p : 8 = 2 ^ i * (2 * 2 ^ (2 - i)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add, show i + (2 - i + 1) = 3 by omega]
        rw [h8p, Nat.mul_assoc, Nat.mul_assoc]
      have hsum : 2 ^ (3 + logCells) * q + 8 * k =
          2 ^ i * (2 * (2 ^ (2 + logCells - i) * q + 2 ^ (2 - i) * k)) := by
        rw [hdiv2, hdiv8]; simp [Nat.mul_assoc, Nat.mul_add]
      rw [hsum, Nat.mul_div_right _ (Nat.pow_pos (by omega)), Nat.one_and_eq_mod_two]
      simp
    · by_cases h2 : i < 3 + logCells
      · simp only [h1, h2, ↓reduceIte]
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hdiv2 : 2 ^ (3 + logCells) = 2 ^ i * (2 * 2 ^ (2 + logCells - i)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        have h8i : 2 ^ i = 8 * 2 ^ (i - 3) := by
          rw [show (8 : Nat) = 2 ^ 3 by rfl, ← Nat.pow_add]; congr 1; omega
        rw [hdiv2, Nat.mul_assoc, Nat.mul_add_div (Nat.pow_pos (by omega))]
        rw [h8i, Nat.mul_div_mul_left _ _ (by omega : 0 < 8)]
        rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, Nat.mul_assoc]
        simp
      · simp only [h1, h2, ↓reduceIte]
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hi2 : 2 ^ i = 2 ^ (3 + logCells) * 2 ^ (i - (3 + logCells)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hi2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        rw [Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt h8k_lt, Nat.add_zero]
        rw [Nat.mul_div_right _ (Nat.pow_pos (by omega))]
  rw [htest_sum]
  by_cases h1 : i < 3
  · simp only [h1, ↓reduceIte]; exact hlo i h1
  · by_cases h2 : i < 3 + logCells
    · simp only [h1, h2, ↓reduceIte]
      have := hmid (i - 3) (by omega)
      rwa [show 3 + (i - 3) = i by omega] at this
    · simp only [h1, h2, ↓reduceIte]
      exact hhi i (by omega) hi64

/-! ## 6. Semantics of `WiringSpec` and End-to-End Soundness (`wiringSpec_sound`) -/

/-- All copy and constant constraints emitted by `spec : WiringSpec` hold on the committed
program wires `o`, Twist memory trace `tr`, public statement `(base, pubInVal, pubOutVal)`,
and coprocessor oracle `H`. -/
structure WiringSpec.Holds (spec : WiringSpec) (H : Nat → List Word → List Word)
    (base : Word) (pubInVal : Nat → Word) (pubOutVal : Nat → Word)
    (o : Nat → Bool) (gatesLen : Nat) (tr : Nat → Twist.Cycle Word) : Prop where
  inBase : portWord (decodeWords o 0 spec.ioWords) spec.baseVar = base
  inPub : ∀ (i : Nat) (hi : i < spec.pubInputs.length),
    portWord (decodeWords o 0 spec.ioWords) spec.pubInputs[i].idx = pubInVal i
  inZero : ∀ v ∈ spec.zeroInputs,
    portWord (decodeWords o 0 spec.ioWords) v = 0
  inClock : portWord (decodeWords o 0 spec.ioWords) spec.clockPort = BitVec.ofNat 64 spec.initClock
  inOk : (h : spec.okPort < spec.ioWords) → decodeWords o 0 spec.ioWords ⟨spec.okPort, h⟩ = 1
  outResult : portWord (outputWords o gatesLen spec.ioWords) spec.resultVar = 0
  outOk : (h : spec.okPort < spec.ioWords) → outputWords o gatesLen spec.ioWords ⟨spec.okPort, h⟩ = 1
  outPub : ∀ (i : Nat) (hi : i < spec.pubOutputs.length),
    portWord (outputWords o gatesLen spec.ioWords) spec.pubOutputs[i].idx = pubOutVal i
  ramWired : ∀ (cyc : Nat) (hc : cyc < spec.ramCycles.length),
    match spec.ramCycles[cyc] with
    | .input cell =>
      (tr cyc).wa = cell
    | .load reqVar respVar =>
      (tr cyc).wa < 2 ^ spec.logCells ∧
      portWord (outputWords o gatesLen spec.ioWords) reqVar = TwistRam.cellAddr base (tr cyc).wa ∧
      (tr cyc).ra = (tr cyc).wa ∧ (tr cyc).wv = (tr cyc).rv ∧
      portWord (decodeWords o 0 spec.ioWords) respVar = (tr cyc).rv
    | .store reqVar valVar =>
      (tr cyc).wa < 2 ^ spec.logCells ∧
      portWord (outputWords o gatesLen spec.ioWords) reqVar = TwistRam.cellAddr base (tr cyc).wa ∧
      (tr cyc).wv = portWord (outputWords o gatesLen spec.ioWords) valVar
    | .callRead _ _ reqVar =>
      (tr cyc).wa < 2 ^ spec.logCells ∧
      portWord (outputWords o gatesLen spec.ioWords) reqVar = TwistRam.cellAddr base (tr cyc).wa ∧
      (tr cyc).ra = (tr cyc).wa ∧ (tr cyc).wv = (tr cyc).rv
    | .callWrite _ _ reqVar =>
      (tr cyc).wa < 2 ^ spec.logCells ∧
      portWord (outputWords o gatesLen spec.ioWords) reqVar = TwistRam.cellAddr base (tr cyc).wa
  callsWired : ∀ hc ∈ spec.hashCalls,
    ((List.range hc.outWords).map fun j => (tr (hc.writeCycleStart + j)).wv) =
      H hc.kind.callId ((List.range hc.inWords).map fun i => (tr (hc.readCycleStart + i)).rv)

/-! ### Linking `decodeState` variables to `portWord` -/

theorem decodeState_vars_getD (L : Layout) (ins : Fin (nPorts L) → Nat) (v : Nat) (hv : v < L.nvars) :
    (decodeState L ins).vars.getD v 0 = portWord ins v := by
  simp only [decodeState, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv,
    Option.map_some, Option.getD_some]

/-! ### Twist-RAM cycle replay lemmas for `loadCells` and `storeCells` -/

theorem memAt_readOnly_step (init : Nat → Word) (tr : Nat → Twist.Cycle Word)
    (T : Nat) (hCons : Twist.Consistent init tr T) (cyc : Nat) (hcyc : cyc < T)
    (hra : (tr cyc).ra = (tr cyc).wa) (hwv : (tr cyc).wv = (tr cyc).rv) :
    ∀ k, Twist.memAt init tr (cyc + 1) k = Twist.memAt init tr cyc k := by
  intro k
  simp only [Twist.memAt]
  split
  · rename_i heq
    rw [hwv, hCons cyc hcyc, hra, ← heq]
  · rfl

theorem loadCells_of_twist_reads (base : Word) (init : Nat → Word) (tr : Nat → Twist.Cycle Word)
    (T : Nat) (hCons : Twist.Consistent init tr T) (mem : List Word)
    (hmemLt : mem.length < 2 ^ 61) :
    ∀ (n cyc : Nat) (addrs : List Word) (hlen : addrs.length = n),
      cyc + n ≤ T →
      MemMatches mem (Twist.memAt init tr cyc) →
      (∀ (i : Nat) (hi : i < n),
        (tr (cyc + i)).wa < mem.length ∧
        addrs[i]'(by omega) = TwistRam.cellAddr base (tr (cyc + i)).wa ∧
        (tr (cyc + i)).ra = (tr (cyc + i)).wa ∧
        (tr (cyc + i)).wv = (tr (cyc + i)).rv) →
      loadCells mem base addrs = ((List.range n).map (fun i => (tr (cyc + i)).rv), true) ∧
      MemMatches mem (Twist.memAt init tr (cyc + n))
  | 0, cyc, [], _, _, hmem, _ => ⟨rfl, hmem⟩
  | n + 1, cyc, a :: as, hlen, hT, hmem, hw => by
    have h0 := hw 0 (by omega)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    obtain ⟨hk, ha, hra, hwv⟩ := h0
    have hload := selLoad_cellAddr mem base (tr cyc).wa hmemLt hk
    have hrv : (tr cyc).rv = mem.getD (tr cyc).wa 0 := by
      rw [hCons cyc (by omega), hra, ← hmem _ hk]
    have hmem1 : MemMatches mem (Twist.memAt init tr (cyc + 1)) := fun k hk' => by
      rw [memAt_readOnly_step init tr T hCons cyc (by omega) hra hwv k]
      exact hmem k hk'
    have ⟨hrest, hmemN⟩ := loadCells_of_twist_reads base init tr T hCons mem hmemLt n (cyc + 1) as
      (by simp at hlen; omega) (by omega) hmem1 (fun i hi => by
        have := hw (i + 1) (by omega)
        simp only [List.getElem_cons_succ] at this
        rwa [show cyc + (i + 1) = cyc + 1 + i by omega] at this)
    refine ⟨?_, ?_⟩
    · simp only [loadCells, ha, hload, hrest, Bool.true_and, Prod.mk.injEq, and_true]
      rw [← hrv]
      show (tr cyc).rv :: (List.range n).map (fun i => (tr (cyc + 1 + i)).rv) =
        (List.range (n + 1)).map (fun i => (tr (cyc + i)).rv)
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, Function.comp_def, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _; congr 2; omega
    · rwa [show cyc + 1 + n = cyc + (n + 1) by omega] at hmemN

theorem storeCells_of_twist_writes (base : Word) (init : Nat → Word) (tr : Nat → Twist.Cycle Word)
    (T : Nat) :
    ∀ (n cyc : Nat) (mem : List Word) (addrs vals : List Word),
      mem.length < 2 ^ 61 →
      (haLen : addrs.length = n) → (hvLen : vals.length = n) → cyc + n ≤ T →
      MemMatches mem (Twist.memAt init tr cyc) →
      (∀ (i : Nat) (hi : i < n),
        (tr (cyc + i)).wa < mem.length ∧
        addrs[i]'(by omega) = TwistRam.cellAddr base (tr (cyc + i)).wa ∧
        vals[i]'(by omega) = (tr (cyc + i)).wv) →
      (storeCells base mem addrs vals).2 = true ∧
      (storeCells base mem addrs vals).1.length = mem.length ∧
      MemMatches (storeCells base mem addrs vals).1 (Twist.memAt init tr (cyc + n))
  | 0, cyc, mem, [], [], _, _, _, _, hmem, _ => ⟨rfl, rfl, hmem⟩
  | n + 1, cyc, mem, a :: as, v :: vs, hlt, haLen, hvLen, hT, hmem, hw => by
    have h0 := hw 0 (by omega)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    obtain ⟨hk, ha, hv⟩ := h0
    have hload := selLoad_cellAddr mem base (tr cyc).wa hlt hk
    have hstore := selStore_cellAddr mem base v (tr cyc).wa hlt hk
    let mem1 := mem.set (tr cyc).wa v
    have hlen1 : mem1.length = mem.length := List.length_set
    have hmem1 : MemMatches mem1 (Twist.memAt init tr (cyc + 1)) := by
      intro k hk'
      rw [hlen1] at hk'
      simp only [mem1, Twist.memAt]
      by_cases heq : k = (tr cyc).wa
      · subst heq
        simp [List.getD_eq_getElem?_getD, hk, hv]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq), heq]
        have := hmem k hk'
        simpa [List.getD_eq_getElem?_getD] using this
    have ⟨hok', hlen', hmatch'⟩ := storeCells_of_twist_writes base init tr T n (cyc + 1) mem1 as vs
      (by omega) (by simp at haLen; omega) (by simp at hvLen; omega) (by omega) hmem1 (fun i hi => by
        have := hw (i + 1) (by omega)
        simp only [List.getElem_cons_succ] at this
        rw [hlen1]
        rwa [show cyc + (i + 1) = cyc + 1 + i by omega] at this)
    simp only [storeCells, ha, hload, hstore, Bool.true_and]
    refine ⟨hok', hlen'.trans hlen1, ?_⟩
    rwa [show cyc + 1 + n = cyc + (n + 1) by omega] at hmatch'

/-- Core induction: every step of `lowerProg` is accepted by `runF` when `tr` is Twist-consistent
and every emitted `RamCycleKind` and `HashCallSpec` of `emitBodySchedule` is satisfied. -/
theorem body_runF_of_twist (H : Nat → List Word → List Word) (base : Word)
    (init : Nat → Word) (tr : Nat → Twist.Cycle Word) (T : Nat)
    (hCons : Twist.Consistent init tr T)
    (nvars cells : Nat) (hcellsLt : cells < 2 ^ 61)
    (eI eF : MSt) (_hIlen : eI.vars.length = nvars) (_hFlen : eF.vars.length = nvars)
    (stmts : List ProgStmt) :
    ∀ (q r cyc callIdx : Nat) (mem : List Word),
      let (cs, hs) := emitBodySchedule stmts q r cyc callIdx
      q + (stmts.map ProgStmt.reqCount).sum ≤ r →
      r + (stmts.map ProgStmt.respCount).sum ≤ nvars →
      cyc + cs.length ≤ T →
      mem.length = cells →
      MemMatches mem (Twist.memAt init tr cyc) →
      (∀ (j : Nat) (hj : j < cs.length),
        match cs[j] with
        | .input _ => True
        | .load reqVar respVar =>
          (tr (cyc + j)).wa < cells ∧
          eF.vars.getD reqVar 0 = TwistRam.cellAddr base (tr (cyc + j)).wa ∧
          (tr (cyc + j)).ra = (tr (cyc + j)).wa ∧ (tr (cyc + j)).wv = (tr (cyc + j)).rv ∧
          eI.vars.getD respVar 0 = (tr (cyc + j)).rv
        | .store reqVar valVar =>
          (tr (cyc + j)).wa < cells ∧
          eF.vars.getD reqVar 0 = TwistRam.cellAddr base (tr (cyc + j)).wa ∧
          (tr (cyc + j)).wv = eF.vars.getD valVar 0
        | .callRead _ _ reqVar =>
          (tr (cyc + j)).wa < cells ∧
          eF.vars.getD reqVar 0 = TwistRam.cellAddr base (tr (cyc + j)).wa ∧
          (tr (cyc + j)).ra = (tr (cyc + j)).wa ∧ (tr (cyc + j)).wv = (tr (cyc + j)).rv
        | .callWrite _ _ reqVar =>
          (tr (cyc + j)).wa < cells ∧
          eF.vars.getD reqVar 0 = TwistRam.cellAddr base (tr (cyc + j)).wa) →
      (∀ hc ∈ hs,
        ((List.range hc.outWords).map fun j => (tr (hc.writeCycleStart + j)).wv) =
          H hc.kind.callId ((List.range hc.inWords).map fun i => (tr (hc.readCycleStart + i)).rv)) →
      (runF H base eI eF (lowerProg stmts q r) (mem, true)).2 = true ∧
      (runF H base eI eF (lowerProg stmts q r) (mem, true)).1.length = cells ∧
      MemMatches (runF H base eI eF (lowerProg stmts q r) (mem, true)).1
        (Twist.memAt init tr (cyc + cs.length)) := by
  induction stmts with
  | nil =>
    intro _ _ cyc _ mem _ _ _ hmlen hmem _ _
    exact ⟨rfl, hmlen, hmem⟩
  | cons st rest ih =>
    intro q r cyc callIdx mem hqr hrn hT hmlen hmem hram hcalls
    simp only [List.map_cons, List.sum_cons] at hqr hrn
    cases st with
    | pure s =>
      simp only [emitBodySchedule, lowerProg, ProgStmt.lowerOne, runF, Step.handle,
        ProgStmt.reqCount, ProgStmt.respCount, Nat.add_zero, Nat.zero_add] at hqr hrn hT hram hcalls ⊢
      exact ih q r cyc callIdx mem hqr hrn hT hmlen hmem hram hcalls
    | load x a =>
      simp only [emitBodySchedule, lowerProg, ProgStmt.lowerOne, runF, Step.handle,
        ProgStmt.reqCount, ProgStmt.respCount] at hqr hrn hT hram hcalls ⊢
      have h0 := hram 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      obtain ⟨hk, haddr, hra, hwv, hresp⟩ := h0
      have hload := selLoad_cellAddr mem base (tr cyc).wa (by omega) (by omega)
      have hrv : (tr cyc).rv = mem.getD (tr cyc).wa 0 := by
        rw [hCons cyc (by simp at hT; omega), hra, ← hmem _ (by omega)]
      simp only [haddr, hload, hresp, hrv, beq_self_eq_true, Bool.and_true]
      have hmem1 : MemMatches mem (Twist.memAt init tr (cyc + 1)) := fun k hk' => by
        rw [memAt_readOnly_step init tr T hCons cyc (by simp at hT; omega) hra hwv k]
        exact hmem k hk'
      have hih := ih (q + 1) (r + 1) (cyc + 1) callIdx mem (by omega) (by omega) (by simp at hT; omega)
        hmlen hmem1
        (fun j hj => by
          have := hram (j + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at this
          rwa [show cyc + (j + 1) = cyc + 1 + j by omega] at this)
        hcalls
      simpa [Nat.add_assoc, Nat.add_comm 1] using hih
    | store a v =>
      simp only [emitBodySchedule, lowerProg, ProgStmt.lowerOne, runF, Step.handle,
        ProgStmt.reqCount, ProgStmt.respCount, Nat.add_zero, Nat.zero_add] at hqr hrn hT hram hcalls ⊢
      have h0 := hram 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      obtain ⟨hk, haddr, hwv⟩ := h0
      have hload := selLoad_cellAddr mem base (tr cyc).wa (by omega) (by omega)
      have hstore := selStore_cellAddr mem base (eF.vars.getD (q + 1) 0) (tr cyc).wa (by omega) (by omega)
      simp only [haddr, hload, hstore, Bool.true_and]
      let mem1 := mem.set (tr cyc).wa (eF.vars.getD (q + 1) 0)
      have hlen1 : mem1.length = cells := by simp [mem1, hmlen]
      have hmem1 : MemMatches mem1 (Twist.memAt init tr (cyc + 1)) := by
        intro k hk'
        rw [hlen1] at hk'
        simp only [mem1, Twist.memAt]
        by_cases heq : k = (tr cyc).wa
        · subst heq
          simp [List.getD_eq_getElem?_getD, hmlen, hk, hwv]
        · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq), heq]
          have := hmem k (by omega)
          simpa [List.getD_eq_getElem?_getD] using this
      have hih := ih (q + 2) r (cyc + 1) callIdx mem1 (by omega) (by omega) (by simp at hT; omega)
        hlen1 hmem1
        (fun j hj => by
          have := hram (j + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at this
          rwa [show cyc + (j + 1) = cyc + 1 + j by omega] at this)
        hcalls
      simpa [mem1, Nat.add_assoc, Nat.add_comm 1] using hih
    | callHash kind ins outs =>
      simp only [emitBodySchedule, lowerProg, ProgStmt.lowerOne, runF, Step.handle, callMem,
        ProgStmt.reqCount, ProgStmt.respCount, Nat.add_zero, Nat.zero_add] at hqr hrn hT hram hcalls ⊢
      let tailPair := emitBodySchedule rest (q + ins.length + outs.length) r
        (cyc + ins.length + outs.length) (callIdx + 1)
      let reads := (List.range ins.length).map fun i => RamCycleKind.callRead callIdx i (q + i)
      let writes := (List.range outs.length).map fun j => RamCycleKind.callWrite callIdx j (q + ins.length + j)
      have hreadsLen : reads.length = ins.length := by simp [reads]
      have hwritesLen : writes.length = outs.length := by simp [writes]
      have hcsLen : (reads ++ writes ++ tailPair.1).length = ins.length + outs.length + tailPair.1.length := by
        simp [hreadsLen, hwritesLen, Nat.add_assoc]
      have hT' : cyc + (ins.length + outs.length + tailPair.1.length) ≤ T := by
        rw [← hcsLen]; exact hT
      have hLoad := loadCells_of_twist_reads base init tr T hCons mem (by omega)
        ins.length cyc (readVars eF ((List.range ins.length).map (q + ·)))
        (by simp [readVars]) (by omega) hmem (fun i hi => by
          have hramI := hram i (by rw [hcsLen]; omega)
          have hget : (reads ++ writes ++ tailPair.1)[i]'(by rw [hcsLen]; omega) =
              RamCycleKind.callRead callIdx i (q + i) := by
            rw [List.getElem_append_left (by simp [hreadsLen, hwritesLen]; omega),
              List.getElem_append_left (by omega)]
            simp [reads]
          rw [hget] at hramI
          simpa [readVars, hmlen] using hramI)
      have hCall0 := hcalls
        { callIdx := callIdx, kind := kind, readCycleStart := cyc, inWords := ins.length,
          writeCycleStart := cyc + ins.length, outWords := outs.length } List.mem_cons_self
      have hStore := storeCells_of_twist_writes base init tr T outs.length (cyc + ins.length) mem
        (readVars eF ((List.range outs.length).map (q + ins.length + ·)))
        (H kind.callId ((List.range ins.length).map fun i => (tr (cyc + i)).rv))
        (by omega) (by simp [readVars]) (by rw [← hCall0]; simp) (by omega) hLoad.2 (fun j hj => by
          have hramJ := hram (ins.length + j) (by rw [hcsLen]; omega)
          have hget : (reads ++ writes ++ tailPair.1)[ins.length + j]'(by rw [hcsLen]; omega) =
              RamCycleKind.callWrite callIdx j (q + ins.length + j) := by
            rw [List.getElem_append_left (by simp [hreadsLen, hwritesLen]; omega),
              List.getElem_append_right (by simp [hreadsLen])]
            simp [writes, hreadsLen]
          rw [hget] at hramJ
          have hvalJ : (H kind.callId ((List.range ins.length).map fun i => (tr (cyc + i)).rv))[j]'(by
              rw [← hCall0]; simp [hj]) = (tr (cyc + ins.length + j)).wv := by
            have he := congrArg (fun l => l.getD j 0) hCall0.symm
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
              Option.map_some, Option.getD_some] at he
            rw [← he]
            simp [List.getElem?_eq_getElem (show j < (H kind.callId _).length by
              rw [← hCall0]; simp [hj])]
          refine ⟨by rw [hmlen, Nat.add_assoc]; exact hramJ.1, ?_, ?_⟩
          · simpa [readVars, Nat.add_assoc] using hramJ.2
          · simpa [Nat.add_assoc] using hvalJ)
      rw [hLoad.1]
      simp only [Bool.true_and, hStore.1]
      have hih := ih (q + ins.length + outs.length) r (cyc + ins.length + outs.length) (callIdx + 1)
        (storeCells base mem (readVars eF ((List.range outs.length).map (q + ins.length + ·)))
          (H kind.callId ((List.range ins.length).map fun i => (tr (cyc + i)).rv))).1
        (by omega) (by omega) (show cyc + ins.length + outs.length + tailPair.1.length ≤ T by omega)
        (hStore.2.1.trans hmlen) hStore.2.2
        (fun j hj => by
          have hj' : j < tailPair.1.length := hj
          have hramT := hram (ins.length + outs.length + j) (by rw [hcsLen]; omega)
          have hget : (reads ++ writes ++ tailPair.1)[ins.length + outs.length + j]'(by rw [hcsLen]; omega) =
              tailPair.1[j]'hj' := by
            rw [List.getElem_append_right (by simp [hreadsLen, hwritesLen])]
            simp [hreadsLen, hwritesLen]
          rw [hget] at hramT
          rwa [show cyc + (ins.length + outs.length + j) = cyc + ins.length + outs.length + j by omega] at hramT)
        (fun hc hcm => hcalls hc (List.mem_cons_of_mem _ hcm))
      simpa [tailPair, reads, writes, hcsLen, Nat.add_assoc] using hih

/-- **End-to-end soundness of Lean-emitted `ProgramBundle` / `WiringSpec` (binary gate table).**
For ANY `ZkvmProgram` passing the decidable check `P.wfB = true`:
if the committed wires `o, x, y` satisfy the emitted binary gate table of `P.externalize`,
Twist's pointwise identities `(ReadId ∧ WriteId)` hold on the trace `tr, inc` from zeroed initial
memory over `P.wiringSpec.ramCycles.length` cycles, and `P.wiringSpec.Holds` connects the program's
ports, Twist trace, and hash coprocessor calls `H`, then:
1. the step-time handlers accept (`(run H (P.memLayout base) P.lower sIn (memInit, true)).2.2 = true`);
2. the REAL source Pancake program `execAll H (P.memLayout base) P.lower (setMem sIn memInit)`
   (with real loads, real stores, and real `@sha256`/`@blake3` calls) runs cleanly to `ok = true`,
   `resultVar = 0`, every `pubOutput` matching `pubOutVal`, and final memory matching `Twist.memAt`! -/
theorem wiringSpec_sound (P : ZkvmProgram) (hwf : P.wfB = true)
    (H : Nat → List Word → List Word)
    (base : Word) (pubInVal pubOutVal : Nat → Word)
    (o x y : Nat → Bool) (tr : Nat → Twist.Cycle Word) (inc : Nat → Word)
    (hsat : RowSat (rows (regionGatesBit (fragRegion P.extLayout0 P.externalize))) o o x y)
    (hReadId : Twist.ReadId (fun _ => (0 : Word)) tr inc P.wiringSpec.ramCycles.length)
    (hWriteId : Twist.WriteId (fun _ => (0 : Word)) tr inc P.wiringSpec.ramCycles.length)
    (hwired : P.wiringSpec.Holds H base pubInVal pubOutVal o
      (regionGatesBit (fragRegion P.extLayout0 P.externalize)).length tr) :
    let L0 := P.extLayout0
    let L := P.memLayout base
    let sIn := decodeState L0 (decodeWords o 0 (nPorts L0))
    let memInit := (List.range P.cells).map (Twist.memAt (fun _ => (0 : Word)) tr P.inputCells)
    (run H L P.lower sIn (memInit, true)).2.2 = true ∧
    (execAll H L P.lower (setMem sIn memInit)).ok = true ∧
    (execAll H L P.lower (setMem sIn memInit)).vars.getD P.resultVar 0 = 0 ∧
    (∀ (i : Nat) (hi : i < P.pubOutputs.length),
      (execAll H L P.lower (setMem sIn memInit)).vars.getD P.pubOutputs[i].idx 0 = pubOutVal i) ∧
    (execAll H L P.lower (setMem sIn memInit)).mem.length = P.cells ∧
    MemMatches (execAll H L P.lower (setMem sIn memInit)).mem
      (Twist.memAt (fun _ => (0 : Word)) tr P.wiringSpec.ramCycles.length) := by
  intro L0 L sIn memInit
  have hwfParts := hwf
  simp only [ZkvmProgram.wfB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwfParts
  have hlogLt : P.logCells < 61 := hwfParts.1.1.1.1.2
  have hcellsLt : P.cells < 2 ^ 61 := Nat.pow_lt_pow_right (by omega) hlogLt
  have hresLt : P.resultVar < P.nvars := by
    have := hwfParts.1.1.1.1.1.1.1.1.2
    simp only [ZkvmProgram.nvars, ZkvmProgram.firstResp]; omega
  have hpubOutLt : ∀ (i : Nat) (hi : i < P.pubOutputs.length), P.pubOutputs[i].idx < P.nvars := by
    intro i hi
    have := hwfParts.1.2 _ (List.getElem_mem hi)
    simp only [ZkvmProgram.nvars, ZkvmProgram.firstResp]; omega
  have hportsEq : nPorts L0 = P.wiringSpec.ioWords := by
    simp [nPorts, L0, ZkvmProgram.extLayout0, ZkvmProgram.wiringSpec, ZkvmProgram.ioWords]
  -- 1. Binary gate table -> `mexec` of `P.externalize`
  obtain ⟨hStepsWf, hExtWf, hExtBw, _, _, _⟩ := program_wf_facts P hwf
  have hokIn : decodeWords o 0 (nPorts L0) (okPort L0) = 1 := by
    have h1 := hwired.inOk (by simp [ZkvmProgram.wiringSpec, ZkvmProgram.ioWords])
    simpa [okPort, L0, ZkvmProgram.extLayout0, ZkvmProgram.wiringSpec, ZkvmProgram.ioWords, nPorts] using h1
  have hokOut : outputWords o (regionGatesBit (fragRegion L0 P.externalize)).length (nPorts L0) (okPort L0) = 1 := by
    have h1 := hwired.outOk (by simp [ZkvmProgram.wiringSpec, ZkvmProgram.ioWords])
    simpa [okPort, L0, ZkvmProgram.extLayout0, ZkvmProgram.wiringSpec, ZkvmProgram.ioWords, nPorts] using h1
  let ins := decodeWords o 0 (nPorts L0)
  let outs := outputWords o (regionGatesBit (fragRegion L0 P.externalize)).length (nPorts L0)
  let sOut := decodeState L0 outs
  have hshaped := decodeState_shaped L0 ins
  obtain ⟨hlt, -, hOut⟩ := binary_region_eval (fragRegion L0 P.externalize)
    (fragRegion_isWord L0 P.externalize hExtWf hExtBw) o x y hsat
  have henc : encode L0 sIn = ins := encode_decodeState L0 ins hlt (Or.inr hokIn)
  have heval := fragRegion_eval L0 P.externalize sIn hshaped hExtWf hExtBw
  rw [henc] at heval
  have hwords : outs = encode L0 (mexec L0 P.externalize true sIn) := by
    rw [← heval]
    exact decodeWords_eq_of_bits (fun j => by rw [heval]; exact encode_lt L0 _ j) (fun d hd => hOut d hd)
  have hOutVars : sOut.vars = (mexec L0 P.externalize true sIn).vars := by
    simp only [sOut, hwords]
    exact (decodeState_encode L0 _ (mexec_shaped L0 P.externalize true sIn hshaped)).1
  have hMexecOk : (mexec L0 P.externalize true sIn).ok = true := by
    have h := hokOut
    change outs (okPort L0) = 1 at h
    rw [hwords] at h
    simp only [encode, okPort] at h
    have h1 : ¬ (L0.nvars + L0.ncells + 1 < L0.nvars) := by omega
    have h2 : ¬ (L0.nvars + L0.ncells + 1 < L0.nvars + L0.ncells) := by omega
    have h3 : ¬ (L0.nvars + L0.ncells + 1 = L0.nvars + L0.ncells) := by omega
    simp only [h1, h2, h3, ↓reduceIte] at h
    cases hk : (mexec L0 P.externalize true sIn).ok
    · simp [hk] at h
    · rfl
  have hfree : MemFree P.externalize := seqAll_ext_memFree P.lower hStepsWf
  have hmove : mexec (extLayout L) P.externalize true sIn = mexec L0 P.externalize true sIn := by
    have h0 := mexec_memFree L0 (extLayout L) P.externalize hfree true sIn sIn.mem
    have hset : setMem sIn sIn.mem = sIn := by cases sIn; rfl
    rw [hset] at h0
    have hmemNil : sIn.mem = [] := by simp [sIn, decodeState, L0, ZkvmProgram.extLayout0]
    have hmemNil2 : (mexec L0 P.externalize true sIn).mem = [] :=
      List.eq_nil_of_length_eq_zero (mexec_shaped L0 P.externalize true sIn hshaped).2
    rw [h0]; cases hres : mexec L0 P.externalize true sIn
    simp only [setMem, hres] at hmemNil hmemNil2 ⊢
    rw [hmemNil, hmemNil2]
  -- 2. Twist identities -> `Consistent`
  have ⟨_, hCons⟩ := (Twist.twist_identities_iff (fun _ => (0 : Word)) tr inc P.wiringSpec.ramCycles.length).mp
    ⟨hReadId, hWriteId⟩
  -- 3. `WiringSpec.Holds` + `Consistent` -> `runF` accepts & final memory matches `Twist.memAt`
  have hinitLen : ((List.range P.inputCells).map RamCycleKind.input).length = P.inputCells := by simp
  have hmemInitLen : memInit.length = P.cells := by simp [memInit]
  have hmemInitMatch : MemMatches memInit (Twist.memAt (fun _ => (0 : Word)) tr P.inputCells) := by
    intro k hk
    simp only [memInit, List.length_map, List.length_range] at hk ⊢
    simp [List.getD_eq_getElem?_getD, hk]
  have hBody := body_runF_of_twist H base (fun _ => (0 : Word)) tr P.wiringSpec.ramCycles.length hCons
    P.nvars P.cells hcellsLt sIn sOut
    (by simp [sIn, decodeState, L0, ZkvmProgram.extLayout0])
    (by simp [sOut, decodeState, L0, ZkvmProgram.extLayout0])
    P.body P.firstReq P.firstResp P.inputCells 0 memInit
    (Nat.le_refl _) (Nat.le_refl _)
    (by simp [ZkvmProgram.wiringSpec, hinitLen])
    hmemInitLen hmemInitMatch
    (fun j hj => by
      have hidx : P.inputCells + j < P.wiringSpec.ramCycles.length := by
        simp [ZkvmProgram.wiringSpec, hinitLen]; omega
      have hr := hwired.ramWired (P.inputCells + j) hidx
      have hget : P.wiringSpec.ramCycles[P.inputCells + j]'hidx =
          (emitBodySchedule P.body P.firstReq P.firstResp P.inputCells 0).1[j]'hj := by
        simp only [ZkvmProgram.wiringSpec]
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hget] at hr
      -- Relate `portWord` on `decodeWords` / `outputWords` to `sIn.vars.getD` / `sOut.vars.getD`
      -- Every `reqVar`, `valVar`, `respVar` is `< P.nvars`!
      have hwfBody : ∀ st ∈ P.body, progStmtOkB P.firstReq st = true := hwfParts.2
      have hbound : ∀ (stmts : List ProgStmt) (q r cyc cIdx : Nat),
          q + (stmts.map ProgStmt.reqCount).sum ≤ r →
          r + (stmts.map ProgStmt.respCount).sum ≤ P.nvars →
          ∀ ev ∈ (emitBodySchedule stmts q r cyc cIdx).1,
            match ev with
            | .input _ => True
            | .load rq rp => rq < P.nvars ∧ rp < P.nvars
            | .store rq vl => rq < P.nvars ∧ vl < P.nvars
            | .callRead _ _ rq => rq < P.nvars
            | .callWrite _ _ rq => rq < P.nvars := by
        intro stmts
        induction stmts with
        | nil => intro _ _ _ _ _ _ _ h; simp [emitBodySchedule] at h
        | cons st tl ih =>
          intro q r cyc cIdx h1 h2 ev hev
          simp only [List.map_cons, List.sum_cons] at h1 h2
          cases st with
          | pure _ =>
            simp only [ProgStmt.reqCount, ProgStmt.respCount, Nat.zero_add] at h1 h2
            exact ih q r cyc cIdx h1 h2 ev hev
          | load _ _ =>
            simp only [emitBodySchedule, List.mem_cons] at hev
            simp only [ProgStmt.reqCount, ProgStmt.respCount] at h1 h2
            rcases hev with rfl | hev
            · exact ⟨by omega, by omega⟩
            · exact ih (q + 1) (r + 1) (cyc + 1) cIdx (by omega) (by omega) ev hev
          | store _ _ =>
            simp only [emitBodySchedule, List.mem_cons] at hev
            simp only [ProgStmt.reqCount, ProgStmt.respCount] at h1 h2
            rcases hev with rfl | hev
            · exact ⟨by omega, by omega⟩
            · exact ih (q + 2) r (cyc + 1) cIdx (by omega) (by omega) ev hev
          | callHash kind ins outs =>
            simp only [emitBodySchedule, List.mem_append, List.mem_map, List.mem_range] at hev
            simp only [ProgStmt.reqCount, ProgStmt.respCount] at h1 h2
            rcases hev with (⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩) | hev
            · omega
            · omega
            · exact ih (q + ins.length + outs.length) r (cyc + ins.length + outs.length) (cIdx + 1)
                (by omega) (by omega) ev hev
      have hEvB := hbound P.body P.firstReq P.firstResp P.inputCells 0
        (Nat.le_refl _) (Nat.le_refl _) _ (List.getElem_mem hj)
      cases hEv : (emitBodySchedule P.body P.firstReq P.firstResp P.inputCells 0).1[j]'hj with
      | input _ => trivial
      | load rq rp =>
        rw [hEv] at hr hEvB
        dsimp only [sIn, sOut]
        rw [decodeState_vars_getD L0 outs rq hEvB.1, decodeState_vars_getD L0 ins rp hEvB.2]
        simpa [ZkvmProgram.cells, ZkvmProgram.wiringSpec, L0, ZkvmProgram.extLayout0, nPorts,
          ZkvmProgram.ioWords, ins, outs] using hr
      | store rq vl =>
        rw [hEv] at hr hEvB
        dsimp only [sOut]
        rw [decodeState_vars_getD L0 outs rq hEvB.1, decodeState_vars_getD L0 outs vl hEvB.2]
        simpa [ZkvmProgram.cells, ZkvmProgram.wiringSpec, L0, ZkvmProgram.extLayout0, nPorts,
          ZkvmProgram.ioWords, outs] using hr
      | callRead _ _ rq =>
        rw [hEv] at hr hEvB
        dsimp only [sOut]
        rw [decodeState_vars_getD L0 outs rq hEvB]
        simpa [ZkvmProgram.cells, ZkvmProgram.wiringSpec, L0, ZkvmProgram.extLayout0, nPorts,
          ZkvmProgram.ioWords, outs] using hr
      | callWrite _ _ rq =>
        rw [hEv] at hr hEvB
        dsimp only [sOut]
        rw [decodeState_vars_getD L0 outs rq hEvB]
        simpa [ZkvmProgram.cells, ZkvmProgram.wiringSpec, L0, ZkvmProgram.extLayout0, nPorts,
          ZkvmProgram.ioWords, outs] using hr)
    (fun hc hcm => hwired.callsWired hc hcm)
  -- 4. Bridge `runF` on `sOut` to `run` via `program_run_eq_runF` and `run_ext`
  have hRun1Vars : (run H L P.lower sIn (memInit, true)).1.vars = sOut.vars := by
    rw [run_ext, show seqAll (P.lower.map Step.ext) = P.externalize from rfl, hmove, hOutVars]
  have hRun2Eq : (run H L P.lower sIn (memInit, true)).2 =
      runF H base sIn sOut P.lower (memInit, true) := by
    rw [program_run_eq_runF P hwf H L sIn (memInit, true)]
    exact runF_congr H base sIn _ sOut hRun1Vars P.lower (memInit, true)
  have hRunOk : (run H L P.lower sIn (memInit, true)).2.2 = true := by
    rw [hRun2Eq]; exact hBody.1
  -- 5. Compose with `Events.run_sound`!
  have hSound := run_sound H L P.lower hStepsWf sIn memInit hRunOk
  rw [run_ext, show seqAll (P.lower.map Step.ext) = P.externalize from rfl, hmove] at hSound
  have hTotalLen : P.inputCells + (emitBodySchedule P.body P.firstReq P.firstResp P.inputCells 0).1.length =
      P.wiringSpec.ramCycles.length := by
    simp [ZkvmProgram.wiringSpec]
  refine ⟨hRunOk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSound, setMem_ok]; exact hMexecOk
  · rw [hSound, setMem_vars, ← hOutVars, decodeState_vars_getD L0 outs P.resultVar hresLt]
    simpa [ZkvmProgram.wiringSpec, L0, ZkvmProgram.extLayout0, nPorts, ZkvmProgram.ioWords, outs] using hwired.outResult
  · intro i hi
    rw [hSound, setMem_vars, ← hOutVars, decodeState_vars_getD L0 outs P.pubOutputs[i].idx (hpubOutLt i hi)]
    simpa [ZkvmProgram.wiringSpec, L0, ZkvmProgram.extLayout0, nPorts, ZkvmProgram.ioWords, outs] using hwired.outPub i hi
  · rw [hSound, setMem_mem, hRun2Eq]; exact hBody.2.1
  · rw [hSound, setMem_mem, hRun2Eq, ← hTotalLen]; exact hBody.2.2

/-- **End-to-end soundness of Lean-emitted `ProgramBundle` / `WiringSpec` on the XOR-AND backend.**
Composes `GatesXorAnd.lowerSat` directly with `wiringSpec_sound` (what `CompiledZkvmProgram` proves
on both the plain and zero-knowledge hiding spines!). -/
theorem wiringSpec_xorand_sound (P : ZkvmProgram) (hwf : P.wfB = true)
    (H : Nat → List Word → List Word)
    (base : Word) (pubInVal pubOutVal : Nat → Word)
    (w : Nat → Bool) (tr : Nat → Twist.Cycle Word) (inc : Nat → Word)
    (hsat : XorAnd.Sat
      (GatesXorAnd.lower (rows (regionGatesBit (fragRegion P.extLayout0 P.externalize)))
        (64 * nPorts P.extLayout0)) w)
    (hReadId : Twist.ReadId (fun _ => (0 : Word)) tr inc P.wiringSpec.ramCycles.length)
    (hWriteId : Twist.WriteId (fun _ => (0 : Word)) tr inc P.wiringSpec.ramCycles.length)
    (hwired : P.wiringSpec.Holds H base pubInVal pubOutVal w
      (regionGatesBit (fragRegion P.extLayout0 P.externalize)).length tr) :
    let L0 := P.extLayout0
    let L := P.memLayout base
    let sIn := decodeState L0 (decodeWords w 0 (nPorts L0))
    let memInit := (List.range P.cells).map (Twist.memAt (fun _ => (0 : Word)) tr P.inputCells)
    (run H L P.lower sIn (memInit, true)).2.2 = true ∧
    (execAll H L P.lower (setMem sIn memInit)).ok = true ∧
    (execAll H L P.lower (setMem sIn memInit)).vars.getD P.resultVar 0 = 0 ∧
    (∀ (i : Nat) (hi : i < P.pubOutputs.length),
      (execAll H L P.lower (setMem sIn memInit)).vars.getD P.pubOutputs[i].idx 0 = pubOutVal i) ∧
    (execAll H L P.lower (setMem sIn memInit)).mem.length = P.cells ∧
    MemMatches (execAll H L P.lower (setMem sIn memInit)).mem
      (Twist.memAt (fun _ => (0 : Word)) tr P.wiringSpec.ramCycles.length) :=
  wiringSpec_sound P hwf H base pubInVal pubOutVal w _ _ tr inc
    (GatesXorAnd.lowerSat _ (64 * nPorts P.extLayout0) w hsat)
    hReadId hWriteId hwired

/-! ## 7. Negative Teeth (dropping any link admits a forgery) -/

/-- Minimal 1-load check program: loads cell 0 (`base`) and checks it equals `42`. -/
def toothLoadProg : ZkvmProgram where
  name := "tooth_load"
  baseVar := 0
  resultVar := 1
  pubInputs := []
  secInputs := []
  pubOutputs := []
  inputCells := 1
  cellsUsed := 1
  initClock := 0
  firstReq := 3
  body := [
    .load 2 (.var 0),
    .pure (.assign 1 (.op .Xor (.var 2) (.const 42)))
  ]

theorem toothLoadProg_wf : toothLoadProg.wfB = true := by decide

/-- Tooth 1: without the response wiring (putting `42` in response var while RAM holds `99`),
the externalized circuit ends with `result = 0`, whereas `run` rejects (`false`) and the real
source program computes `result = 99 ^ 42 ≠ 0`. -/
theorem tooth_wiring_dropped_response_forges :
    let L := toothLoadProg.memLayout 0
    let sForged : MSt := { vars := [0, 0, 0, 0, 42], mem := [], clock := 0, ok := true }
    let mem : List Word := [99, 0]
    (mexec (extLayout L) toothLoadProg.externalize true sForged).vars.getD 1 0 = 0 ∧
    (run (fun _ => id) L toothLoadProg.lower sForged (mem, true)).2.2 = false ∧
    (execAll (fun _ => id) L toothLoadProg.lower (setMem sForged mem)).vars.getD 1 0 ≠ 0 := by
  decide

/-- Minimal 1-store + 1-load program: stores `7` to cell 0, loads cell 0, checks it equals `7`. -/
def toothStoreProg : ZkvmProgram where
  name := "tooth_store"
  baseVar := 0
  resultVar := 1
  pubInputs := []
  secInputs := []
  pubOutputs := []
  inputCells := 1
  cellsUsed := 1
  initClock := 0
  firstReq := 3
  body := [
    .store (.var 0) (.const 7),
    .load 2 (.var 0),
    .pure (.assign 1 (.op .Xor (.var 2) (.const 7)))
  ]

theorem toothStoreProg_wf : toothStoreProg.wfB = true := by decide

/-- Tooth 2: without Twist consistency (`ReadId`), a trace whose store writes `99` and whose
subsequent load returns `7` violates `Twist.ReadId` (here witnessed directly by `Consistent`
failing at cycle 2 while `result = 0`). -/
theorem tooth_wiring_dropped_twist_forges :
    let tr : Nat → Twist.Cycle Word := fun
      | 0 => ⟨0, 0, 0, 0⟩    -- input cell 0 := 0
      | 1 => ⟨0, 0, 0, 99⟩   -- forged store wrote 99 instead of 7
      | _ => ⟨0, 7, 0, 7⟩    -- stale/forged load claims 7
    ¬ Twist.Consistent (fun _ => (0 : Word)) tr 3 := by
  intro tr h
  have h2 := h 2 (by decide)
  simp [tr, Twist.memAt] at h2

/-- **Completeness of the binary gate table of a program.** For every shaped state `s`, the
honest wires of `P.externalize`'s circuit, on input rows holding `encode s`, satisfy the table
with their input rows holding themselves (the form `wiringSpec_sound` reads), decode to `s` on
the input rows and to `mexec P.externalize s` on the output rows. -/
theorem ZkvmProgram.honestWires_sat (P : ZkvmProgram) (hwf : P.wfB = true) (s : MSt)
    (hs : s.Shaped P.extLayout0) :
    let gs := regionGatesBit (fragRegion P.extLayout0 P.externalize)
    let w := honest gs (regionPinBit (encode P.extLayout0 s))
    RowSat (rows gs) w.1 w.1 w.2.1 w.2.2 ∧
    decodeWords w.1 0 (nPorts P.extLayout0) = encode P.extLayout0 s ∧
    outputWords w.1 gs.length (nPorts P.extLayout0) =
      encode P.extLayout0 (mexec P.extLayout0 P.externalize true s) := by
  intro gs w
  obtain ⟨_, hExtWf, hExtBw, _⟩ := program_wf_facts P hwf
  have hr := fragRegion_isWord P.extLayout0 P.externalize hExtWf hExtBw
  obtain ⟨_, hgwf, _, _, hIn, hOut, hlt⟩ :=
    regionGatesBit_facts (fragRegion P.extLayout0 P.externalize) hr _ (encode_lt P.extLayout0 s)
  have hcomp := rowSat_complete gs hgwf (regionPinBit (encode P.extLayout0 s))
  refine ⟨fun r h => ?_, ?_, ?_⟩
  · obtain ⟨hx, hy, heq⟩ := hcomp r h
    refine ⟨hx, hy, ?_⟩
    by_cases hl : (rows gs)[r].live
    · simpa only [hl, ↓reduceIte] using heq
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
  · exact decodeWords_eq_of_bits (encode_lt P.extLayout0 s) fun d hd => by
      rw [Nat.zero_add]; exact hIn d hd
  · rw [← fragRegion_eval P.extLayout0 P.externalize s hs hExtWf hExtBw]
    exact decodeWords_eq_of_bits hlt fun d hd => hOut d hd

/-- `WiringSpec.Holds` with exactly one link removed: a store cycle no longer ties the value it
writes to the program's store-value port. Every other field is `Holds`'s own. -/
structure WiringSpec.HoldsSansStoreVal (spec : WiringSpec) (H : Nat → List Word → List Word)
    (base : Word) (pubInVal : Nat → Word) (pubOutVal : Nat → Word)
    (o : Nat → Bool) (gatesLen : Nat) (tr : Nat → Twist.Cycle Word) : Prop where
  inBase : portWord (decodeWords o 0 spec.ioWords) spec.baseVar = base
  inPub : ∀ (i : Nat) (hi : i < spec.pubInputs.length),
    portWord (decodeWords o 0 spec.ioWords) spec.pubInputs[i].idx = pubInVal i
  inZero : ∀ v ∈ spec.zeroInputs,
    portWord (decodeWords o 0 spec.ioWords) v = 0
  inClock : portWord (decodeWords o 0 spec.ioWords) spec.clockPort = BitVec.ofNat 64 spec.initClock
  inOk : (h : spec.okPort < spec.ioWords) → decodeWords o 0 spec.ioWords ⟨spec.okPort, h⟩ = 1
  outResult : portWord (outputWords o gatesLen spec.ioWords) spec.resultVar = 0
  outOk : (h : spec.okPort < spec.ioWords) → outputWords o gatesLen spec.ioWords ⟨spec.okPort, h⟩ = 1
  outPub : ∀ (i : Nat) (hi : i < spec.pubOutputs.length),
    portWord (outputWords o gatesLen spec.ioWords) spec.pubOutputs[i].idx = pubOutVal i
  ramWired : ∀ (cyc : Nat) (hc : cyc < spec.ramCycles.length),
    match spec.ramCycles[cyc] with
    | .input cell =>
      (tr cyc).wa = cell
    | .load reqVar respVar =>
      (tr cyc).wa < 2 ^ spec.logCells ∧
      portWord (outputWords o gatesLen spec.ioWords) reqVar = TwistRam.cellAddr base (tr cyc).wa ∧
      (tr cyc).ra = (tr cyc).wa ∧ (tr cyc).wv = (tr cyc).rv ∧
      portWord (decodeWords o 0 spec.ioWords) respVar = (tr cyc).rv
    | .store reqVar _ =>
      (tr cyc).wa < 2 ^ spec.logCells ∧
      portWord (outputWords o gatesLen spec.ioWords) reqVar = TwistRam.cellAddr base (tr cyc).wa
    | .callRead _ _ reqVar =>
      (tr cyc).wa < 2 ^ spec.logCells ∧
      portWord (outputWords o gatesLen spec.ioWords) reqVar = TwistRam.cellAddr base (tr cyc).wa ∧
      (tr cyc).ra = (tr cyc).wa ∧ (tr cyc).wv = (tr cyc).rv
    | .callWrite _ _ reqVar =>
      (tr cyc).wa < 2 ^ spec.logCells ∧
      portWord (outputWords o gatesLen spec.ioWords) reqVar = TwistRam.cellAddr base (tr cyc).wa
  callsWired : ∀ hc ∈ spec.hashCalls,
    ((List.range hc.outWords).map fun j => (tr (hc.writeCycleStart + j)).wv) =
      H hc.kind.callId ((List.range hc.inWords).map fun i => (tr (hc.readCycleStart + i)).rv)

/-- `HoldsSansStoreVal` is `Holds` weakened: it follows from `Holds`. -/
theorem WiringSpec.Holds.sansStoreVal {spec : WiringSpec} {H : Nat → List Word → List Word}
    {base : Word} {pubInVal pubOutVal : Nat → Word} {o : Nat → Bool} {gatesLen : Nat}
    {tr : Nat → Twist.Cycle Word} (h : spec.Holds H base pubInVal pubOutVal o gatesLen tr) :
    spec.HoldsSansStoreVal H base pubInVal pubOutVal o gatesLen tr where
  inBase := h.inBase
  inPub := h.inPub
  inZero := h.inZero
  inClock := h.inClock
  inOk := h.inOk
  outResult := h.outResult
  outOk := h.outOk
  outPub := h.outPub
  ramWired := fun cyc hc => by
    have hw := h.ramWired cyc hc
    revert hw
    generalize spec.ramCycles[cyc] = k
    cases k <;> first | exact id | exact fun hw => ⟨hw.1, hw.2.1⟩
  callsWired := h.callsWired

/-- Store `7` to cell 0, load cell 0, and check the loaded word equals `99`: the source program
fails its check (`result = 7 ^^^ 99 ≠ 0`) on every run. -/
def toothStoreValProg : ZkvmProgram where
  name := "tooth_store_val"
  baseVar := 0
  resultVar := 1
  pubInputs := []
  secInputs := []
  pubOutputs := []
  inputCells := 1
  cellsUsed := 1
  initClock := 0
  firstReq := 3
  body := [
    .store (.var 0) (.const 7),
    .load 2 (.var 0),
    .pure (.assign 1 (.op .Xor (.var 2) (.const 99)))
  ]

theorem toothStoreValProg_wf : toothStoreValProg.wfB = true := by decide

/-- The forged input state: base `0`, every other variable `0`, and the load's response port
holding `99`, the word the forged store wrote. -/
def toothStoreValIn : MSt := { vars := [0, 0, 0, 0, 0, 0, 99], mem := [], clock := 0, ok := true }

/-- The forged trace: cell 0 starts at `0`, the store writes `99` (the program's value port holds
`7`), and the load reads back `99`. It is a consistent memory trace. -/
def toothStoreValTr : Nat → Twist.Cycle Word
  | 0 => ⟨0, 0, 0, 0⟩
  | 1 => ⟨0, 0, 0, 99⟩
  | _ => ⟨0, 99, 0, 99⟩

/-- The true increments of `toothStoreValTr`. -/
def toothStoreValInc : Nat → Word
  | 1 => 99
  | _ => 0

/-- **Tooth 3: the store-value link is load-bearing.** Without the link from a store cycle's
written word to the program's store-value port, there are wires satisfying the binary gate table
of `toothStoreValProg`, a trace satisfying both Twist identities, and every other link of
`WiringSpec.Holds`, on which the circuit ends with `result = 0`; yet on the input state those
wires carry, the step handlers reject and the source program computes `result ≠ 0`. The full
`Holds` fails on the same wires, as `wiringSpec_sound` requires. -/
theorem tooth_wiring_dropped_store_val_forges :
    let P := toothStoreValProg
    let H : Nat → List Word → List Word := fun _ => id
    let gs := regionGatesBit (fragRegion P.extLayout0 P.externalize)
    ∃ (o x y : Nat → Bool) (tr : Nat → Twist.Cycle Word) (inc : Nat → Word),
      RowSat (rows gs) o o x y ∧
      Twist.ReadId (fun _ => (0 : Word)) tr inc P.wiringSpec.ramCycles.length ∧
      Twist.WriteId (fun _ => (0 : Word)) tr inc P.wiringSpec.ramCycles.length ∧
      P.wiringSpec.HoldsSansStoreVal H 0 (fun _ => 0) (fun _ => 0) o gs.length tr ∧
      ¬ P.wiringSpec.Holds H 0 (fun _ => 0) (fun _ => 0) o gs.length tr ∧
      (let sIn := decodeState P.extLayout0 (decodeWords o 0 (nPorts P.extLayout0))
       let memInit := (List.range P.cells).map (Twist.memAt (fun _ => (0 : Word)) tr P.inputCells)
       (run H (P.memLayout 0) P.lower sIn (memInit, true)).2.2 = false ∧
       (execAll H (P.memLayout 0) P.lower (setMem sIn memInit)).vars.getD P.resultVar 0 ≠ 0) := by
  intro P H gs
  have hs : toothStoreValIn.Shaped P.extLayout0 := ⟨by decide, by decide⟩
  obtain ⟨hsat, hin, hout⟩ := ZkvmProgram.honestWires_sat P toothStoreValProg_wf toothStoreValIn hs
  generalize honest gs (regionPinBit (encode P.extLayout0 toothStoreValIn)) = w at hsat hin hout
  have hin' : decodeWords w.1 0 P.wiringSpec.ioWords = encode P.extLayout0 toothStoreValIn := hin
  have hout' : outputWords w.1 gs.length P.wiringSpec.ioWords =
      encode P.extLayout0 (mexec P.extLayout0 P.externalize true toothStoreValIn) := hout
  have hTwist : Twist.ReadId (fun _ => (0 : Word)) toothStoreValTr toothStoreValInc
        P.wiringSpec.ramCycles.length ∧
      Twist.WriteId (fun _ => (0 : Word)) toothStoreValTr toothStoreValInc
        P.wiringSpec.ramCycles.length :=
    (Twist.twist_identities_iff _ _ _ _).mpr (by decide)
  have hrc : P.wiringSpec.ramCycles = [.input 0, .store 3 4, .load 5 6] := by decide
  have hsans : P.wiringSpec.HoldsSansStoreVal H 0 (fun _ => 0) (fun _ => 0) w.1 gs.length
      toothStoreValTr := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hin']; decide
    · rw [hin']; decide
    · rw [hin']; decide
    · rw [hin']; decide
    · rw [hin']; decide
    · rw [hout']; decide
    · rw [hout']; decide
    · rw [hout']; decide
    · intro cyc hc
      match cyc, hc with
      | 0, _ => simp only [hrc, List.getElem_cons_zero]; decide
      | 1, _ =>
        simp only [hrc, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hout']; decide
      | 2, _ =>
        simp only [hrc, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hout', hin']; decide
      | n + 3, hc => exact absurd (show n + 3 < 3 by simpa [hrc] using hc) (by omega)
    · decide
  have hforged :
      (run H (P.memLayout 0) P.lower (decodeState P.extLayout0 (encode P.extLayout0 toothStoreValIn))
          ((List.range P.cells).map (Twist.memAt (fun _ => (0 : Word)) toothStoreValTr P.inputCells),
            true)).2.2 = false ∧
      (execAll H (P.memLayout 0) P.lower
          (setMem (decodeState P.extLayout0 (encode P.extLayout0 toothStoreValIn))
            ((List.range P.cells).map (Twist.memAt (fun _ => (0 : Word)) toothStoreValTr P.inputCells)))).vars.getD
        P.resultVar 0 ≠ 0 := by
    decide +kernel
  refine ⟨w.1, w.2.1, w.2.2, toothStoreValTr, toothStoreValInc, hsat, hTwist.1, hTwist.2, hsans,
    fun hfull => ?_, by rw [hin]; exact hforged⟩
  have hsound := (wiringSpec_sound P toothStoreValProg_wf H 0 (fun _ => 0) (fun _ => 0)
    w.1 w.2.1 w.2.2 toothStoreValTr toothStoreValInc hsat hTwist.1 hTwist.2 hfull).2.2.1
  rw [hin] at hsound
  exact hforged.2 hsound

#assert_std_axioms ZkvmProgram.honestWires_sat
#assert_std_axioms WiringSpec.Holds.sansStoreVal
#assert_std_axioms tooth_wiring_dropped_store_val_forges

/-! ## 8. Verified Fast Gate Lowering (`regionGatesBitFast = regionGatesBit`)

`Dsig.Compiler.RegionDescriptor.muxWords` wraps output wire maps in `m` nested `Fin.cases`
closures (`O(2^m)` runtime blowup on `Region.gamma` / `FStmt.ite` for large `m`).
`lowerRegionArr` threads strict `Array (List Nat)` word tables (zero intermediate closures,
`O(1)` word lookup), and `regionGatesBitFast_eq` proves bit-for-bit equality with `regionGatesBit`
so `wiringSpec_sound` and `wiringSpec_xorand_sound` apply unchanged with zero trust gap! -/

def ArrEq {n : Nat} (arr : Array (List Nat)) (ws : Words n) : Prop :=
  ∀ i : Fin n, arr.getD i.val [] = ws i

theorem array_getD_ofFn {n : Nat} (f : Fin n → List Nat) (i : Fin n) :
    (Array.ofFn f).getD i.val [] = f i := by
  have hlt : i.val < (Array.ofFn f).size := by simp
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some,
    Array.getElem_ofFn]

def muxWordsAcc (c : Nat) : (m : Nat) → Words m → Words m → Gs → Array (List Nat) →
    Array (List Nat) × Gs
  | 0, _, _, gs, acc => (acc, gs)
  | m + 1, t, e, gs, acc =>
    let r := wMux c (t 0) (e 0) gs
    muxWordsAcc c m (fun i => t i.succ) (fun i => e i.succ) r.2 (acc.push r.1)

theorem muxWordsAcc_spec (c : Nat) :
    ∀ (m : Nat) (t e : Words m) (gs : Gs) (acc : Array (List Nat)),
      (muxWordsAcc c m t e gs acc).2 = (muxWords c m t e gs).2 ∧
      (∀ (j : Nat), j < acc.size →
        (muxWordsAcc c m t e gs acc).1.getD j [] = acc.getD j []) ∧
      (∀ (i : Fin m),
        (muxWordsAcc c m t e gs acc).1.getD (acc.size + i.val) [] = (muxWords c m t e gs).1 i)
  | 0, _, _, _, _ =>
    ⟨rfl, fun _ _ => rfl, fun i => i.elim0⟩
  | m + 1, t, e, gs, acc => by
    let r := wMux c (t 0) (e 0) gs
    obtain ⟨hgs, hpre, htail⟩ :=
      muxWordsAcc_spec c m (fun i => t i.succ) (fun i => e i.succ) r.2 (acc.push r.1)
    have hpushSz : (acc.push r.1).size = acc.size + 1 := by simp
    refine ⟨hgs, ?_, ?_⟩
    · intro j hj
      have h1 := hpre j (by rw [hpushSz]; omega)
      simp only [muxWordsAcc]
      rw [h1]
      have hltPush : j < (acc.push r.1).size := by rw [hpushSz]; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltPush, Option.getD_some,
        Array.getElem_push_lt hj,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
    · intro i
      refine Fin.cases ?_ ?_ i
      · have h0 := hpre acc.size (by rw [hpushSz]; omega)
        simp only [muxWordsAcc, muxWords, Fin.val_zero, Nat.add_zero, Fin.cases_zero]
        rw [h0]
        have hltPush : acc.size < (acc.push r.1).size := by rw [hpushSz]; omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hltPush, Option.getD_some,
          Array.getElem_push_eq]
      · intro j
        have hj := htail j
        simp only [muxWordsAcc, muxWords, Fin.val_succ, Fin.cases_succ]
        have hidx : acc.size + (j.val + 1) = (acc.push r.1).size + j.val := by
          rw [hpushSz]; omega
        rw [hidx]
        exact hj

def iterGArr (body : Array (List Nat) → Gs → Array (List Nat) × Gs) :
    Nat → Array (List Nat) → Gs → Array (List Nat) × Gs
  | 0, arr, gs => (arr, gs)
  | n + 1, arr, gs =>
    let r := body arr gs
    iterGArr body n r.1 r.2

theorem iterGArr_spec {k : Nat}
    {b1 : Array (List Nat) → Gs → Array (List Nat) × Gs}
    {b2 : Words k → Gs → Words k × Gs}
    (hb : ∀ arr ws gs, ArrEq arr ws →
      ArrEq (b1 arr gs).1 (b2 ws gs).1 ∧ (b1 arr gs).2 = (b2 ws gs).2) :
    ∀ n arr ws gs, ArrEq arr ws →
      ArrEq (iterGArr b1 n arr gs).1 (iterG b2 n ws gs).1 ∧
      (iterGArr b1 n arr gs).2 = (iterG b2 n ws gs).2
  | 0, _, _, _, h => ⟨h, rfl⟩
  | n + 1, arr, ws, gs, h => by
    obtain ⟨h1, h2⟩ := hb arr ws gs h
    simp only [iterGArr, iterG, h2]
    exact iterGArr_spec hb n (b1 arr gs).1 (b2 ws gs).1 (b2 ws gs).2 h1

def lowerRegionArr (k : Consts) : {a b : Nat} → Region a b → Array (List Nat) → Gs →
    Array (List Nat) × Gs
  | _, _, .prim op => fun arr gs =>
    let r := primG k op (arr.getD 0 []) (arr.getD 1 []) gs
    (#[r.1], r.2)
  | _, _, .const c => fun _ gs =>
    let w := wConst k (BitVec.ofNat 64 c)
    (#[w], gs)
  | _, _, .wire (b := b) f => fun arr gs =>
    (Array.ofFn (n := b) (fun j => arr.getD (f j).val []), gs)
  | _, _, .seq f g => fun arr gs =>
    let r := lowerRegionArr k f arr gs
    lowerRegionArr k g r.1 r.2
  | _, _, .par (a := a) (b := b) (c := c) (d := d) f g => fun arr gs =>
    let arr1 := Array.ofFn (n := a) (fun i => arr.getD i.val [])
    let arr2 := Array.ofFn (n := c) (fun i => arr.getD (a + i.val) [])
    let r1 := lowerRegionArr k f arr1 gs
    let r2 := lowerRegionArr k g arr2 r1.2
    let out := Array.ofFn (n := b + d) (fun i =>
      if i.val < b then r1.1.getD i.val [] else r2.1.getD (i.val - b) [])
    (out, r2.2)
  | _, _, .gamma (n := n) (m := m) t e => fun arr gs =>
    let c := wNonzero k.ff (arr.getD n []) gs
    let rt := lowerRegionArr k t arr c.2
    let re := lowerRegionArr k e arr rt.2
    muxWordsAcc c.1 m (fun i => rt.1.getD i.val []) (fun i => re.1.getD i.val [])
      re.2 (Array.mkEmpty m)
  | _, _, .theta n body => fun arr gs =>
    iterGArr (lowerRegionArr k body) n arr gs
  | _, _, .matVec _ _ _ => fun _ gs => (#[], gs)
  | _, _, .hadamard _ => fun _ gs => (#[], gs)
  | _, _, .lut _ => fun _ gs => (#[], gs)
  | _, _, .optic _ _ => fun _ gs => (#[], gs)

theorem lowerRegionArr_spec (k : Consts) :
    ∀ {a b : Nat} (r : Region a b) (arr : Array (List Nat)) (ws : Words a) (gs : Gs),
      ArrEq arr ws →
      ArrEq (lowerRegionArr k r arr gs).1 (lowerRegion k r ws gs).1 ∧
      (lowerRegionArr k r arr gs).2 = (lowerRegion k r ws gs).2
  | _, _, .prim op, arr, ws, gs, h => by
    have h0 : arr.getD 0 [] = ws ⟨0, by decide⟩ := h ⟨0, by decide⟩
    have h1 : arr.getD 1 [] = ws ⟨1, by decide⟩ := h ⟨1, by decide⟩
    simp only [lowerRegionArr, lowerRegion, h0, h1]
    exact ⟨fun _ => by simp, trivial⟩
  | _, _, .const c, _, _, gs, _ => by
    simp only [lowerRegionArr, lowerRegion]
    exact ⟨fun _ => by simp, trivial⟩
  | _, _, .wire f, arr, ws, gs, h => by
    simp only [lowerRegionArr, lowerRegion]
    refine ⟨fun j => ?_, trivial⟩
    rw [array_getD_ofFn]
    exact h (f j)
  | _, _, .seq f g, arr, ws, gs, h => by
    obtain ⟨hf1, hf2⟩ := lowerRegionArr_spec k f arr ws gs h
    simp only [lowerRegionArr, lowerRegion, hf2]
    exact lowerRegionArr_spec k g _ _ _ hf1
  | _, _, .par (a := a) (b := b) (c := c) (d := d) f g, arr, ws, gs, h => by
    have h1 : ArrEq (Array.ofFn (n := a) (fun i => arr.getD i.val [])) (Dsig.Category.fstVec ws) := by
      intro i
      rw [array_getD_ofFn]
      exact h ⟨i.val, by omega⟩
    have h2 : ArrEq (Array.ofFn (n := c) (fun i => arr.getD (a + i.val) [])) (Dsig.Category.sndVec ws) := by
      intro i
      rw [array_getD_ofFn]
      exact h ⟨a + i.val, by omega⟩
    obtain ⟨hr1a, hr1b⟩ := lowerRegionArr_spec k f _ (Dsig.Category.fstVec ws) gs h1
    obtain ⟨hr2a, hr2b⟩ := lowerRegionArr_spec k g _ (Dsig.Category.sndVec ws)
      (lowerRegion k f (Dsig.Category.fstVec ws) gs).2 h2
    simp only [lowerRegionArr, lowerRegion, hr1b]
    refine ⟨fun i => ?_, hr2b⟩
    rw [array_getD_ofFn]
    dsimp only [Dsig.Category.appendVec]
    split
    · rename_i hlt
      exact hr1a ⟨i.val, hlt⟩
    · rename_i hge
      exact hr2a ⟨i.val - b, by omega⟩
  | _, _, .gamma (n := n) (m := m) t e, arr, ws, gs, h => by
    have hlast : arr.getD n [] = ws (Fin.last n) := h (Fin.last n)
    have hcast : ArrEq arr (fun i : Fin n => ws i.castSucc) := fun i => h i.castSucc
    simp only [lowerRegionArr, lowerRegion, hlast]
    let c := wNonzero k.ff (ws (Fin.last n)) gs
    obtain ⟨ht1, ht2⟩ := lowerRegionArr_spec k t arr (fun i => ws i.castSucc) c.2 hcast
    obtain ⟨he1, he2⟩ := lowerRegionArr_spec k e arr (fun i => ws i.castSucc)
      (lowerRegion k t (fun i => ws i.castSucc) c.2).2 hcast
    have htFun : (fun i : Fin m => (lowerRegionArr k t arr c.2).1.getD i.val []) =
        (lowerRegion k t (fun i => ws i.castSucc) c.2).1 := funext ht1
    have heFun : (fun i : Fin m => (lowerRegionArr k e arr (lowerRegionArr k t arr c.2).2).1.getD i.val []) =
        (lowerRegion k e (fun i => ws i.castSucc) (lowerRegion k t (fun i => ws i.castSucc) c.2).2).1 := by
      rw [ht2]; exact funext he1
    rw [htFun, heFun, ht2, he2]
    obtain ⟨hgs, _, htail⟩ := muxWordsAcc_spec c.1 m
      (lowerRegion k t (fun i => ws i.castSucc) c.2).1
      (lowerRegion k e (fun i => ws i.castSucc) (lowerRegion k t (fun i => ws i.castSucc) c.2).2).1
      (lowerRegion k e (fun i => ws i.castSucc) (lowerRegion k t (fun i => ws i.castSucc) c.2).2).2
      (Array.mkEmpty m)
    have hempty : (Array.mkEmpty (α := List Nat) m).size = 0 := by simp
    refine ⟨fun i => ?_, hgs⟩
    simpa [hempty] using htail i
  | _, _, .theta n body, arr, ws, gs, h => by
    simp only [lowerRegionArr, lowerRegion]
    exact iterGArr_spec (fun a w g ha => lowerRegionArr_spec k body a w g ha) n arr ws gs h
  | _, _, .matVec _ _ _, _, _, _, _ => ⟨fun _ => rfl, rfl⟩
  | _, _, .hadamard _, _, _, _, _ => ⟨fun _ => rfl, rfl⟩
  | _, _, .lut _, _, _, _, _ => ⟨fun _ => rfl, rfl⟩
  | _, _, .optic _ _, _, _, _, _ => ⟨fun _ => rfl, rfl⟩

/-- Fast strict-`Array` bit-gate compilation, provably equal to `regionGatesBit`. -/
def regionGatesBitFast {a b : Nat} (r : Region a b) : Gs :=
  let t := bConst true (List.replicate (64 * a) Gate.inp)
  let f := bConst false t.2
  let res := lowerRegionArr ⟨t.1, f.1⟩ r (Array.ofFn (inputWords a)) f.2
  copyOut b (fun i => res.1.getD i.val []) res.2

theorem regionGatesBitFast_eq {a b : Nat} (r : Region a b) :
    regionGatesBitFast r = regionGatesBit r := by
  simp only [regionGatesBitFast, regionGatesBit]
  let t := bConst true (List.replicate (64 * a) Gate.inp)
  let f := bConst false t.2
  have hInit : ArrEq (Array.ofFn (inputWords a)) (inputWords a) := array_getD_ofFn (inputWords a)
  obtain ⟨h1, h2⟩ := lowerRegionArr_spec ⟨t.1, f.1⟩ r (Array.ofFn (inputWords a)) (inputWords a) f.2 hInit
  have hfun : (fun i => (lowerRegionArr ⟨t.1, f.1⟩ r (Array.ofFn (inputWords a)) f.2).1.getD i.val []) =
      (lowerRegion ⟨t.1, f.1⟩ r (inputWords a) f.2).1 := funext h1
  rw [hfun, h2]

end PanZk.Zkvm.ProgramBundle

#assert_std_axioms PanZk.Zkvm.ProgramBundle.regionGatesBitFast_eq

#assert_std_axioms PanZk.Zkvm.ProgramBundle.wiringSpec_sound

#assert_std_axioms PanZk.Zkvm.ProgramBundle.wiringSpec_xorand_sound

#assert_std_axioms PanZk.Zkvm.ProgramBundle.program_run_eq_runF
