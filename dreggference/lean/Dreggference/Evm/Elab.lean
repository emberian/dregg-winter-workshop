-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Dsl

/-!
# Lean 4 Metaprogramming DSL & Disjoint Scratch Allocator (`Dreggference.Evm.Elab`)

Provides a typed, structured Lean 4 `syntax` / `macro_rules` front-end elaborating directly into
the `Jaune`-verified `EvmStmt` / `EvmFn` IR (`Dreggference.Evm.Dsl`), eliminating two whole
classes of raw-assembly authoring bugs at compile time:

1. **Named Local Variable Allocation (`let_var`, `let_abi_*`):**
   Entrypoint blocks allocate sequentially from caller slots `1..31` and subroutines allocate
   from subroutine-private slots `36..46`, making accidental register aliasing between locals
   or between callers and callees structurally unrepresentable.
2. **Lexical Disjoint Scratch-Memory Region Allocation (`keccak_pack[ ... ]`):**
   Every `keccak_pack[ ... ]` reserves a word-aligned frame `[base, base + keccakFrameSize totalLen)`
   inside the `0x0600..0x0c00` Keccak scratch arena (including a 32-byte `MSTORE` overhang guard!)
   and advances `scratchCursor` *before* elaborating any nested field expression, restoring the
   cursor on exit. Non-nested `keccak_pack` uses `0x0600` (zero runtime overhead), while nested
   `keccak_pack`s automatically receive provably disjoint scratch regions—eliminating the
   `0x0600` scratch-clobber bug class (`keccakPackM_nested_disjoint`).
-/

namespace Dreggference.Evm.Elab

set_option autoImplicit false

open Dreggference.Evm
open Dreggference.Evm.EvmDsl

/-! ## 1. Scratch Memory Arena & Disjointness Guarantees -/

/-- Base address of the Keccak packed-encoding scratch arena (`0x0600 .. 0x0bff`). -/
def scratchArenaBase : Nat := 0x0600

/-- Exclusive ceiling of the Keccak packed-encoding scratch arena (`1,536` bytes total). -/
def scratchArenaLimit : Nat := 0x0c00

/-- A contiguous byte interval `[base, base + size)` inside EVM linear scratch memory. -/
structure ScratchRegion where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- Two scratch regions are disjoint if one ends at or before the other begins. -/
def ScratchRegion.disjoint (a b : ScratchRegion) : Prop :=
  a.base + a.size ≤ b.base ∨ b.base + b.size ≤ a.base

theorem ScratchRegion.disjoint_symm {a b : ScratchRegion} (h : a.disjoint b) : b.disjoint a :=
  h.elim Or.inr Or.inl

/-- 32-byte aligned reservation covering `totalLen` packed bytes plus any 32-byte `MSTORE`
    overhang at the final unaligned write offset (`off ≤ totalLen → off + 32 ≤ keccakFrameSize`). -/
def keccakFrameSize (totalLen : Nat) : Nat :=
  ((totalLen + 31) / 32 + 1) * 32

theorem keccakFrameSize_pos (totalLen : Nat) : 32 ≤ keccakFrameSize totalLen := by
  unfold keccakFrameSize; omega

/-- Every 32-byte `MSTORE` placed at offset `off ≤ totalLen` inside a `keccak_pack` stays strictly
    within `[0, keccakFrameSize totalLen)`, so trailing `MSTORE` bytes never bleed into nested frames. -/
theorem mstore_overhang_within_frameSize {off totalLen : Nat} (hOff : off ≤ totalLen) :
    off + 32 ≤ keccakFrameSize totalLen := by
  unfold keccakFrameSize; omega

/-! ## 2. Typed Local Variables & Monadic Builder State -/

/-- Typed handle for a named 32-byte scratch-memory local variable (`0x0000..0x05ff`). -/
structure EvmVar where
  slot : Nat
  name : String
  deriving DecidableEq, Repr

/-- Compile-time allocator state for structured `evm_block` / `evm_subroutine` elaboration.
    Enforces hard bounds `nextVar ≤ varLimit` (`31` for entrypoints, `46` for subroutines) and
    `scratchPeak ≤ scratchArenaLimit` (`0x0c00`) via `overflowErr` (`W5_08 #2`). -/
structure EvmBuildState where
  nextVar       : Nat := 1
  varLimit      : Nat := 32
  scratchCursor : Nat := scratchArenaBase
  scratchPeak   : Nat := scratchArenaBase
  allocLog      : List ScratchRegion := []
  stmts         : List EvmStmt := []
  overflowErr   : Option String := none
  deriving Repr

/-- Initial builder state for a top-level contract entrypoint (`vars 1..31`, scratch `0x0600+`). -/
def EvmBuildState.entrypoint : EvmBuildState :=
  { nextVar := 1, varLimit := 32, scratchCursor := scratchArenaBase, scratchPeak := scratchArenaBase }

/-- Initial builder state for an internal `0 -> 0` subroutine (`vars 36..46`, protecting caller
    slots `1..31`, arg slots `32..35`, and return slot `47`). -/
def EvmBuildState.subroutine : EvmBuildState :=
  { nextVar := 36, varLimit := 47, scratchCursor := scratchArenaBase, scratchPeak := scratchArenaBase }

abbrev EvmBuildM := StateM EvmBuildState
abbrev EvmExprM := EvmBuildM EvmStmt

instance : Coe EvmVar EvmStmt where
  coe v := getVar v.slot

instance : Coe EvmVar EvmExprM where
  coe v := pure (getVar v.slot)

instance : Coe EvmStmt EvmExprM where
  coe e := pure e

/-- Append a raw `EvmStmt` into the current builder block. -/
def emitM (s : EvmStmt) : EvmBuildM Unit :=
  modify fun st => { st with stmts := st.stmts ++ [s] }

/-- Allocate a fresh named local variable slot, enforcing `nextVar < varLimit` (`W5_08 #2`).
    Any allocation reaching `varLimit` records a compile-time `overflowErr` rejected by BOTH
    `runEntrypointChecked`/`runSubroutineChecked` AND `EvmProg.compile`. -/
def allocVarM (name : String) : EvmBuildM EvmVar := do
  let st ← get
  let v : EvmVar := { slot := st.nextVar, name := name }
  let err' := st.overflowErr.orElse fun _ =>
    if st.nextVar < st.varLimit then none
    else some s!"EvmBuildM local variable limit exceeded allocating '{name}' at slot {st.nextVar} >= {st.varLimit}"
  set { st with nextVar := st.nextVar + 1, overflowErr := err' }
  return v

/-- Allocate a fresh named local variable and initialize it with an elaborated expression. -/
def letVarM (name : String) (exprM : EvmExprM) : EvmBuildM EvmVar := do
  let e ← exprM
  let v ← allocVarM name
  emitM (setVar v.slot e)
  return v

/-- Assign an elaborated expression to an existing `EvmVar`. -/
def assignVarM (v : EvmVar) (exprM : EvmExprM) : EvmBuildM Unit := do
  let e ← exprM
  emitM (setVar v.slot e)

/-- Allocate a fresh named local variable and decode a checked ABI unsigned integer (`bits` wide)
    from calldata byte offset `offM`. -/
def letAbiUintM (name : String) (bits : Nat) (offM : EvmExprM) : EvmBuildM EvmVar := do
  let off ← offM
  let v ← allocVarM name
  emitM (decodeAbiUintToVar bits off v.slot)
  return v

/-- Allocate a fresh named local variable and decode a checked left-aligned `bytesK` (`byteLen` B)
    from calldata byte offset `offM`. -/
def letAbiFixedBytesM (name : String) (byteLen : Nat) (offM : EvmExprM) : EvmBuildM EvmVar := do
  let off ← offM
  let v ← allocVarM name
  emitM (decodeAbiFixedBytesToVar byteLen off v.slot)
  return v

/-- Elaborate a child statement block sharing the current `nextVar` and `scratchCursor` high-water
    marks (so locals allocated in a branch never alias outer locals or collide in scratch). -/
def buildSubBlockM (m : EvmBuildM Unit) : EvmBuildM EvmStmt := do
  let st ← get
  let ((), st') := m.run { st with stmts := [] }
  set { st' with stmts := st.stmts }
  return seqList st'.stmts

/-- Sentinel uncompilable statement emitted by `runEntrypoint`/`runSubroutine` when checked
    local-variable or scratch-arena limits are exceeded (`EvmProg.compile` unconditionally rejects
    disallowed opcode `0xfe`, making silent aliasing/overflow impossible to compile!). -/
def allocatorOverflowSentinel : EvmStmt :=
  .prim (.coreOp 0xfe)

/-- Checked finalizer predicate: true iff zero allocator errors occurred, `nextVar ≤ varLimit`,
    and `scratchPeak ≤ scratchArenaLimit`. -/
def EvmBuildState.withinLimits (st : EvmBuildState) : Bool :=
  st.overflowErr.isNone && decide (st.nextVar ≤ st.varLimit) && decide (st.scratchPeak ≤ scratchArenaLimit)

/-- Checked top-level entrypoint runner returning `.error` if local-variable or scratch-arena
    hard limits (`vars 1..31`, `scratch < 0x0c00`) were exceeded (`W5_08 #2`). -/
def runEntrypointChecked (m : EvmBuildM Unit) : Except String EvmStmt :=
  let st := (m.run EvmBuildState.entrypoint).2
  match st.overflowErr with
  | some err => .error err
  | none =>
      if 32 < st.nextVar || st.varLimit < st.nextVar then
        .error s!"entrypoint local limit exceeded: {st.nextVar} > {st.varLimit}"
      else if scratchArenaLimit < st.scratchPeak then
        .error s!"entrypoint scratch arena limit exceeded: {st.scratchPeak} > {scratchArenaLimit}"
      else
        .ok (seqList st.stmts)

/-- Checked subroutine runner returning `.error` if local-variable or scratch-arena hard limits
    (`vars 36..46`, `scratch < 0x0c00`) were exceeded (`W5_08 #2`). -/
def runSubroutineChecked (name : String) (m : EvmBuildM Unit) : Except String EvmFn :=
  let st := (m.run EvmBuildState.subroutine).2
  match st.overflowErr with
  | some err => .error err
  | none =>
      if 47 < st.nextVar || st.varLimit < st.nextVar then
        .error s!"subroutine '{name}' local limit exceeded: {st.nextVar} > {st.varLimit}"
      else if scratchArenaLimit < st.scratchPeak then
        .error s!"subroutine '{name}' scratch arena limit exceeded: {st.scratchPeak} > {scratchArenaLimit}"
      else
        .ok { name := name, body := seqList st.stmts }

/-- Run a top-level entrypoint `EvmBuildM` block into a single `EvmStmt`. Fails closed to
    `allocatorOverflowSentinel` (rejected by `EvmProg.compile`) if any hard limit is exceeded. -/
def runEntrypoint (m : EvmBuildM Unit) : EvmStmt :=
  let st := (m.run EvmBuildState.entrypoint).2
  if st.withinLimits then seqList st.stmts else allocatorOverflowSentinel

/-- Run a subroutine `EvmBuildM` block into a verified `EvmFn` (vars `36..46`). Fails closed to
    `allocatorOverflowSentinel` (rejected by `EvmProg.compile`) if any hard limit is exceeded. -/
def runSubroutine (name : String) (m : EvmBuildM Unit) : EvmFn :=
  let st := (m.run EvmBuildState.subroutine).2
  { name := name, body := if st.withinLimits then seqList st.stmts else allocatorOverflowSentinel }

/-- Run a standalone expression builder starting from scratch base `0x0600`. -/
def runExpr (m : EvmExprM) : EvmStmt :=
  let (e, st) := m.run EvmBuildState.entrypoint
  if st.withinLimits then e else allocatorOverflowSentinel

/-- Inspect all scratch regions allocated while elaborating `m` (for static non-overlap checks). -/
def traceScratchAllocs {α : Type} (m : EvmBuildM α)
    (init : EvmBuildState := EvmBuildState.entrypoint) : List ScratchRegion :=
  (m.run init).2.allocLog

/-! ## 3. Automatic Disjoint `keccakPackM` Allocator & Soundness Proofs -/

/-- Monadic `abi.encodePacked` field descriptor whose expressions participate in lexical disjoint
    scratch allocation (enabling arbitrarily nested `keccak_pack[...]` with zero clobber!). -/
inductive PackedFieldM where
  | ascii (tag : String)
  | b32   (e : EvmExprM)
  | b24   (e : EvmExprM)
  | b16   (e : EvmExprM)
  | addr  (e : EvmExprM)
  | u128  (e : EvmExprM)
  | u64   (e : EvmExprM)
  | u32   (e : EvmExprM)

def PackedFieldM.byteLen : PackedFieldM → Nat
  | .ascii tag => (asciiBytes tag).length
  | .b32 _     => 32
  | .b24 _     => 24
  | .b16 _     => 16
  | .addr _    => 20
  | .u128 _    => 16
  | .u64 _     => 8
  | .u32 _     => 4

def packedFieldsMByteLen (fields : List PackedFieldM) : Nat :=
  fields.foldl (fun acc f => acc + f.byteLen) 0

/-- Elaborate a single `PackedFieldM` into a pure `PackedField` using the bumped `scratchCursor`. -/
def PackedFieldM.elab : PackedFieldM → EvmBuildM PackedField
  | .ascii tag => pure (.ascii tag)
  | .b32 m     => return .b32 (← m)
  | .b24 m     => return .b24 (← m)
  | .b16 m     => return .b16 (← m)
  | .addr m    => return .addr (← m)
  | .u128 m    => return .u128 (← m)
  | .u64 m     => return .u64 (← m)
  | .u32 m     => return .u32 (← m)

/-- Elaborate a list of `PackedFieldM`s in order. -/
def elabPackedFieldsM : List PackedFieldM → EvmBuildM (List PackedField)
  | [] => pure []
  | f :: fs => do
    let f' ← f.elab
    let fs' ← elabPackedFieldsM fs
    return f' :: fs'

/-- **Disjoint Scratch-Frame Packed Keccak Builder (`keccakPackM`):**
    1. Reserves `[base, base + keccakFrameSize totalLen)` at the current `scratchCursor`;
    2. Advances `scratchCursor := base + frameSize` BEFORE elaborating any field expression,
       so any nested `keccakPackM` allocates strictly at or above `base + frameSize`;
    3. Emits `eKeccakPackedAt base fields'` and restores `scratchCursor := base` on exit. -/
def keccakPackM (fields : List PackedFieldM) : EvmExprM := do
  let st0 ← get
  let base := st0.scratchCursor
  let totalLen := packedFieldsMByteLen fields
  let frameSize := keccakFrameSize totalLen
  let region : ScratchRegion := { base := base, size := frameSize }
  let bumped := base + frameSize
  let err' := st0.overflowErr.orElse fun _ =>
    if bumped ≤ scratchArenaLimit then none
    else some s!"EvmBuildM scratch arena overflow: [{base}, {bumped}) exceeds 0x0c00"
  set { st0 with
    scratchCursor := bumped
    scratchPeak := Nat.max st0.scratchPeak bumped
    allocLog := st0.allocLog ++ [region]
    overflowErr := err' }
  let elabFields ← elabPackedFieldsM fields
  let st1 ← get
  set { st1 with scratchCursor := base }
  return eKeccakPackedAt base elabFields

/-! ### Mechanized Allocator Invariants -/

/-- Sequential `allocVarM` calls always produce strictly distinct variable slots. -/
theorem allocVarM_distinct (n₁ n₂ : String) (st : EvmBuildState) :
    let (v₁, st₁) := (allocVarM n₁).run st
    let (v₂, _)   := (allocVarM n₂).run st₁
    v₁.slot ≠ v₂.slot ∧ v₂.slot = v₁.slot + 1 := by
  dsimp only [allocVarM, get, MonadState.get, getThe, MonadStateOf.get,
    set, MonadStateOf.set, pure, Pure.pure, bind, Bind.bind, StateT.run, StateT.get,
    StateT.set, StateT.pure, StateT.bind]
  omega

/-- Entrypoint variable allocation starts at slot `1` (never clobbering selector slot `0`) and
    subroutine allocation starts at slot `36` (never clobbering caller slots `1..31` or args `32..35`). -/
theorem entrypoint_subroutine_var_disjoint :
    EvmBuildState.entrypoint.varLimit ≤ 32 ∧
    36 ≤ EvmBuildState.subroutine.nextVar ∧
    EvmBuildState.subroutine.varLimit ≤ 47 := by
  decide

/-- Predicate stating that every `ScratchRegion` newly appended to `allocLog` by an `EvmBuildM`
    action starts at or above `st.scratchCursor` (monotonic scratch-arena discipline). -/
def ScratchCursorRespected {α : Type} (m : EvmBuildM α) : Prop :=
  ∀ st : EvmBuildState,
    let st' := (m.run st).2
    st'.scratchCursor = st.scratchCursor ∧
    ∃ extra : List ScratchRegion,
      st'.allocLog = st.allocLog ++ extra ∧
      ∀ r ∈ extra, st.scratchCursor ≤ r.base

theorem pure_scratchRespected {α : Type} (x : α) : ScratchCursorRespected (pure x : EvmBuildM α) := by
  intro st; exact ⟨rfl, [], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩

theorem emitM_scratchRespected (s : EvmStmt) : ScratchCursorRespected (emitM s) := by
  intro st; exact ⟨rfl, [], (List.append_nil _).symm, fun _ h => absurd h List.not_mem_nil⟩

theorem bind_scratchRespected {α β : Type} {m : EvmBuildM α} {k : α → EvmBuildM β}
    (hm : ScratchCursorRespected m) (hk : ∀ a, ScratchCursorRespected (k a)) :
    ScratchCursorRespected (m >>= k) := by
  intro st
  obtain ⟨hCur1, ext1, hLog1, hGe1⟩ := hm st
  have hRunBind : ((m >>= k).run st) = ((k (m.run st).1).run (m.run st).2) := rfl
  rw [hRunBind]
  obtain ⟨hCur2, ext2, hLog2, hGe2⟩ := hk (m.run st).1 (m.run st).2
  refine ⟨hCur2.trans hCur1, ext1 ++ ext2, ?_, ?_⟩
  · rw [hLog2, hLog1, List.append_assoc]
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact hGe1 r h1
    · rw [← hCur1]; exact hGe2 r h2

/-- Helper: every `PackedFieldM` whose inner expression respects `ScratchCursorRespected`
    yields a `PackedFieldM.elab` that respects `ScratchCursorRespected`. -/
def PackedFieldM.Respected : PackedFieldM → Prop
  | .ascii _ => True
  | .b32 m | .b24 m | .b16 m | .addr m | .u128 m | .u64 m | .u32 m => ScratchCursorRespected m

theorem elabPackedFieldsM_scratchRespected (fields : List PackedFieldM)
    (hAll : ∀ f ∈ fields, f.Respected) :
    ScratchCursorRespected (elabPackedFieldsM fields) := by
  induction fields with
  | nil => exact pure_scratchRespected []
  | cons f fs ih =>
    have hf : ScratchCursorRespected f.elab := by
      have hR := hAll f (List.mem_cons_self)
      cases f with
      | ascii _ => exact pure_scratchRespected _
      | b32 m => exact bind_scratchRespected hR (fun _ => pure_scratchRespected _)
      | b24 m => exact bind_scratchRespected hR (fun _ => pure_scratchRespected _)
      | b16 m => exact bind_scratchRespected hR (fun _ => pure_scratchRespected _)
      | addr m => exact bind_scratchRespected hR (fun _ => pure_scratchRespected _)
      | u128 m => exact bind_scratchRespected hR (fun _ => pure_scratchRespected _)
      | u64 m => exact bind_scratchRespected hR (fun _ => pure_scratchRespected _)
      | u32 m => exact bind_scratchRespected hR (fun _ => pure_scratchRespected _)
    have hfs : ScratchCursorRespected (elabPackedFieldsM fs) :=
      ih (fun g hg => hAll g (List.mem_cons_of_mem f hg))
    exact bind_scratchRespected hf (fun _ => bind_scratchRespected hfs (fun _ => pure_scratchRespected _))

/-- **Theorem (`keccakPackM_nested_disjoint`):**
    1. `keccakPackM fields` itself satisfies `ScratchCursorRespected` (composing to arbitrary depth);
    2. The outer frame `rOuter = ⟨st.scratchCursor, keccakFrameSize (packedFieldsMByteLen fields)⟩`
       and **every** inner scratch frame `rInner` allocated while elaborating any field of `fields`
       are **provably disjoint** (`rOuter.disjoint rInner`, specifically `rOuter.base + rOuter.size ≤ rInner.base`)!
    This makes the `0x0600` nested-Keccak scratch-clobber bug class structurally impossible. -/
theorem keccakPackM_nested_disjoint (fields : List PackedFieldM)
    (hAll : ∀ f ∈ fields, f.Respected) :
    ScratchCursorRespected (keccakPackM fields) ∧
    ∀ st : EvmBuildState,
      let rOuter : ScratchRegion :=
        { base := st.scratchCursor, size := keccakFrameSize (packedFieldsMByteLen fields) }
      ∃ innerAllocs : List ScratchRegion,
        ((keccakPackM fields).run st).2.allocLog = st.allocLog ++ [rOuter] ++ innerAllocs ∧
        ∀ rInner ∈ innerAllocs, rOuter.disjoint rInner := by
  have hElab := elabPackedFieldsM_scratchRespected fields hAll
  constructor
  · intro st
    let rOuter : ScratchRegion :=
      { base := st.scratchCursor, size := keccakFrameSize (packedFieldsMByteLen fields) }
    let bumped := st.scratchCursor + rOuter.size
    let err' := st.overflowErr.orElse fun _ =>
      if bumped ≤ scratchArenaLimit then none
      else some s!"EvmBuildM scratch arena overflow: [{st.scratchCursor}, {bumped}) exceeds 0x0c00"
    let stMid : EvmBuildState :=
      { st with
        scratchCursor := bumped
        scratchPeak := Nat.max st.scratchPeak bumped
        allocLog := st.allocLog ++ [rOuter]
        overflowErr := err' }
    obtain ⟨_, ext, hLog, hGe⟩ := hElab stMid
    have hRunEq : ((keccakPackM fields).run st).2 =
        { ((elabPackedFieldsM fields).run stMid).2 with scratchCursor := st.scratchCursor } := by
      unfold keccakPackM
      simp only [StateT.run, bind, Bind.bind, StateT.bind, get, MonadState.get,
        getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, pure, Pure.pure,
        StateT.pure]
      rfl
    rw [hRunEq]
    refine ⟨rfl, rOuter :: ext, ?_, ?_⟩
    · simp only [hLog, stMid, List.append_assoc, List.cons_append, List.nil_append]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hIn
      · exact Nat.le_refl _
      · have h1 := hGe r hIn
        dsimp only [stMid, bumped] at h1
        omega
  · intro st
    let rOuter : ScratchRegion :=
      { base := st.scratchCursor, size := keccakFrameSize (packedFieldsMByteLen fields) }
    let bumped := st.scratchCursor + rOuter.size
    let err' := st.overflowErr.orElse fun _ =>
      if bumped ≤ scratchArenaLimit then none
      else some s!"EvmBuildM scratch arena overflow: [{st.scratchCursor}, {bumped}) exceeds 0x0c00"
    let stMid : EvmBuildState :=
      { st with
        scratchCursor := bumped
        scratchPeak := Nat.max st.scratchPeak bumped
        allocLog := st.allocLog ++ [rOuter]
        overflowErr := err' }
    obtain ⟨_, ext, hLog, hGe⟩ := hElab stMid
    have hRunEq : ((keccakPackM fields).run st).2 =
        { ((elabPackedFieldsM fields).run stMid).2 with scratchCursor := st.scratchCursor } := by
      unfold keccakPackM
      simp only [StateT.run, bind, Bind.bind, StateT.bind, get, MonadState.get,
        getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, pure, Pure.pure,
        StateT.pure]
      rfl
    rw [hRunEq]
    refine ⟨ext, hLog, fun rInner hr => Or.inl (hGe rInner hr)⟩

/-! ## 4. Monadic Statement & Expression Combinators -/

def requireM (condM : EvmExprM) (errSig : String) : EvmBuildM Unit := do
  emitM (require (← condM) errSig)

def requireRevert2M (condM : EvmExprM) (errSig : String) (a0M a1M : EvmExprM) : EvmBuildM Unit := do
  let c ← condM
  let a0 ← a0M
  let a1 ← a1M
  emitM (unlessDo c (revertErr2 errSig a0 a1))

def revertM (errSig : String) : EvmBuildM Unit :=
  emitM (revertErr errSig)

def revert2M (errSig : String) (a0M a1M : EvmExprM) : EvmBuildM Unit := do
  emitM (revertErr2 errSig (← a0M) (← a1M))

def sstoreM (slotM valM : EvmExprM) : EvmBuildM Unit := do
  emitM (sstore (← slotM) (← valM))

def sstoreMapM (mapId : Nat) (keyM valM : EvmExprM) : EvmBuildM Unit := do
  emitM (sstoreMap (← keyM) mapId (← valM))

def tstoreM (slotM valM : EvmExprM) : EvmBuildM Unit := do
  emitM (tstore (← slotM) (← valM))

def tstoreMapM (mapId : Nat) (keyM valM : EvmExprM) : EvmBuildM Unit := do
  emitM (tstoreMap (← keyM) mapId (← valM))

def mstoreM (offM valM : EvmExprM) : EvmBuildM Unit := do
  emitM (mstore (← offM) (← valM))

def whenM (condM : EvmExprM) (body : EvmBuildM Unit) : EvmBuildM Unit := do
  let c ← condM
  let b ← buildSubBlockM body
  emitM (whenDo c b)

def ifElseM (condM : EvmExprM) (thenB elseB : EvmBuildM Unit) : EvmBuildM Unit := do
  let c ← condM
  let t ← buildSubBlockM thenB
  let e ← buildSubBlockM elseB
  emitM (ifThenElse c t e)

def whileM (condM : EvmExprM) (body : EvmBuildM Unit) : EvmBuildM Unit := do
  let c ← condM
  let b ← buildSubBlockM body
  emitM (whileDo c b)

/-- Structured EIP-1153 `TSTORE` non-reentrant mutex block: acquires `tslot` (`0 -> 1`), runs
    `body`, and releases `tslot` (`1 -> 0`). -/
def withTMutexM (tslot : Nat) (errSig : String) (body : EvmBuildM Unit) : EvmBuildM Unit := do
  emitM (require (eIsZero (eTload (pushNat tslot))) errSig)
  emitM (tstore (pushNat tslot) (pushNat 1))
  let b ← buildSubBlockM body
  emitM b
  emitM (tstore (pushNat tslot) (pushNat 0))

def emitEventM (sig : String) (topicsM dataM : List EvmExprM) : EvmBuildM Unit := do
  let topics ← topicsM.mapM id
  let data ← dataM.mapM id
  emitM (emitEvent sig topics data)

def returnWordsM (wordsM : List EvmExprM) : EvmBuildM Unit := do
  let words ← wordsM.mapM id
  emitM (returnWords words)

def stopM : EvmBuildM Unit :=
  emitM stopOk

def callSubM (fnIdx : Nat) (argsM : List EvmExprM := []) : EvmBuildM Unit := do
  let args ← argsM.mapM id
  for (a, i) in args.zipIdx do
    emitM (setVar (32 + i) a)
  emitM (.callFn fnIdx)

def callSubRetM (fnIdx : Nat) (argsM : List EvmExprM) (retName : String) : EvmBuildM EvmVar := do
  callSubM fnIdx argsM
  letVarM retName (pure (getVar 47))

def eSloadM (slotM : EvmExprM) : EvmExprM := do return eSload (← slotM)
def eSloadMapM (mapId : Nat) (keyM : EvmExprM) : EvmExprM := do return eSloadMap (← keyM) mapId
def eTloadM (slotM : EvmExprM) : EvmExprM := do return eTload (← slotM)
def eTloadMapM (mapId : Nat) (keyM : EvmExprM) : EvmExprM := do return eTloadMap (← keyM) mapId
def eMloadM (offM : EvmExprM) : EvmExprM := do return eMload (← offM)
def eCdM (offM : EvmExprM) : EvmExprM := do return eCalldataLoad (← offM)

/-! ## 5. Lean 4 `syntax` & `macro_rules` Structured EVM DSL -/

declare_syntax_cat evm_pack_item
declare_syntax_cat evm_stmt

syntax ident ":" term : evm_pack_item

/-- Elaborate a single `evm_pack_item` (`tag: expr`) into `PackedFieldM` without reserving any
    global identifier keywords (`addr`, `ascii`, `u64`, etc. stay free Lean names). -/
syntax "evm_pack_item_to_field% " evm_pack_item : term
macro_rules
  | `(evm_pack_item_to_field% $tag:ident : $t) => do
    match tag.getId with
    | `ascii => `(PackedFieldM.ascii $t)
    | `b32   => `(PackedFieldM.b32 ($t : EvmExprM))
    | `b24   => `(PackedFieldM.b24 ($t : EvmExprM))
    | `b16   => `(PackedFieldM.b16 ($t : EvmExprM))
    | `addr  => `(PackedFieldM.addr ($t : EvmExprM))
    | `u128  => `(PackedFieldM.u128 ($t : EvmExprM))
    | `u64   => `(PackedFieldM.u64 ($t : EvmExprM))
    | `u32   => `(PackedFieldM.u32 ($t : EvmExprM))
    | _ =>
      Lean.Macro.throwErrorAt tag
        s!"unknown keccak_pack field tag '{tag.getId}'; expected one of ascii, b32, b24, b16, addr, u128, u64, u32"

/-- Automatically disjoint-allocated packed Keccak-256 expression (`EvmExprM`). -/
syntax "keccak_pack[" evm_pack_item,* "]" : term
macro_rules
  | `(keccak_pack[ $items,* ]) => do
    let fs ← items.getElems.mapM fun it => `(evm_pack_item_to_field% $it)
    `(keccakPackM [$fs,*])

/-- Storage, transient-storage, memory, and calldata expression shorthands (`EvmExprM`). -/
syntax "sload[" term "]" : term
syntax "sload_map[" term ", " term "]" : term
syntax "tload[" term "]" : term
syntax "tload_map[" term ", " term "]" : term
syntax "mload[" term "]" : term
syntax "cd[" term "]" : term

macro_rules
  | `(sload[$slot])          => `(eSloadM ($slot : EvmExprM))
  | `(sload_map[$m, $k])     => `(eSloadMapM $m ($k : EvmExprM))
  | `(tload[$slot])          => `(eTloadM ($slot : EvmExprM))
  | `(tload_map[$m, $k])     => `(eTloadMapM $m ($k : EvmExprM))
  | `(mload[$off])           => `(eMloadM ($off : EvmExprM))
  | `(cd[$off])              => `(eCdM ($off : EvmExprM))

-- Structured `evm_stmt` grammar inside `evm_block { ... }` / `evm_subroutine "name" { ... }`
syntax "let_var " ident " := " term ";" : evm_stmt
syntax "let_abi_u160 " ident " @ " term ";" : evm_stmt
syntax "let_abi_u128 " ident " @ " term ";" : evm_stmt
syntax "let_abi_u64 " ident " @ " term ";" : evm_stmt
syntax "let_abi_u16 " ident " @ " term ";" : evm_stmt
syntax "let_abi_u8 " ident " @ " term ";" : evm_stmt
syntax "let_abi_b24 " ident " @ " term ";" : evm_stmt
syntax "let_abi_b16 " ident " @ " term ";" : evm_stmt
syntax ident " := " term ";" : evm_stmt
syntax "require! " term " else " "revert " term ";" : evm_stmt
syntax "require! " term " else " "revert2 " str "(" term "," term ")" ";" : evm_stmt
syntax "require_non_payable! " term ";" : evm_stmt
syntax "require_calldata_min! " term ";" : evm_stmt
syntax "sstore[" term "]" " := " term ";" : evm_stmt
syntax "sstore_map[" term "," term "]" " := " term ";" : evm_stmt
syntax "tstore[" term "]" " := " term ";" : evm_stmt
syntax "tstore_map[" term "," term "]" " := " term ";" : evm_stmt
syntax "mstore[" term "]" " := " term ";" : evm_stmt
syntax "when! " term " => " "{" evm_stmt* "}" : evm_stmt
syntax "if! " term " => " "{" evm_stmt* "}" " else " "{" evm_stmt* "}" : evm_stmt
syntax "while! " term " => " "{" evm_stmt* "}" : evm_stmt
syntax "with_tmutex! " term "," str " => " "{" evm_stmt* "}" : evm_stmt
syntax "emit_event! " str "[" term,* "]" "[" term,* "]" ";" : evm_stmt
syntax "return_words! " "[" term,* "]" ";" : evm_stmt
syntax "stop!" ";" : evm_stmt
syntax "revert! " term ";" : evm_stmt
syntax "revert2! " str "(" term "," term ")" ";" : evm_stmt
syntax "call_sub! " ident ";" : evm_stmt
syntax "call_sub! " ident "(" term,* ")" ";" : evm_stmt
syntax "let_sub! " ident " := " ident "(" term,* ")" ";" : evm_stmt
syntax "raw! " term ";" : evm_stmt

/-- Elaborate a sequence of `evm_stmt`s into a Lean `EvmBuildM Unit` `do`-block. -/
syntax "evm_stmts_to_m%" "{" evm_stmt* "}" : term

macro_rules
  | `(evm_stmts_to_m% { }) => `((pure () : EvmBuildM Unit))
  | `(evm_stmts_to_m% { let_var $x:ident := $e; $rest* }) => do
    let nameStr := Lean.Syntax.mkStrLit x.getId.toString
    `(do let $x ← letVarM $nameStr ($e : EvmExprM); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { let_abi_u160 $x:ident @ $off; $rest* }) => do
    let nameStr := Lean.Syntax.mkStrLit x.getId.toString
    `(do let $x ← letAbiUintM $nameStr 160 (pure (pushNat $off)); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { let_abi_u128 $x:ident @ $off; $rest* }) => do
    let nameStr := Lean.Syntax.mkStrLit x.getId.toString
    `(do let $x ← letAbiUintM $nameStr 128 (pure (pushNat $off)); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { let_abi_u64 $x:ident @ $off; $rest* }) => do
    let nameStr := Lean.Syntax.mkStrLit x.getId.toString
    `(do let $x ← letAbiUintM $nameStr 64 (pure (pushNat $off)); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { let_abi_u16 $x:ident @ $off; $rest* }) => do
    let nameStr := Lean.Syntax.mkStrLit x.getId.toString
    `(do let $x ← letAbiUintM $nameStr 16 (pure (pushNat $off)); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { let_abi_u8 $x:ident @ $off; $rest* }) => do
    let nameStr := Lean.Syntax.mkStrLit x.getId.toString
    `(do let $x ← letAbiUintM $nameStr 8 (pure (pushNat $off)); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { let_abi_b24 $x:ident @ $off; $rest* }) => do
    let nameStr := Lean.Syntax.mkStrLit x.getId.toString
    `(do let $x ← letAbiFixedBytesM $nameStr 24 (pure (pushNat $off)); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { let_abi_b16 $x:ident @ $off; $rest* }) => do
    let nameStr := Lean.Syntax.mkStrLit x.getId.toString
    `(do let $x ← letAbiFixedBytesM $nameStr 16 (pure (pushNat $off)); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { $x:ident := $e; $rest* }) =>
    `(do assignVarM $x ($e : EvmExprM); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { require! $c else revert $err; $rest* }) =>
    `(do requireM ($c : EvmExprM) $err; evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { require! $c else revert2 $err ($a0, $a1); $rest* }) =>
    `(do requireRevert2M ($c : EvmExprM) $err ($a0 : EvmExprM) ($a1 : EvmExprM); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { require_non_payable! $err; $rest* }) =>
    `(do requireM (pure (eIsZero eCallvalue)) $err; evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { require_calldata_min! $n; $rest* }) =>
    `(do emitM (requireCalldataMin $n); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { sstore[$slot] := $val; $rest* }) =>
    `(do sstoreM ($slot : EvmExprM) ($val : EvmExprM); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { sstore_map[$m, $k] := $val; $rest* }) =>
    `(do sstoreMapM $m ($k : EvmExprM) ($val : EvmExprM); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { tstore[$slot] := $val; $rest* }) =>
    `(do tstoreM ($slot : EvmExprM) ($val : EvmExprM); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { tstore_map[$m, $k] := $val; $rest* }) =>
    `(do tstoreMapM $m ($k : EvmExprM) ($val : EvmExprM); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { mstore[$off] := $val; $rest* }) =>
    `(do mstoreM ($off : EvmExprM) ($val : EvmExprM); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { when! $c => { $body:evm_stmt* } $rest:evm_stmt* }) =>
    `(do whenM ($c : EvmExprM) (evm_stmts_to_m% { $body* }); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { if! $c => { $t:evm_stmt* } else { $e:evm_stmt* } $rest:evm_stmt* }) =>
    `(do ifElseM ($c : EvmExprM) (evm_stmts_to_m% { $t* }) (evm_stmts_to_m% { $e* }); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { while! $c => { $body:evm_stmt* } $rest:evm_stmt* }) =>
    `(do whileM ($c : EvmExprM) (evm_stmts_to_m% { $body* }); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { with_tmutex! $tslot, $err => { $body:evm_stmt* } $rest:evm_stmt* }) =>
    `(do withTMutexM $tslot $err (evm_stmts_to_m% { $body* }); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { emit_event! $sig [ $ts,* ] [ $ds,* ]; $rest* }) => do
    let ts' ← ts.getElems.mapM fun t => `(($t : EvmExprM))
    let ds' ← ds.getElems.mapM fun d => `(($d : EvmExprM))
    `(do emitEventM $sig [$ts',*] [$ds',*]; evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { return_words! [ $ws,* ]; $rest* }) => do
    let ws' ← ws.getElems.mapM fun w => `(($w : EvmExprM))
    `(do returnWordsM [$ws',*]; evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { stop!; $rest* }) =>
    `(do stopM; evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { revert! $err; $rest* }) =>
    `(do revertM $err; evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { revert2! $err ($a0, $a1); $rest* }) =>
    `(do revert2M $err ($a0 : EvmExprM) ($a1 : EvmExprM); evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { call_sub! $idx:ident; $rest* }) =>
    `(do callSubM $idx []; evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { call_sub! $idx:ident ( $args,* ); $rest* }) => do
    let as' ← args.getElems.mapM fun a => `(($a : EvmExprM))
    `(do callSubM $idx [$as',*]; evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { let_sub! $x:ident := $idx:ident ( $args,* ); $rest* }) => do
    let nameStr := Lean.Syntax.mkStrLit x.getId.toString
    let as' ← args.getElems.mapM fun a => `(($a : EvmExprM))
    `(do let $x ← callSubRetM $idx [$as',*] $nameStr; evm_stmts_to_m% { $rest* })
  | `(evm_stmts_to_m% { raw! $s; $rest* }) =>
    `(do emitM $s; evm_stmts_to_m% { $rest* })

/-- Top-level structured entrypoint block (`EvmStmt`, automatic vars `1..31` + disjoint `keccak_pack`). -/
syntax "evm_block" "{" evm_stmt* "}" : term
macro_rules
  | `(evm_block { $ss* }) => `(runEntrypoint (evm_stmts_to_m% { $ss* }))

/-- Top-level structured subroutine (`EvmFn`, automatic private vars `36..46` + disjoint `keccak_pack`). -/
syntax "evm_subroutine " str "{" evm_stmt* "}" : term
macro_rules
  | `(evm_subroutine $name { $ss* }) => `(runSubroutine $name (evm_stmts_to_m% { $ss* }))

/-- Standalone expression block elaborating `EvmExprM` into `EvmStmt`. -/
syntax "evm_expr" "{" term "}" : term
macro_rules
  | `(evm_expr { $e }) => `(runExpr ($e : EvmExprM))

/-- Declarative shorthand for defining a named `EvmStmt` contract entrypoint directly via `evm_block`. -/
syntax (docComment)? "evm_fn " ident " := " "{" evm_stmt* "}" : command
macro_rules
  | `($[$doc:docComment]? evm_fn $name := { $ss* }) =>
    `($[$doc:docComment]? def $name : EvmStmt := evm_block { $ss* })

/-! ## 6. Concrete Regression Proof: Nested `keccak_pack` Disjointness -/

/-- Regression example matching the exact nested-Keccak pattern (`outer(inner(...))`) that
    previously caused silent `0x0600` scratch clobber when hand-authored without a manual temp var. -/
def nestedKeccakDemoM : EvmExprM :=
  keccak_pack[
    ascii: "OUTER/DOMAIN/v1",
    b32: (keccak_pack[
      ascii: "INNER/DOMAIN/v1",
      b32: (pushNat 42),
      u128: (pushNat 100)
    ]),
    addr: (pushNat 0x1234)
  ]

/-- Kernel-verified disjointness of the two automatically allocated scratch frames in `nestedKeccakDemoM`:
    outer frame occupies `[0x0600, 0x0680)` (`128` B) and inner frame occupies `[0x0680, 0x06e0)` (`96` B). -/
theorem nestedKeccakDemo_disjoint :
    traceScratchAllocs nestedKeccakDemoM =
      [{ base := 0x0600, size := 128 }, { base := 0x0680, size := 96 }] ∧
    ScratchRegion.disjoint { base := 0x0600, size := 128 } { base := 0x0680, size := 96 } := by
  refine ⟨by decide, Or.inl (by decide)⟩

/-- **Checked Allocator Bounds Soundness (`runEntrypointChecked_bounds`, `W5_08 #2`):**
    Whenever `runEntrypointChecked m = .ok s`, the final builder state is guaranteed to satisfy
    `nextVar ≤ 32` (every allocated local lies strictly in `1..31`) AND `scratchPeak ≤ 0x0c00`
    (every scratch allocation stays strictly below the `0x0c00` return-buffer boundary)! -/
theorem runEntrypointChecked_bounds (m : EvmBuildM Unit) (s : EvmStmt)
    (hOk : runEntrypointChecked m = .ok s) :
    let st := (m.run EvmBuildState.entrypoint).2
    st.overflowErr = none ∧ st.nextVar ≤ 32 ∧ st.scratchPeak ≤ scratchArenaLimit := by
  unfold runEntrypointChecked at hOk
  dsimp only at hOk
  cases hErr : (m.run EvmBuildState.entrypoint).2.overflowErr with
  | some _ => rw [hErr] at hOk; cases hOk
  | none =>
    rw [hErr] at hOk
    dsimp only at hOk
    split at hOk
    · cases hOk
    · next hNotVar =>
      split at hOk
      · cases hOk
      · next hNotScr =>
        have hVar : ¬ (32 < (m.run EvmBuildState.entrypoint).2.nextVar) := by
          intro hGt
          apply hNotVar
          simp [hGt]
        exact ⟨hErr, Nat.le_of_not_lt hVar, Nat.le_of_not_lt hNotScr⟩

/-- **Allocator Hard-Limit Boundary Teeth (`elab_allocator_hard_limit_teeth`, `W5_08 #2`):**
    1. Entrypoint locals: `31` locals (slots `1..31`) SUCCEED & compile; `32` locals (reaching arg
       slot `32`!) FAIL both `runEntrypointChecked` AND `EvmProg.compile`!
    2. Subroutine locals: `11` locals (slots `36..46`) SUCCEED & compile; `12` locals (reaching
       return slot `47`!) FAIL both `runSubroutineChecked` AND `EvmProg.compile`!
    3. Scratch arena (`0x0600..0x0c00`, `1,536` B): a `47`-field `b32` pack (`frame = 1,536 B`,
       ending at exact `0x0c00`) SUCCEEDS & compiles; a `48`-field `b32` pack (`frame = 1,568 B`,
       ending at `0x0c20 > 0x0c00`) AND a nested pack exceeding `0x0c00` FAIL BOTH
       `runEntrypointChecked` AND `EvmProg.compile`! -/
theorem elab_allocator_hard_limit_teeth :
    let allocN (n : Nat) : EvmBuildM Unit :=
      (List.range n).forM fun _ => do let _ ← letVarM "v" (pushNat 1); pure ()
    let packN (n : Nat) : EvmBuildM Unit := do
      let _ ← letVarM "h" (keccakPackM (List.replicate n (.b32 (pushNat 0))))
      pure ()
    let nestedOver : EvmBuildM Unit := do
      let _ ← letVarM "h" (keccakPackM (
        .b32 (keccakPackM (List.replicate 24 (.b32 (pushNat 0)))) ::
        List.replicate 23 (.b32 (pushNat 0))))
      pure ()
    (runEntrypointChecked (allocN 31)).isOk = true ∧
    ({ fns := #[], main := runEntrypoint (allocN 31) } : EvmProg).compile.isOk = true ∧
    (runEntrypointChecked (allocN 32)).isOk = false ∧
    ({ fns := #[], main := runEntrypoint (allocN 32) } : EvmProg).compile.isOk = false ∧
    (runSubroutineChecked "ok11" (allocN 11)).isOk = true ∧
    ({ fns := #[runSubroutine "ok11" (allocN 11)], main := .callFn 0 } : EvmProg).compile.isOk = true ∧
    (runSubroutineChecked "over12" (allocN 12)).isOk = false ∧
    ({ fns := #[runSubroutine "over12" (allocN 12)], main := .callFn 0 } : EvmProg).compile.isOk = false ∧
    (runEntrypointChecked (packN 47)).isOk = true ∧
    ({ fns := #[], main := runEntrypoint (packN 47) } : EvmProg).compile.isOk = true ∧
    (runEntrypointChecked (packN 48)).isOk = false ∧
    ({ fns := #[], main := runEntrypoint (packN 48) } : EvmProg).compile.isOk = false ∧
    (runEntrypointChecked nestedOver).isOk = false ∧
    ({ fns := #[], main := runEntrypoint nestedOver } : EvmProg).compile.isOk = false := by
  decide +kernel

end Dreggference.Evm.Elab
