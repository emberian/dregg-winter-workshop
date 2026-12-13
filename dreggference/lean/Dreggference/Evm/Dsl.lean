-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.SemanticsMetatheory

/-!
# Structured Computed-Jump-Free EVM IR, Verified Bytecode Compiler & Typed `EvmDsl`

Synthesizes `Blanc`'s computed-jump-free structured bytecode compilation discipline with typed
canonical ABI decoding (`padOk` high/low dirty-bit `REVERT` guards) and big-endian scratch-memory
packed `KECCAK256` builders:

1. **Structured EVM IR (`PrimOp`, `HaltOp`, `EvmStmt`, `EvmFn`, `EvmProg`):**
   - `seq`, `ifNz`, `whileNz`, `callFn`, `halt`, `prim`.
   - User code has **zero raw `JUMP` / `JUMPI` / `PC` instructions**; `EvmProg.compile` owns all
     2-byte `PUSH2` jump targets, `JUMPDEST` (`0x5b`) placements, static stack-underflow freedom
     (`checkStmtStack`), non-recursive subroutine DAG validation, EIP-170 `≤ 24,576 B` code-size
     enforcement, and `validJumpDests` alignment.
2. **Position-Independent Exact-Gas Evaluator (`EvmProg.eval`):**
   - Charges the exact Cancun gas of compiler-emitted `ISZERO`/`PUSH2`/`JUMPI`/`JUMP`/`JUMPDEST`
     glue so `CompileSound.evmCompile_sound` holds with **exact equality `=`** on `FrameResult`
     (including remaining gas, memory, logs, returndata, persistent `storage`, and EIP-1153
     transient `tstorage`).
3. **Typed Combinator Layer (`EvmExpr`, canonical ABI readers, `keccakPacked`):**
   - Automatically emits canonical upper/lower zero-bit checks on `address`, `uint128`, `uint64`,
     `uint48`, `uint32`, `uint24`, `uint16`, `uint8`, `bytes24`, and `bytes16`.
-/

namespace Dreggference.Evm

set_option autoImplicit false

/-! ## 1. Structured Computed-Jump-Free EVM IR -/

/-- Check whether `op : UInt8` is a valid PC-free, jump-free single-byte `execCoreOpcode` byte
    and return its `(pops, pushes, minDupOrSwapDepth)` static stack effect. -/
def coreOpStackSpec (op : UInt8) : Option (Nat × Nat × Nat) :=
  if 0x80 ≤ op && op ≤ 0x8f then
    let k := (op - 0x80).toNat + 1 -- DUP1..DUP16 requires depth >= k, pops 0, pushes 1
    some (0, 1, k)
  else if 0x90 ≤ op && op ≤ 0x9f then
    let k := (op - 0x8f).toNat + 1 -- SWAP1..SWAP16 requires depth >= k, pops 0, pushes 0
    some (0, 0, k)
  else if 0xa0 ≤ op && op ≤ 0xa4 then
    let n := (op - 0xa0).toNat     -- LOG0..LOG4 pops 2 + n, pushes 0
    some (2 + n, 0, 2 + n)
  else
    match op.toNat with
    -- Binary -> 1
    | 0x01 | 0x02 | 0x03 | 0x04 | 0x06
    | 0x10 | 0x11 | 0x12 | 0x13 | 0x14
    | 0x16 | 0x17 | 0x18 | 0x1a | 0x1b | 0x1c | 0x1d
    | 0x20 => some (2, 1, 2)
    -- Unary -> 1
    | 0x15 | 0x19 | 0x31 | 0x35 | 0x51 | 0x54 | 0x5c => some (1, 1, 1)
    -- Nullary -> 1
    | 0x30 | 0x33 | 0x34 | 0x36 | 0x3d | 0x42 | 0x46 | 0x47
    | 0x59 | 0x5a | 0x5f => some (0, 1, 0)
    -- Pop 1 -> 0
    | 0x50 => some (1, 0, 1)
    -- Pop 2 -> 0 (MSTORE, MSTORE8, SSTORE, TSTORE)
    | 0x52 | 0x53 | 0x55 | 0x5d => some (2, 0, 2)
    -- Pop 3 -> 0 (CALLDATACOPY, RETURNDATACOPY, MCOPY)
    | 0x37 | 0x3e | 0x5e => some (3, 0, 3)
    -- CALL (7 -> 1) & STATICCALL (6 -> 1)
    | 0xf1 => some (7, 1, 7)
    | 0xfa => some (6, 1, 6)
    | _ => none

def isAllowedCoreOp (op : UInt8) : Bool :=
  (coreOpStackSpec op).isSome

/-- Primitive non-branching EVM instruction. -/
inductive PrimOp where
  | coreOp    (op : UInt8)
  | pushBytes (bs : List UInt8)
  deriving DecidableEq, Repr

/-- Terminal frame-halting EVM instruction. -/
inductive HaltOp where
  | stop     -- 0x00 STOP
  | returnOp -- 0xf3 RETURN (pops offset, size)
  | revertOp -- 0xfd REVERT (pops offset, size)
  | invalid  -- 0xfe INVALID
  deriving DecidableEq, Repr

/-- Structured computed-jump-free EVM statement tree. -/
inductive EvmStmt where
  | skip    : EvmStmt
  | prim    : PrimOp → EvmStmt
  | halt    : HaltOp → EvmStmt
  | seq     : EvmStmt → EvmStmt → EvmStmt
  | ifNz    : EvmStmt → EvmStmt → EvmStmt
  | whileNz : EvmStmt → EvmStmt → EvmStmt
  | callFn  : Nat → EvmStmt
  deriving Repr

/-- Internal subroutine (`0 -> 0` operand-stack frame discipline; arguments and return values pass
    via dedicated scratch-memory variables so `[retPc] ++ callerStack` is provably untouched). -/
structure EvmFn where
  name : String
  body : EvmStmt
  deriving Repr

/-- Complete structured EVM contract program (`fns` is topologically ordered: `fns[i]` may only call
    `fns[j]` with `j < i`; `main` may call any `j < fns.size`). -/
structure EvmProg where
  fns  : Array EvmFn
  main : EvmStmt
  deriving Repr

/-! ## 2. Static Stack-Effect & Non-Recursive Call-DAG Verification -/

def primOpValid (p : PrimOp) : Bool :=
  match p with
  | .coreOp op => isAllowedCoreOp op
  | .pushBytes bs => decide (1 ≤ bs.length ∧ bs.length ≤ 32)

def primOpStepStack (p : PrimOp) (h : Nat) : Except String Nat :=
  match p with
  | .coreOp op =>
    match coreOpStackSpec op with
    | none => .error s!"disallowed core opcode {op}"
    | some (pops, pushes, reqDepth) =>
      if h < reqDepth || h < pops then
        .error s!"stack underflow on opcode {op} at height {h}"
      else
        .ok (h - pops + pushes)
  | .pushBytes bs =>
    if 1 ≤ bs.length && bs.length ≤ 32 then
      .ok (h + 1)
    else
      .error s!"invalid PUSH byte length {bs.length}"

def haltOpCheckStack (hop : HaltOp) (h : Nat) : Except String Unit :=
  match hop with
  | .stop | .invalid => .ok ()
  | .returnOp | .revertOp =>
    if 2 ≤ h then .ok () else .error "RETURN/REVERT requires >= 2 stack items"

/-- Statically verify stack-underflow freedom and branch-join height agreement for `s` starting at
    local stack height `h`, while enforcing `fnIdx < fnBound` on every `callFn fnIdx`.
    Returns `.ok none` if `s` unconditionally halts on all paths, or `.ok (some hOut)` if `s` may
    fall through with exact local stack height `hOut`. -/
def checkStmtStack (fnBound : Nat) : EvmStmt → Nat → Except String (Option Nat)
  | .skip, h => .ok (some h)
  | .prim p, h => do
      let h' ← primOpStepStack p h
      return some h'
  | .halt hop, h => do
      haltOpCheckStack hop h
      return none
  | .seq s1 s2, h => do
      match ← checkStmtStack fnBound s1 h with
      | none =>
        -- Even when `s1` always halts, verify `s2` is syntactically well-formed on dummy/unreachable
        -- or require `s1` to be non-halting? Better: we only put `seq s1 s2` where `s1` falls through;
        -- rejecting dead code after unconditional `halt` keeps every emitted byte statically typed!
        .error "dead statement after unconditional halt"
      | some hMid =>
        checkStmtStack fnBound s2 hMid
  | .ifNz thenS elseS, h =>
      if h < 1 then
        .error "ifNz requires condition on stack"
      else do
        let rt ← checkStmtStack fnBound thenS (h - 1)
        let re ← checkStmtStack fnBound elseS (h - 1)
        match rt, re with
        | none, none => return none
        | some ht, none => return some ht
        | none, some he => return some he
        | some ht, some he =>
          if ht == he then return some ht
          else .error s!"ifNz branch stack mismatch ({ht} vs {he})"
  | .whileNz condS bodyS, h => do
      match ← checkStmtStack fnBound condS h with
      | none => .error "whileNz condition always halts"
      | some hc =>
        if hc != h + 1 then
          .error s!"whileNz condition must push exactly 1 word (got {hc} from {h})"
        else
          match ← checkStmtStack fnBound bodyS h with
          | none => return some h
          | some hb =>
            if hb == h then return some h
            else .error s!"whileNz body must preserve stack height {h} (got {hb})"
  | .callFn idx, h =>
      if idx < fnBound then
        return some h
      else
        .error s!"callFn index {idx} out of DAG bound {fnBound}"

def checkFnValid (idx : Nat) (fn : EvmFn) : Except String Unit := do
  match ← checkStmtStack idx fn.body 0 with
  | none => return ()
  | some hOut =>
    if hOut == 0 then return ()
    else .error s!"subroutine '{fn.name}' exits with non-zero local stack height {hOut}"

def checkFnsAux (fns : Array EvmFn) : Nat → Except String Unit
  | 0 => .ok ()
  | k + 1 => do
      checkFnsAux fns k
      match fns[k]? with
      | none => .error "internal fn index error"
      | some fn => checkFnValid k fn

def checkProgValid (prog : EvmProg) : Except String (Option Nat) := do
  checkFnsAux prog.fns prog.fns.size
  checkStmtStack prog.fns.size prog.main 0

/-! ## 3. Structured Exact-Gas Operational Evaluator (`EvmProg.eval`) -/

/-- Outcome of evaluating a structured `EvmStmt` within a local stack frame. -/
inductive StmtResult where
  | cont (world : WorldState) (core : CoreState)
  | halt (res : FrameResult)

def evalPrimOp (subExec : Option SubCallFn) (hiddenDepth : Nat) (p : PrimOp)
    (env : CallEnv) (w : WorldState) (cs : CoreState) : StmtResult :=
  let cap := maxStackDepth - hiddenDepth
  match p with
  | .coreOp op =>
    if isAllowedCoreOp op then
      match execCoreOpcode subExec cap op env w cs with
      | none => .halt .trap
      | some (w', cs') => .cont w' cs'
    else
      .halt .trap
  | .pushBytes bs =>
    if 1 ≤ bs.length && bs.length ≤ 32 then
      match pushWordCap cap (bytesToWordBE bs) 3 cs with
      | none => .halt .trap
      | some cs' => .cont w cs'
    else
      .halt .trap

def evalHaltOp (hop : HaltOp) (w : WorldState) (cs : CoreState) : FrameResult :=
  match hop with
  | .stop => .returnOut w ByteArray.empty cs.gas
  | .invalid => .trap
  | .returnOp =>
    match cs.stack with
    | offW :: szW :: _ =>
      let off := offW.toNat
      let sz  := szW.toNat
      let (_, expGas) := expandMem1 cs.activeWords off sz
      if expGas ≤ cs.gas then
        let ret := ByteArray.mk (readSliceZeroPad cs.mem off sz).toArray
        .returnOut w ret (cs.gas - expGas)
      else .trap
    | _ => .trap
  | .revertOp =>
    match cs.stack with
    | offW :: szW :: _ =>
      let off := offW.toNat
      let sz  := szW.toNat
      let (_, expGas) := expandMem1 cs.activeWords off sz
      if expGas ≤ cs.gas then
        let ret := ByteArray.mk (readSliceZeroPad cs.mem off sz).toArray
        .revertOut ret (cs.gas - expGas)
      else .trap
    | _ => .trap

/-- Fuel-bounded structured loop evaluator (`whileNz`) parameterized by `evalCond` and `evalBody`. -/
def evalWhileLoop (evalCond evalBody : WorldState → CoreState → StmtResult)
    (hidden : Nat) : Nat → WorldState → CoreState → StmtResult
  | 0, _, _ => .halt .trap
  | fuel + 1, wCur, csCur =>
    if csCur.gas < 1 then .halt .trap
    else
      let csEntry := { csCur with gas := csCur.gas - 1 }
      match evalCond wCur csEntry with
      | .halt res => .halt res
      | .cont wCond csCond =>
        match csCond.stack with
        | [] => .halt .trap
        | cond :: rest =>
          if csCond.gas < 16 || !(1 + rest.length + hidden < maxStackDepth) then
            .halt .trap
          else if cond == 0#256 then
            if csCond.gas < 17 then .halt .trap
            else .cont wCond { csCond with stack := rest, gas := csCond.gas - 17 }
          else
            let csBody := { csCond with stack := rest, gas := csCond.gas - 16 }
            match evalBody wCond csBody with
            | .halt res => .halt res
            | .cont wAfter csAfter =>
              if csAfter.gas < 11 || !(csAfter.stack.length + hidden < maxStackDepth) then
                .halt .trap
              else
                evalWhileLoop evalCond evalBody hidden fuel wAfter { csAfter with gas := csAfter.gas - 11 }

/-- Evaluate structured `EvmStmt` with subroutine call-DAG rank `fnRank` and `hiddenDepth` items
    sitting below `cs.stack` on the physical EVM operand stack. -/
def evalStmt (subExec : Option SubCallFn) (fns : Array EvmFn) (env : CallEnv) :
    Nat → EvmStmt → Nat → WorldState → CoreState → StmtResult
  | _, .skip, _, w, cs =>
      .cont w cs
  | _, .prim p, hidden, w, cs =>
      evalPrimOp subExec hidden p env w cs
  | _, .halt hop, _, w, cs =>
      .halt (evalHaltOp hop w cs)
  | rank, .seq s1 s2, hidden, w, cs =>
      match evalStmt subExec fns env rank s1 hidden w cs with
      | .halt res => .halt res
      | .cont w1 cs1 => evalStmt subExec fns env rank s2 hidden w1 cs1
  | rank, .ifNz thenS elseS, hidden, w, cs =>
      match cs.stack with
      | [] => .halt .trap
      | cond :: rest =>
        if cs.gas < 16 || !(1 + rest.length + hidden < maxStackDepth) then
          .halt .trap
        else if cond != 0#256 then
          let csThen := { cs with stack := rest, gas := cs.gas - 16 }
          match evalStmt subExec fns env rank thenS hidden w csThen with
          | .halt res => .halt res
          | .cont w1 cs1 =>
            if cs1.gas < 12 || !(cs1.stack.length + hidden < maxStackDepth) then
              .halt .trap
            else
              .cont w1 { cs1 with gas := cs1.gas - 12 }
        else
          if cs.gas < 17 then
            .halt .trap
          else
            let csElse := { cs with stack := rest, gas := cs.gas - 17 }
            match evalStmt subExec fns env rank elseS hidden w csElse with
            | .halt res => .halt res
            | .cont w1 cs1 =>
              if cs1.gas < 1 then .halt .trap
              else .cont w1 { cs1 with gas := cs1.gas - 1 }
  | rank, .whileNz condS bodyS, hidden, w, cs =>
      evalWhileLoop
        (evalStmt subExec fns env rank condS hidden)
        (evalStmt subExec fns env rank bodyS hidden)
        hidden (cs.gas + 1) w cs
  | rank, .callFn idx, hidden, w, cs =>
      match rank with
      | 0 => .halt .trap
      | r + 1 =>
        if idx < r + 1 then
        match fns[idx]? with
        | none => .halt .trap
        | some fn =>
          -- PUSH2 retPc (3, +1 stack) + PUSH2 fnPc (3, +2 stack!) + JUMP (8) + fnPc JUMPDEST (1) = 15 gas
          -- Physical stack reaches `cs.stack.length + hidden + 2` at `PUSH2 fnPc`!
          if cs.gas < 15 || !(cs.stack.length + hidden + 1 < maxStackDepth) then
            .halt .trap
          else
            let calleeHidden := hidden + 1 + cs.stack.length
            let calleeCore : CoreState := { cs with stack := [], gas := cs.gas - 15 }
            match evalStmt subExec fns env idx fn.body calleeHidden w calleeCore with
            | .halt res => .halt res
            | .cont wRet csRet =>
              -- Callee `JUMP` (8) + caller `retPc JUMPDEST` (1) = 9 gas
              if csRet.gas < 9 then
                .halt .trap
              else
                .cont wRet { csRet with stack := cs.stack, gas := csRet.gas - 9 }
      else
        .halt .trap

/-- Evaluate `prog` at call-depth budget `depth`. On normal fallthrough of `prog.main`, executes
    trailing `0x00` (`STOP`, 0 gas) returning empty returndata. -/
def EvmProg.evalDepth (depth : Nat) (prog : EvmProg) (env : CallEnv) (w : WorldState) (gas : Nat) :
    FrameResult :=
  let subExec : Option SubCallFn :=
    match depth with
    | 0 => none
    | d + 1 => some (evmExecFrameDepth d)
  match evalStmt subExec prog.fns env prog.fns.size prog.main 0 w (MachineState.init gas).core with
  | .halt res => res
  | .cont w' cs' => .returnOut w' ByteArray.empty cs'.gas

/-- Evaluate `prog` at top-level EVM call-depth budget (`1024`). -/
def EvmProg.eval (prog : EvmProg) (env : CallEnv) (w : WorldState) (gas : Nat) : FrameResult :=
  EvmProg.evalDepth maxCallDepth prog env w gas

/-! ## 4. Verified Bytecode Compiler (`EvmProg.compile`) -/

/-- Encode a 16-bit jump target as a fixed-width 3-byte `PUSH2 hi lo` (`0x61 hi lo`). -/
def encodePush2 (target : Nat) : List UInt8 :=
  [0x61, UInt8.ofNat ((target / 256) % 256), UInt8.ofNat (target % 256)]

def encodePrimOp : PrimOp → List UInt8
  | .coreOp op => [op]
  | .pushBytes bs => UInt8.ofNat (0x5f + bs.length) :: bs

def encodeHaltOp : HaltOp → List UInt8
  | .stop     => [0x00]
  | .returnOp => [0xf3]
  | .revertOp => [0xfd]
  | .invalid  => [0xfe]

/-- Exact position-independent byte length of compiled `EvmStmt`. -/
def stmtByteSize : EvmStmt → Nat
  | .skip          => 0
  | .prim p        => (encodePrimOp p).length
  | .halt _        => 1
  | .seq s1 s2     => stmtByteSize s1 + stmtByteSize s2
  | .ifNz t e      => 11 + stmtByteSize t + stmtByteSize e
  | .whileNz c b   => 11 + stmtByteSize c + stmtByteSize b
  | .callFn _      => 8

/-- Exact byte length of compiled `EvmFn` (`JUMPDEST` + `body` + `JUMP`). -/
def fnByteSize (fn : EvmFn) : Nat :=
  2 + stmtByteSize fn.body

/-- Compute entry byte offsets for `fns[0 .. fns.size - 1]` starting after `main ++ [STOP]`. -/
def computeFnOffsets (startPc : Nat) (fns : Array EvmFn) : Array Nat :=
  (fns.foldl (fun (acc, curPc) fn => (acc.push curPc, curPc + fnByteSize fn)) (#[], startPc)).1

/-- Emit raw EVM bytecode for `s` placed at byte offset `basePc`. -/
def emitStmt (fnOffsets : Array Nat) : EvmStmt → Nat → List UInt8
  | .skip, _ => []
  | .prim p, _ => encodePrimOp p
  | .halt hop, _ => encodeHaltOp hop
  | .seq s1 s2, basePc =>
      let c1 := emitStmt fnOffsets s1 basePc
      let c2 := emitStmt fnOffsets s2 (basePc + stmtByteSize s1)
      c1 ++ c2
  | .ifNz thenS elseS, basePc =>
      let lThen := stmtByteSize thenS
      let lElse := stmtByteSize elseS
      let thenPc := basePc + 5
      let elsePc := basePc + 9 + lThen
      let joinPc := basePc + 10 + lThen + lElse
      [0x15] ++ encodePush2 elsePc ++ [0x57] ++
        emitStmt fnOffsets thenS thenPc ++
        encodePush2 joinPc ++ [0x56, 0x5b] ++
        emitStmt fnOffsets elseS (elsePc + 1) ++
        [0x5b]
  | .whileNz condS bodyS, basePc =>
      let lCond := stmtByteSize condS
      let lBody := stmtByteSize bodyS
      let loopPc := basePc
      let exitPc := basePc + 10 + lCond + lBody
      [0x5b] ++
        emitStmt fnOffsets condS (basePc + 1) ++
        [0x15] ++ encodePush2 exitPc ++ [0x57] ++
        emitStmt fnOffsets bodyS (basePc + 6 + lCond) ++
        encodePush2 loopPc ++ [0x56, 0x5b]
  | .callFn idx, basePc =>
      let retPc := basePc + 7
      let fnPc  := fnOffsets.getD idx 0
      encodePush2 retPc ++ encodePush2 fnPc ++ [0x56, 0x5b]

def emitFnsFrom (fnOffsets : Array Nat) : List EvmFn → Nat → List UInt8
  | [], _ => []
  | fn :: rest, pc =>
      ([0x5b] ++ emitStmt fnOffsets fn.body (pc + 1) ++ [0x56]) ++
        emitFnsFrom fnOffsets rest (pc + fnByteSize fn)

/-- Compile a structured `EvmProg` into raw Cancun/Osaka EVM runtime bytecode, enforcing:
    1. All `PrimOp` / `HaltOp` invariants, stack-underflow freedom, branch-join stack agreement,
       and non-recursive subroutine call-DAG ordering (`checkProgValid`);
    2. EIP-170 deployed runtime bytecode cap (`≤ 24,576` bytes, guaranteeing all `PUSH2` jump
       targets fit strictly inside `16` bits `< 65,536`). -/
def EvmProg.compile (prog : EvmProg) : Except String ByteArray := do
  let _ ← checkProgValid prog
  let mainStopSize := stmtByteSize prog.main + 1
  let fnOffsets := computeFnOffsets mainStopSize prog.fns
  let mainBytes := emitStmt fnOffsets prog.main 0 ++ [0x00]
  let fnBytes := emitFnsFrom fnOffsets prog.fns.toList mainStopSize
  let allBytes := mainBytes ++ fnBytes
  if maxCodeSize < allBytes.length then
    .error s!"EIP-170 code size exceeded: {allBytes.length} > {maxCodeSize}"
  else
    .ok (ByteArray.mk allBytes.toArray)

/-- Wrap runtime bytecode in minimal standard EVM `CREATE` deployment initcode
    (`PUSH2 len; DUP1; PUSH2 11; PUSH0; CODECOPY; PUSH0; RETURN ++ runtime`) so the same
    verified runtime `.bin` can be deployed either via `CREATE` or `vm.etch`. -/
def wrapCreationBytecode (runtime : ByteArray) : Except String ByteArray :=
  if maxCodeSize < runtime.size then
    .error s!"runtime exceeds EIP-170 limit: {runtime.size}"
  else
    let hdr : List UInt8 :=
      encodePush2 runtime.size ++ [0x80] ++ encodePush2 11 ++ [0x5f, 0x39, 0x5f, 0xf3]
    .ok (ByteArray.mk (hdr ++ runtime.data.toList).toArray)

/-! ## 5. Typed High-Level Combinator & Canonical ABI Layer (`EvmDsl`) -/

namespace EvmDsl

/-- Smart minimal-width constant push (`PUSH0` for `0`, `PUSH1..PUSH32` otherwise). -/
def pushWord (w : Word) : EvmStmt :=
  if w == 0#256 then
    .prim (.coreOp 0x5f)
  else
    let rec byteWidth : Nat → Nat → Nat
      | 0, _ => 1
      | fuel + 1, n => if n < 256 then 1 else 1 + byteWidth fuel (n / 256)
    let k := Nat.min 32 (byteWidth 32 w.toNat)
    .prim (.pushBytes (natToBytesBE k w.toNat))

def pushNat (n : Nat) : EvmStmt :=
  pushWord (BitVec.ofNat 256 n)

def pushU32 (x : UInt32) : EvmStmt :=
  pushNat x.toNat

def seqList : List EvmStmt → EvmStmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (seqList rest)

/-- Binary operator helper: evaluates `lhs` (+1), then `rhs` (+1), then `op` (Note: in EVM, top of
    stack `s0` is the LAST pushed value, so to compute `lhs OP rhs` where `OP` evaluates `s0 OP s1`,
    we evaluate `rhs` FIRST (`s1 := rhs`) and `lhs` SECOND (`s0 := lhs`)!). -/
def binOp (op : UInt8) (lhs rhs : EvmStmt) : EvmStmt :=
  seqList [rhs, lhs, .prim (.coreOp op)]

def unOp (op : UInt8) (arg : EvmStmt) : EvmStmt :=
  .seq arg (.prim (.coreOp op))

def eAdd (a b : EvmStmt) : EvmStmt := binOp 0x01 a b
def eMul (a b : EvmStmt) : EvmStmt := binOp 0x02 a b
def eSub (a b : EvmStmt) : EvmStmt := binOp 0x03 a b
def eDiv (a b : EvmStmt) : EvmStmt := binOp 0x04 a b
def eMod (a b : EvmStmt) : EvmStmt := binOp 0x06 a b
def eLt  (a b : EvmStmt) : EvmStmt := binOp 0x10 a b
def eGt  (a b : EvmStmt) : EvmStmt := binOp 0x11 a b
def eEq  (a b : EvmStmt) : EvmStmt := binOp 0x14 a b
def eIsZero (a : EvmStmt) : EvmStmt := unOp 0x15 a
def eNe  (a b : EvmStmt) : EvmStmt := eIsZero (eEq a b)
def eLe  (a b : EvmStmt) : EvmStmt := eIsZero (eGt a b)
def eGe  (a b : EvmStmt) : EvmStmt := eIsZero (eLt a b)
def eAnd (a b : EvmStmt) : EvmStmt := binOp 0x16 a b
def eOr  (a b : EvmStmt) : EvmStmt := binOp 0x17 a b
def eXor (a b : EvmStmt) : EvmStmt := binOp 0x18 a b
def eNot (a : EvmStmt)   : EvmStmt := unOp 0x19 a
/-- Left shift `val <<< shift` (`SHL` takes `s0 = shift, s1 = val`). -/
def eShl (val shift : EvmStmt) : EvmStmt := seqList [val, shift, .prim (.coreOp 0x1b)]
/-- Logical right shift `val >>> shift` (`SHR` takes `s0 = shift, s1 = val`). -/
def eShr (val shift : EvmStmt) : EvmStmt := seqList [val, shift, .prim (.coreOp 0x1c)]

def eAddress        : EvmStmt := .prim (.coreOp 0x30)
def eBalance (a : EvmStmt) : EvmStmt := unOp 0x31 a
def eCaller         : EvmStmt := .prim (.coreOp 0x33)
def eCallvalue      : EvmStmt := .prim (.coreOp 0x34)
def eCalldataLoad (off : EvmStmt) : EvmStmt := unOp 0x35 off
def eCalldataSize   : EvmStmt := .prim (.coreOp 0x36)
def eReturndataSize : EvmStmt := .prim (.coreOp 0x3d)
def eTimestamp      : EvmStmt := .prim (.coreOp 0x42)
def eChainId        : EvmStmt := .prim (.coreOp 0x46)
def eSelfBalance    : EvmStmt := .prim (.coreOp 0x47)
def eGas            : EvmStmt := .prim (.coreOp 0x5a)

/-- Calldata 4-byte function selector `(CALLDATALOAD(0) >>> 224)`. -/
def eCallSelector : EvmStmt :=
  eShr (eCalldataLoad (pushNat 0)) (pushNat 224)

/-! ### Scratch Memory Variables (`0x0000 .. 0x05ff`, 48 Named 32-Byte Slots) & Buffers -/

def varAddr (slot : Nat) : Nat := 32 * slot

def eMload (off : EvmStmt) : EvmStmt := unOp 0x51 off
def mstore (off val : EvmStmt) : EvmStmt := seqList [val, off, .prim (.coreOp 0x52)]
def mstore8 (off val : EvmStmt) : EvmStmt := seqList [val, off, .prim (.coreOp 0x53)]

def getVar (slot : Nat) : EvmStmt := eMload (pushNat (varAddr slot))
def setVar (slot : Nat) (val : EvmStmt) : EvmStmt := mstore (pushNat (varAddr slot)) val

def eSload (key : EvmStmt) : EvmStmt := unOp 0x54 key
def sstore (key val : EvmStmt) : EvmStmt := seqList [val, key, .prim (.coreOp 0x55)]

/-- Cancun EIP-1153 transient storage `TLOAD` (`0x5c`) and `TSTORE` (`0x5d`). -/
def eTload (key : EvmStmt) : EvmStmt := unOp 0x5c key
def tstore (key val : EvmStmt) : EvmStmt := seqList [val, key, .prim (.coreOp 0x5d)]

def calldataCopy (dst src sz : EvmStmt) : EvmStmt :=
  seqList [sz, src, dst, .prim (.coreOp 0x37)]

def returndataCopy (dst src sz : EvmStmt) : EvmStmt :=
  seqList [sz, src, dst, .prim (.coreOp 0x3e)]

def mcopy (dst src sz : EvmStmt) : EvmStmt :=
  seqList [sz, src, dst, .prim (.coreOp 0x5e)]

def eKeccakMem (off sz : EvmStmt) : EvmStmt :=
  seqList [sz, off, .prim (.coreOp 0x20)]

/-- Mapping slot derivation `keccak256(key_32 || mapId_32)` using scratch buffer `0x0f00..0x0f40`. -/
def eMapSlot (key : EvmStmt) (mapId : Nat) : EvmStmt :=
  seqList [
    mstore (pushNat 0x0f00) key,
    mstore (pushNat 0x0f20) (pushNat mapId),
    eKeccakMem (pushNat 0x0f00) (pushNat 64)
  ]

/-- Nested 2-key mapping slot `keccak256(k2 || keccak256(k1 || mapId))` using `0x0f00..0x0f40`. -/
def eMapSlot2 (k1 k2 : EvmStmt) (mapId : Nat) : EvmStmt :=
  seqList [
    mstore (pushNat 0x0f00) k1,
    mstore (pushNat 0x0f20) (pushNat mapId),
    mstore (pushNat 0x0f20) (eKeccakMem (pushNat 0x0f00) (pushNat 64)),
    mstore (pushNat 0x0f00) k2,
    eKeccakMem (pushNat 0x0f00) (pushNat 64)
  ]

def eSloadMap (key : EvmStmt) (mapId : Nat) : EvmStmt := eSload (eMapSlot key mapId)
def sstoreMap (key : EvmStmt) (mapId : Nat) (val : EvmStmt) : EvmStmt := sstore (eMapSlot key mapId) val

def eTloadMap (key : EvmStmt) (mapId : Nat) : EvmStmt := eTload (eMapSlot key mapId)
def tstoreMap (key : EvmStmt) (mapId : Nat) (val : EvmStmt) : EvmStmt := tstore (eMapSlot key mapId) val

/-! ### Control Flow, Custom Error Reverts, Return & Event Combinators -/

def ifThenElse (cond thenS elseS : EvmStmt) : EvmStmt :=
  .seq cond (.ifNz thenS elseS)

def whenDo (cond thenS : EvmStmt) : EvmStmt :=
  .seq cond (.ifNz thenS .skip)

def unlessDo (cond elseS : EvmStmt) : EvmStmt :=
  .seq cond (.ifNz .skip elseS)

def whileDo (cond body : EvmStmt) : EvmStmt :=
  .whileNz cond body

/-- Revert with a canonical 4-byte Solidity custom error selector (`sig`, e.g. `"ZeroAmount()"`). -/
def revertErr (errSig : String) : EvmStmt :=
  seqList [
    mstore (pushNat 0x0e00) (pushWord (abiSelectorLeftWord errSig)),
    pushNat 4,
    pushNat 0x0e00,
    .halt .revertOp
  ]

/-- Revert with a 2-argument custom error `Err(uint128,uint128)` (`68` bytes ABI payload). -/
def revertErr2 (errSig : String) (arg0 arg1 : EvmStmt) : EvmStmt :=
  seqList [
    mstore (pushNat 0x0e00) (pushWord (abiSelectorLeftWord errSig)),
    mstore (pushNat 0x0e04) arg0,
    mstore (pushNat 0x0e24) arg1,
    pushNat 68,
    pushNat 0x0e00,
    .halt .revertOp
  ]

/-- Assert `okCond != 0`, reverting with `errSig` if `okCond == 0`. -/
def require (okCond : EvmStmt) (errSig : String) : EvmStmt :=
  unlessDo okCond (revertErr errSig)

/-- ABI-return `words` (`32 * words.length` bytes from scratch buffer `0x0c00`). -/
def returnWords (words : List EvmStmt) : EvmStmt :=
  let writes := (words.zipIdx).map fun (w, i) => mstore (pushNat (0x0c00 + 32 * i)) w
  seqList (writes ++ [pushNat (32 * words.length), pushNat 0x0c00, .halt .returnOp])

def stopOk : EvmStmt := .halt .stop

/-- Emit `LOG{1 + indexedTopics.length}` (`0..3` indexed parameters + `topic0 = keccak256(eventSig)`)
    with `dataWords` ABI-encoded in scratch buffer `0x0c00`. -/
def emitEvent (eventSig : String) (indexedTopics : List EvmStmt) (dataWords : List EvmStmt) : EvmStmt :=
  let writes := (dataWords.zipIdx).map fun (w, i) => mstore (pushNat (0x0c00 + 32 * i)) w
  let allTopics := pushWord (abiEventTopic eventSig) :: indexedTopics
  -- LOGn pops: s0 = off, s1 = sz, s2 = topic0, s3 = topic1, ...
  -- So push topics in reverse order (last topic pushed first, topic0 pushed last before sz, off)!
  let pushTopicsRev := allTopics.reverse
  let logOpcode : UInt8 := UInt8.ofNat (0xa0 + allTopics.length)
  seqList (writes ++ pushTopicsRev ++ [pushNat (32 * dataWords.length), pushNat 0x0c00, .prim (.coreOp logOpcode)])

/-! ### Canonical ABI Calldata Decoding (Dirty Padding Bit `REVERT` Guards!) -/

/-- Require `CALLDATASIZE >= minBytes`, reverting if calldata is truncated. -/
def requireCalldataMin (minBytes : Nat) : EvmStmt :=
  require (eGe eCalldataSize (pushNat minBytes)) "InvalidTerms()"

/-- Decode a right-aligned unsigned `bits`-bit ABI word (`bits ∈ {8,16,24,32,48,64,128,160}`) from
    calldata at `off` into variable `dstSlot`, immediately `REVERT`ing if any upper `(256 - bits)`
    bits are dirty (`(val >>> bits) != 0`)! -/
def decodeAbiUintToVar (bits : Nat) (off : EvmStmt) (dstSlot : Nat) : EvmStmt :=
  seqList [
    setVar dstSlot (eCalldataLoad off),
    unlessDo (eIsZero (eShr (getVar dstSlot) (pushNat bits))) (revertErr "InvalidTerms()")
  ]

def decodeAbiBytes32ToVar (off : EvmStmt) (dstSlot : Nat) : EvmStmt :=
  setVar dstSlot (eCalldataLoad off)

/-- Decode a left-aligned `bytesK` (`K ∈ {16, 24}`) ABI word from calldata at `off` into `dstSlot`,
    immediately `REVERT`ing if any lower `(256 - 8*K)` padding bits are dirty! -/
def decodeAbiFixedBytesToVar (byteLen : Nat) (off : EvmStmt) (dstSlot : Nat) : EvmStmt :=
  seqList [
    setVar dstSlot (eCalldataLoad off),
    unlessDo (eIsZero (eShl (getVar dstSlot) (pushNat (8 * byteLen)))) (revertErr "InvalidTerms()")
  ]

/-! ### Big-Endian Scratch-Memory `abi.encodePacked` + `KECCAK256` Builder -/

/-- Typed `abi.encodePacked` field descriptor for sequential big-endian Keccak-256 packing. -/
inductive PackedField where
  | ascii (tag : String)       -- raw ASCII bytes (`tag.toUTF8.size` B)
  | b32   (e : EvmStmt)        -- 32B word
  | b24   (e : EvmStmt)        -- 24B left-aligned `bytes24`
  | b16   (e : EvmStmt)        -- 16B left-aligned `bytes16`
  | addr  (e : EvmStmt)        -- 20B right-aligned `address` (`e <<< 96`)
  | u128  (e : EvmStmt)        -- 16B right-aligned `uint128` (`e <<< 128`)
  | u64   (e : EvmStmt)        -- 8B right-aligned `uint64` (`e <<< 192`)
  | u32   (e : EvmStmt)        -- 4B right-aligned `uint32` (`e <<< 224`)

/-- Pack a list of `PackedField`s sequentially into scratch memory starting at `bufBase` (default
    `0x0600`) and push their exact `KECCAK256` digest onto the operand stack! -/
def eKeccakPackedAt (bufBase : Nat) (fields : List PackedField) : EvmStmt :=
  let step (acc : List EvmStmt × Nat) (f : PackedField) : List EvmStmt × Nat :=
    let (stmts, curOff) := acc
    match f with
    | .ascii tag =>
      let bs := asciiBytes tag
      -- Split ASCII tags of <= 32 bytes into one left-aligned 32-byte constant MSTORE!
      let padded := bs ++ List.replicate (32 - bs.length) 0
      let w := bytesToWordBE (padded.take 32)
      (stmts ++ [mstore (pushNat (bufBase + curOff)) (pushWord w)], curOff + bs.length)
    | .b32 e =>
      (stmts ++ [mstore (pushNat (bufBase + curOff)) e], curOff + 32)
    | .b24 e =>
      (stmts ++ [mstore (pushNat (bufBase + curOff)) e], curOff + 24)
    | .b16 e =>
      (stmts ++ [mstore (pushNat (bufBase + curOff)) e], curOff + 16)
    | .addr e =>
      (stmts ++ [mstore (pushNat (bufBase + curOff)) (eShl e (pushNat 96))], curOff + 20)
    | .u128 e =>
      (stmts ++ [mstore (pushNat (bufBase + curOff)) (eShl e (pushNat 128))], curOff + 16)
    | .u64 e =>
      (stmts ++ [mstore (pushNat (bufBase + curOff)) (eShl e (pushNat 192))], curOff + 8)
    | .u32 e =>
      (stmts ++ [mstore (pushNat (bufBase + curOff)) (eShl e (pushNat 224))], curOff + 4)
  let (writes, totalLen) := fields.foldl step ([], 0)
  seqList (writes ++ [eKeccakMem (pushNat bufBase) (pushNat totalLen)])

def eKeccakPacked (fields : List PackedField) : EvmStmt :=
  eKeccakPackedAt 0x0600 fields

/-- Build a 4-byte selector dispatch table (`[(sig, handlerStmt), ...]`), falling back to `fallback`
    when `CALLDATASIZE < 4` or no selector matches. -/
def selectorDispatch (routes : List (String × EvmStmt)) (fallback : EvmStmt) : EvmStmt :=
  let dispatchBody :=
    routes.foldr
      (fun (sig, handler) rest =>
        ifThenElse (eEq (getVar 0) (pushU32 (abiSelector32 sig))) handler rest)
      fallback
  ifThenElse
    (eLt eCalldataSize (pushNat 4))
    fallback
    (seqList [setVar 0 eCallSelector, dispatchBody])

end EvmDsl

end Dreggference.Evm
