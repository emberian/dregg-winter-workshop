-- SPDX-License-Identifier: AGPL-3.0-or-later
import Jaune

/-!
# A structured EVM language, its evaluator and its compiler

1. **Words and hashing** (`Word`, `keccak256Word`, `abiSelector32`, `abiEventTopic`), over
   `Jaune.Bytes.keccak`, which `Jaune.KeccakSpec.Bytes.keccak_eq_fips` ties to FIPS 202.
2. **The language** (`PrimOp`, `HaltOp`, `EvmStmt`, `EvmFn`, `EvmProg`). A program has no `JUMP`,
   `JUMPI` or `PC`. `EvmProg.compile` places the `JUMPDEST`s and the 16-bit `PUSH2` targets, and
   refuses a program that could underflow the stack (`checkStmtStack`), calls a subroutine
   recursively, or exceeds 24,576 bytes.
3. **The evaluator** (`EvmProg.eval`), over `Jaune.CallContext` and `Jaune.Frame.State`: every
   opcode, frame entry, settlement and return is Jaune's own function.
4. **Combinators** (`EvmDsl`): ABI decoders, packed Keccak-256 with a domain tag (`eKeccakPackedAt`),
   storage and transient storage, logs, custom-error reverts and selector dispatch.
-/

namespace Dreggference.Evm

set_option autoImplicit false

/-! ## 1. Words, Byte Codecs & `Jaune` FIPS-202 Keccak-256 -/

abbrev Word := BitVec 256
abbrev Addr := BitVec 160

/-- EIP-170 maximum deployed runtime bytecode size (`24,576` bytes). -/
def maxCodeSize : Nat := 24576

/-- EVM maximum operand stack depth (`1024`). -/
def maxStackDepth : Nat := 1024

/-- Convert a `BitVec 256` word into a `Jaune.U256` (`Jaune.WordRepresentation.decode`). -/
def wordToU256 (w : Word) : Jaune.U256 := Jaune.WordRepresentation.decode w

/-- Convert a `Jaune.U256` into a `BitVec 256` word (`Jaune.WordRepresentation.encode`). -/
def u256ToWord (u : Jaune.U256) : Word := Jaune.WordRepresentation.encode u

/-- Pure-Lean Ethereum Keccak-256 bytes, backed by `Jaune.Bytes.keccak` (FIPS-202 verified). -/
def keccak256Bytes (msg : List UInt8) : List UInt8 :=
  (Jaune.Bytes.keccak msg).toBytes

/-- Pure-Lean Ethereum Keccak-256 as a 256-bit big-endian word (`Jaune.Bytes.keccak`). -/
def keccak256Word (msg : List UInt8) : Word :=
  u256ToWord (Jaune.Bytes.keccak msg)

/-- Direct re-export of `Jaune`'s NIST FIPS-202 equivalence theorem for `Bytes.keccak`. -/
theorem keccak256_eq_fips (msg : List UInt8) :
    Jaune.Bytes.keccak msg = Jaune.Keccak.FIPS.keccak256 msg :=
  Jaune.Bytes.keccak_eq_fips msg

/-- Convert an ASCII / UTF-8 string into raw bytes. -/
def asciiBytes (s : String) : List UInt8 :=
  s.toUTF8.data.toList

/-- Big-endian byte list to `Nat`. -/
def bytesToNatBE (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Big-endian byte list to 256-bit word. -/
def bytesToWordBE (bs : List UInt8) : Word :=
  BitVec.ofNat 256 (bytesToNatBE bs)

/-- Encode `n` into exactly `width` big-endian bytes (truncating modulo `256^width`). -/
def natToBytesBE (width n : Nat) : List UInt8 :=
  let rec go : Nat → Nat → List UInt8 → List UInt8
    | 0, _, acc => acc
    | k + 1, v, acc => go k (v / 256) (UInt8.ofNat (v % 256) :: acc)
  go width n []

/-- Encode a 256-bit word into 32 big-endian bytes. -/
def wordToBytesBE (w : Word) : List UInt8 :=
  natToBytesBE 32 w.toNat

/-- 4-byte Solidity ABI function/error selector `uint32(bytes4(keccak256(sig)))`. -/
def abiSelector32 (sig : String) : UInt32 :=
  let h := keccak256Bytes (asciiBytes sig)
  UInt32.ofNat (bytesToNatBE (h.take 4))

/-- Left-aligned 256-bit word with the 4-byte ABI selector in the top 32 bits (`sel << 224`). -/
def abiSelectorLeftWord (sig : String) : Word :=
  BitVec.ofNat 256 ((abiSelector32 sig).toNat <<< 224)

/-- Full 32-byte Solidity ABI event topic `keccak256(sig)`. -/
def abiEventTopic (sig : String) : Word :=
  keccak256Word (asciiBytes sig)

/-! ## 2. Structured Computed-Jump-Free EVM IR -/

/-- Check whether `op : UInt8` is a valid PC-free, jump-free single-byte `NextOp` byte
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
    -- Ternary -> 1 (ADDMOD, MULMOD)
    | 0x08 | 0x09 => some (3, 1, 3)
    -- Binary -> 1
    | 0x01 | 0x02 | 0x03 | 0x04 | 0x06
    | 0x10 | 0x11 | 0x12 | 0x13 | 0x14
    | 0x16 | 0x17 | 0x18 | 0x1a | 0x1b | 0x1c | 0x1d
    | 0x20 => some (2, 1, 2)
    -- Unary -> 1 (`EXTCODESIZE` `0x3b` included)
    | 0x15 | 0x19 | 0x31 | 0x35 | 0x3b | 0x51 | 0x54 | 0x5c => some (1, 1, 1)
    -- Nullary -> 1
    | 0x30 | 0x33 | 0x34 | 0x36 | 0x3d | 0x42 | 0x46 | 0x47
    | 0x59 | 0x5a | 0x5f => some (0, 1, 0)
    -- Pop 1 -> 0
    | 0x50 => some (1, 0, 1)
    -- Pop 2 -> 0 (MSTORE, MSTORE8, SSTORE, TSTORE)
    | 0x52 | 0x53 | 0x55 | 0x5d => some (2, 0, 2)
    -- Pop 3 -> 0 (CALLDATACOPY, RETURNDATACOPY, MCOPY)
    | 0x37 | 0x3e | 0x5e => some (3, 0, 3)
    -- CALL (7 -> 1), CREATE2 (4 -> 1) & STATICCALL (6 -> 1)
    | 0xf1 => some (7, 1, 7)
    | 0xf5 => some (4, 1, 4)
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

/-- An internal subroutine. It takes and leaves nothing on the operand stack (arguments and results are
in its scratch-memory words), so the return address and the caller's stack stay as they were. -/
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

/-! ## 3. Static Stack-Effect & Non-Recursive Call-DAG Verification -/

def primOpToNextOp : PrimOp → Option Jaune.NextOp
  | .coreOp op =>
    if op == 0x5f then
      some (.push [] (by decide))
    else if isAllowedCoreOp op then
      match Jaune.UInt8.toOpClass op with
      | .plain => (Jaune.UInt8.toPlainOp op).map .plain
      | .message => (Jaune.UInt8.toMessageOp op).map .message
      | _ => none
    else
      none
  | .pushBytes bs =>
    if h : 1 ≤ bs.length ∧ bs.length ≤ 32 then
      some (.push bs h.2)
    else
      none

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
      | none => .error "dead statement after unconditional halt"
      | some hMid => checkStmtStack fnBound s2 hMid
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

/-- Whole-program physical EVM stack peak analysis across the non-recursive subroutine call DAG
    (`W5_08 #5`). Tracks hidden caller words, `PUSH2` jump targets in `ifNz`/`whileNz`, and the
    return PC + callee peak on `callFn`. Returns `(peakPhysicalDepth, exitLocalHeight?)`. -/
def stmtMaxStackDepth (fnPeaks : Array Nat) : EvmStmt → Nat → Nat × Option Nat
  | .skip, h => (h, some h)
  | .prim p, h =>
      match primOpStepStack p h with
      | .ok h' => (Nat.max h h', some h')
      | .error _ => (maxStackDepth + 1, none)
  | .halt _, h => (h, none)
  | .seq s1 s2, h =>
      let (p1, out1) := stmtMaxStackDepth fnPeaks s1 h
      match out1 with
      | none => (p1, none)
      | some hMid =>
          let (p2, out2) := stmtMaxStackDepth fnPeaks s2 hMid
          (Nat.max p1 p2, out2)
  | .ifNz thenS elseS, h =>
      -- `ISZERO` (`h`), `PUSH2 elsePc` (`h + 1`), `JUMPI` (`h - 1`), then branches;
      -- then-branch fallthrough pushes `joinPc` (`ht + 1`) before `JUMP`.
      let (pt, ot) := stmtMaxStackDepth fnPeaks thenS (h - 1)
      let (pe, oe) := stmtMaxStackDepth fnPeaks elseS (h - 1)
      let ptFall := match ot with | some ht => Nat.max pt (ht + 1) | none => pt
      let peak := Nat.max (h + 1) (Nat.max ptFall pe)
      let out := match ot, oe with
        | some ht, _ => some ht
        | none, some he => some he
        | none, none => none
      (peak, out)
  | .whileNz condS bodyS, h =>
      -- `condS` reaches `h + 1`; `ISZERO` (`h + 1`), `PUSH2 exitPc` (`h + 2`), `JUMPI` (`h`),
      -- `bodyS` at `h`, fallthrough `PUSH2 loopPc` (`h + 1`), `JUMP` (`h`).
      let (pc, _) := stmtMaxStackDepth fnPeaks condS h
      let (pb, ob) := stmtMaxStackDepth fnPeaks bodyS h
      let pbFall := match ob with | some hb => Nat.max pb (hb + 1) | none => pb
      (Nat.max (Nat.max pc (h + 2)) pbFall, some h)
  | .callFn idx, h =>
      -- Prologue pushes `retPc` (`h + 1`) and `fnPc` (`h + 2`), `JUMP` (`h + 1`), then callee
      -- runs with `h + 1` hidden words on the physical EVM stack!
      let calleePeak := fnPeaks.getD idx 0
      (Nat.max (h + 2) (h + 1 + calleePeak), some h)

/-- Bottom-up physical stack peak for every subroutine `0 .. fns.size - 1` in DAG order. -/
def computeFnMaxStackPeaks (fns : Array EvmFn) : Array Nat :=
  fns.foldl (fun peaks fn =>
    let (p, _) := stmtMaxStackDepth peaks fn.body 0
    peaks.push p) #[]

/-- Exact worst-case physical EVM stack depth across `prog.main` and every reachable subroutine
    (including hidden caller frames, return PCs, and `PUSH2` glue words). -/
def progMaxStackDepth (prog : EvmProg) : Nat :=
  let fnPeaks := computeFnMaxStackPeaks prog.fns
  (stmtMaxStackDepth fnPeaks prog.main 0).1

/-! ## 4. Direct `Jaune`-Backed Exact-Gas Operational Evaluator (`EvmProg.eval`) -/

/-- Replace the operand stack in a `Jaune.Frame.State`. -/
def setStateStack (s : Jaune.Frame.State) (stk : List Jaune.U256) : Jaune.Frame.State :=
  s.withMachine { s.machine with stack := stk }

/-- Append `hidden` placeholder words beneath the local stack so `Jaune`'s exact `1024`-slot
    overflow checks see the physical stack depth including `[retPc] ++ callerStack`. -/
def padHiddenStack (hidden : Nat) (s : Jaune.Frame.State) : Jaune.Frame.State :=
  setStateStack s (s.machine.stack ++ List.replicate hidden 0)

/-- Strip the trailing `hidden` placeholder words after a `Jaune` step finishes locally. -/
def stripHiddenStack (hidden : Nat) (s : Jaune.Frame.State) : Jaune.Frame.State :=
  setStateStack s (s.machine.stack.take (s.machine.stack.length - hidden))

/-- Outcome of evaluating a structured `EvmStmt` directly over `Jaune.Frame.State`. -/
inductive StmtResult where
  | cont (state : Jaune.Frame.State)
  | halt (res : Except Jaune.Fault Jaune.Frame.Exit)

/-- Execute a single `Jaune.NextOp` (including real multi-frame `CALL`/`STATICCALL` via
    `Jaune.enter`, `Jaune.Frame.run`, `Jaune.settle`, and `Jaune.resumeCaller`). -/
def runNextOpJaune (ctx : Jaune.CallContext) (s : Jaune.Frame.State) (n : Jaune.NextOp) :
    StmtResult :=
  match Jaune.NextOp.step ⟨0, ctx, s⟩ n with
  | .exit e => .halt (.ok e)
  | .next _ s' => .cont s'
  | .spawn child pending _ =>
    let res : Except Jaune.Fault Jaune.Frame.Result :=
      match Jaune.enter child with
      | .done result => result
      | .run cr => Jaune.Frame.run cr >>= Jaune.settle child
    match Jaune.resumeCaller ctx.block.rules child pending res with
    | .error out => .halt out
    | .ok s' => .cont s'

/-- Evaluate one `PrimOp` directly against `Jaune` at hidden stack depth `hidden`. -/
def evalPrimOp (hidden : Nat) (p : PrimOp) (ctx : Jaune.CallContext) (s : Jaune.Frame.State) :
    StmtResult :=
  match primOpToNextOp p with
  | none => .halt (.ok (.halted (.invalidOpcode .none) (padHiddenStack hidden s)))
  | some n =>
    match runNextOpJaune ctx (padHiddenStack hidden s) n with
    | .halt out => .halt out
    | .cont s' => .cont (stripHiddenStack hidden s')

/-- Evaluate one terminal `HaltOp` directly against `Jaune.HaltOp.step`. -/
def evalHaltOp (hidden : Nat) (hop : HaltOp) (ctx : Jaune.CallContext) (s : Jaune.Frame.State) :
    Except Jaune.Fault Jaune.Frame.Exit :=
  let sp := padHiddenStack hidden s
  match hop with
  | .stop     => Jaune.HaltOp.step ctx sp .stop
  | .returnOp => Jaune.HaltOp.step ctx sp .return_
  | .revertOp => Jaune.HaltOp.step ctx sp .revert
  | .invalid  => .ok (.halted (.invalidOpcode .none) sp)

/-- Exact `Jaune` glue step for `ISZERO` (`0x15`). -/
def stepGlueIszero (ctx : Jaune.CallContext) (s : Jaune.Frame.State) :
    Except Jaune.Frame.Exit Jaune.Frame.State :=
  match Jaune.PlainOp.stepCore 0 ctx s .iszero with
  | .error (reason, s') => .error (.halted reason s')
  | .ok s' => .ok s'

/-- Exact `Jaune` glue step for 2-byte `PUSH2` (`0x61`, always enabled on every fork). -/
def stepGluePush2 (s : Jaune.Frame.State) (w : Jaune.U256) :
    Except Jaune.Frame.Exit Jaune.Frame.State :=
  match s.chargeGas Jaune.Gas.veryLow with
  | .error (reason, s') => .error (.halted reason s')
  | .ok s1 =>
    match s1.push w with
    | .error (reason, s') => .error (.halted reason s')
    | .ok s2 => .ok s2

/-- Exact `Jaune` glue step for `JUMPDEST` (`0x5b`, always charges `Gas.jumpdest = 1`). -/
def stepGlueJumpdest (s : Jaune.Frame.State) :
    Except Jaune.Frame.Exit Jaune.Frame.State :=
  match s.chargeGas Jaune.Gas.jumpdest with
  | .error (reason, s') => .error (.halted reason s')
  | .ok s' => .ok s'

/-- Exact `Jaune` glue step for `JUMP` (`0x56`) to a statically verified `JUMPDEST`. -/
def stepGlueJump (s : Jaune.Frame.State) :
    Except Jaune.Frame.Exit Jaune.Frame.State :=
  match s.pop with
  | .error (reason, s') => .error (.halted reason s')
  | .ok (_, s1) =>
    match s1.chargeGas Jaune.Gas.mid with
    | .error (reason, s') => .error (.halted reason s')
    | .ok s2 => .ok s2

/-- Exact `Jaune` glue step for `JUMPI` (`0x57`) to a statically verified `JUMPDEST`;
    returns `(condWord, postState)` where `condWord = 0` falls through and `condWord ≠ 0` jumps. -/
def stepGlueJumpi (s : Jaune.Frame.State) :
    Except Jaune.Frame.Exit (Jaune.U256 × Jaune.Frame.State) :=
  match s.pop with
  | .error (reason, s') => .error (.halted reason s')
  | .ok (_, s1) =>
    match s1.pop with
    | .error (reason, s') => .error (.halted reason s')
    | .ok (cond, s2) =>
      match s2.chargeGas Jaune.Gas.high with
      | .error (reason, s') => .error (.halted reason s')
      | .ok s3 => .ok (cond, s3)

/-- Fuel-bounded structured `whileNz` loop evaluator directly over `Jaune.Frame.State`.
    Each iteration executes `JUMPDEST` (1 gas), so `gasMeasure` strictly decreases each round. -/
def evalWhileLoop (ctx : Jaune.CallContext)
    (evalCond evalBody : Jaune.Frame.State → StmtResult)
    (hidden : Nat) : Nat → Jaune.Frame.State → StmtResult
  | 0, _ => .halt (.error (.internal (.invariant .none)))
  | fuel + 1, sCur =>
    match stepGlueJumpdest (padHiddenStack hidden sCur) with
    | .error e => .halt (.ok e)
    | .ok sJd =>
      match evalCond (stripHiddenStack hidden sJd) with
      | .halt res => .halt res
      | .cont sCond =>
        match stepGlueIszero ctx (padHiddenStack hidden sCond) with
        | .error e => .halt (.ok e)
        | .ok sIz =>
          match stepGluePush2 sIz 0 with
          | .error e => .halt (.ok e)
          | .ok sP2 =>
            match stepGlueJumpi sP2 with
            | .error e => .halt (.ok e)
            | .ok (izCond, sJi) =>
              if izCond = 0 then
                -- `isZero cond = 0` ⇒ original `cond ≠ 0` ⇒ execute loop body and back-edge jump!
                match evalBody (stripHiddenStack hidden sJi) with
                | .halt res => .halt res
                | .cont sAfter =>
                  match stepGluePush2 (padHiddenStack hidden sAfter) 0 with
                  | .error e => .halt (.ok e)
                  | .ok sBackP2 =>
                    match stepGlueJump sBackP2 with
                    | .error e => .halt (.ok e)
                    | .ok sBack =>
                      evalWhileLoop ctx evalCond evalBody hidden fuel (stripHiddenStack hidden sBack)
              else
                -- `isZero cond ≠ 0` ⇒ original `cond = 0` ⇒ jumped to exit `JUMPDEST`!
                match stepGlueJumpdest sJi with
                | .error e => .halt (.ok e)
                | .ok sExit => .cont (stripHiddenStack hidden sExit)

/-- Evaluate structured `EvmStmt` directly against `Jaune` with subroutine call-DAG rank `fnRank`
    and `hidden` items sitting below `s.machine.stack` on the physical EVM operand stack. -/
def evalStmt (fns : Array EvmFn) (ctx : Jaune.CallContext) :
    Nat → EvmStmt → Nat → Jaune.Frame.State → StmtResult
  | _, .skip, _, s => .cont s
  | _, .prim p, hidden, s => evalPrimOp hidden p ctx s
  | _, .halt hop, hidden, s => .halt (evalHaltOp hidden hop ctx s)
  | rank, .seq s1 s2, hidden, s =>
    match evalStmt fns ctx rank s1 hidden s with
    | .halt res => .halt res
    | .cont sMid => evalStmt fns ctx rank s2 hidden sMid
  | rank, .ifNz thenS elseS, hidden, s =>
    match stepGlueIszero ctx (padHiddenStack hidden s) with
    | .error e => .halt (.ok e)
    | .ok sIz =>
      match stepGluePush2 sIz 0 with
      | .error e => .halt (.ok e)
      | .ok sP2 =>
        match stepGlueJumpi sP2 with
        | .error e => .halt (.ok e)
        | .ok (izCond, sJi) =>
          if izCond = 0 then
            -- `isZero cond = 0` ⇒ original `cond ≠ 0` ⇒ THEN branch!
            match evalStmt fns ctx rank thenS hidden (stripHiddenStack hidden sJi) with
            | .halt res => .halt res
            | .cont sThen =>
              match stepGluePush2 (padHiddenStack hidden sThen) 0 with
              | .error e => .halt (.ok e)
              | .ok sJp2 =>
                match stepGlueJump sJp2 with
                | .error e => .halt (.ok e)
                | .ok sJmp =>
                  match stepGlueJumpdest sJmp with
                  | .error e => .halt (.ok e)
                  | .ok sJoin => .cont (stripHiddenStack hidden sJoin)
          else
            -- `isZero cond ≠ 0` ⇒ original `cond = 0` ⇒ ELSE branch!
            match stepGlueJumpdest sJi with
            | .error e => .halt (.ok e)
            | .ok sElse0 =>
              match evalStmt fns ctx rank elseS hidden (stripHiddenStack hidden sElse0) with
              | .halt res => .halt res
              | .cont sElse1 =>
                match stepGlueJumpdest (padHiddenStack hidden sElse1) with
                | .error e => .halt (.ok e)
                | .ok sJoin => .cont (stripHiddenStack hidden sJoin)
  | rank, .whileNz condS bodyS, hidden, s =>
    evalWhileLoop ctx
      (evalStmt fns ctx rank condS hidden)
      (evalStmt fns ctx rank bodyS hidden)
      hidden (s.machine.gasMeasure + 1) s
  | rank, .callFn idx, hidden, s =>
    match rank with
    | 0 => .halt (.error (.internal (.invariant .none)))
    | r + 1 =>
      if idx < r + 1 then
        match fns[idx]? with
        | none => .halt (.error (.internal (.invariant .none)))
        | some fn =>
          -- Prologue: PUSH2 retPc; PUSH2 fnPc; JUMP; (at fnPc) JUMPDEST
          match stepGluePush2 (padHiddenStack hidden s) 0 with
          | .error e => .halt (.ok e)
          | .ok s1 =>
            match stepGluePush2 s1 0 with
            | .error e => .halt (.ok e)
            | .ok s2 =>
              match stepGlueJump s2 with
              | .error e => .halt (.ok e)
              | .ok s3 =>
                match stepGlueJumpdest s3 with
                | .error e => .halt (.ok e)
                | .ok s4 =>
                  let calleeHidden := hidden + 1 + s.machine.stack.length
                  let calleeState := setStateStack s4 []
                  match evalStmt fns ctx idx fn.body calleeHidden calleeState with
                  | .halt res => .halt res
                  | .cont sRet =>
                    -- Epilogue: (at end of fn) JUMP (pops retPc); (at retPc) JUMPDEST
                    match stepGlueJump (padHiddenStack calleeHidden sRet) with
                    | .error e => .halt (.ok e)
                    | .ok s5 =>
                      match stepGlueJumpdest s5 with
                      | .error e => .halt (.ok e)
                      | .ok s6 =>
                        .cont (setStateStack s6 s.machine.stack)
      else
        .halt (.error (.internal (.invariant .none)))

/-- Evaluate a complete `EvmProg` directly over `Jaune.CallContext` and `Jaune.Frame.State`.
    On normal fallthrough of `prog.main`, executes the trailing `0x00` (`STOP`, 0 gas). -/
def EvmProg.eval (prog : EvmProg) (ctx : Jaune.CallContext) (s : Jaune.Frame.State) :
    Except Jaune.Fault Jaune.Frame.Exit :=
  match evalStmt prog.fns ctx prog.fns.size prog.main 0 s with
  | .halt res => res
  | .cont s' => Jaune.HaltOp.step ctx s' .stop

/-! ## 5. Verified Bytecode Compiler (`EvmProg.compile`) -/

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
    2. Whole-program physical EVM stack depth bound (`progMaxStackDepth prog ≤ maxStackDepth = 1024`,
       including hidden caller frames, return PCs, and nested calls, `W5_08 #5`);
    3. EIP-170 deployed runtime bytecode cap (`≤ 24,576` bytes, guaranteeing all `PUSH2` jump
       targets fit strictly inside `16` bits `< 65,536`). -/
def EvmProg.compile (prog : EvmProg) : Except String ByteArray := do
  let _ ← checkProgValid prog
  let peak := progMaxStackDepth prog
  if maxStackDepth < peak then
    .error s!"EVM max stack depth exceeded: {peak} > {maxStackDepth}"
  else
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
    (`PUSH2 len; DUP1; PUSH2 11; PUSH0; CODECOPY; PUSH0; RETURN ++ runtime`). -/
def wrapCreationBytecode (runtime : ByteArray) : Except String ByteArray :=
  if maxCodeSize < runtime.size then
    .error s!"runtime exceeds EIP-170 limit: {runtime.size}"
  else
    let hdr : List UInt8 :=
      encodePush2 runtime.size ++ [0x80] ++ encodePush2 11 ++ [0x5f, 0x39, 0x5f, 0xf3]
    .ok (ByteArray.mk (hdr ++ runtime.data.toList).toArray)

/-! ## 6. Typed High-Level Combinator & Canonical ABI Layer (`EvmDsl`) -/

namespace EvmDsl

/-- Bytes in the minimal big-endian encoding of `n`, at least one. -/
def byteWidth : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n => if n < 256 then 1 else 1 + byteWidth fuel (n / 256)

/-- `PUSH1..PUSH32` of `n` at its minimal width. -/
def pushMin (n : Nat) : EvmStmt :=
  .prim (.pushBytes (natToBytesBE (Nat.min 32 (byteWidth 32 n)) n))

/-- Divide `n` by `2^k` for each listed `k` in turn that divides what is left: the quotient and
    the total exponent. -/
def dropZeros : List Nat → Nat → Nat × Nat
  | [], n => (n, 0)
  | k :: ks, n =>
      if n % 2 ^ k = 0 then ((dropZeros ks (n / 2 ^ k)).1, (dropZeros ks (n / 2 ^ k)).2 + k)
      else dropZeros ks n

/-- `(m, s)` with `n = m * 2^s` when `PUSH m; PUSH1 s; SHL` is shorter than the plain push of `n`
    (a selector or an ASCII tag aligned left in its word, a high mask). It costs 6 more gas a use. -/
def shiftSplit (n : Nat) : Option (Nat × Nat) :=
  if byteWidth 32 n ≤ 4 then none
  else
    let r := dropZeros [128, 64, 32, 16, 8, 4, 2, 1] n
    if byteWidth 32 r.1 + 3 < byteWidth 32 n then some r else none

/-- Shortest constant push: `PUSH0` for `0`, `PUSH m; PUSH1 s; SHL` where `shiftSplit` finds one,
    `PUSH1..PUSH32` otherwise. -/
def pushWord (w : Word) : EvmStmt :=
  if w == 0#256 then
    .prim (.coreOp 0x5f)
  else
    match shiftSplit w.toNat with
    | none => pushMin w.toNat
    | some (m, s) => .seq (pushMin m) (.seq (pushMin s) (.prim (.coreOp 0x1b)))

theorem dropZeros_mul : ∀ (ks : List Nat) (n : Nat),
    (dropZeros ks n).1 * 2 ^ (dropZeros ks n).2 = n
  | [], n => by simp [dropZeros]
  | k :: ks, n => by
    unfold dropZeros
    split
    · rename_i h
      show (dropZeros ks (n / 2 ^ k)).1 * 2 ^ ((dropZeros ks (n / 2 ^ k)).2 + k) = n
      rw [Nat.pow_add, ← Nat.mul_assoc, dropZeros_mul ks (n / 2 ^ k),
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
    · exact dropZeros_mul ks n

theorem dropZeros_le : ∀ (ks : List Nat) (n : Nat), (dropZeros ks n).2 ≤ ks.sum
  | [], _ => Nat.le_refl _
  | k :: ks, n => by
    unfold dropZeros
    rw [List.sum_cons]
    split
    · have := dropZeros_le ks (n / 2 ^ k)
      show (dropZeros ks (n / 2 ^ k)).2 + k ≤ _
      omega
    · have := dropZeros_le ks n
      omega

theorem shiftSplit_some {n m s : Nat} (h : shiftSplit n = some (m, s)) :
    m * 2 ^ s = n ∧ s < 256 := by
  unfold shiftSplit at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · have e := Option.some.inj h
      have hm := dropZeros_mul [128, 64, 32, 16, 8, 4, 2, 1] n
      have hs := dropZeros_le [128, 64, 32, 16, 8, 4, 2, 1] n
      rw [e] at hm hs
      exact ⟨hm, Nat.lt_succ_of_le hs⟩
    · cases h

/-- The three forms of `pushWord w`. -/
theorem pushWord_cases (w : Word) :
    (w = 0#256 ∧ pushWord w = .prim (.coreOp 0x5f)) ∨
    (w ≠ 0#256 ∧ pushWord w = pushMin w.toNat) ∨
    (∃ m s, m * 2 ^ s = w.toNat ∧ s < 256 ∧
      pushWord w = .seq (pushMin m) (.seq (pushMin s) (.prim (.coreOp 0x1b)))) := by
  by_cases h : w = 0#256
  · exact .inl ⟨h, by simp [pushWord, h]⟩
  · have hb : (w == 0#256) = false := beq_false_of_ne h
    cases hs : shiftSplit w.toNat with
    | none => exact .inr (.inl ⟨h, by simp [pushWord, hb, hs]⟩)
    | some r =>
      obtain ⟨m, s⟩ := r
      exact .inr (.inr ⟨m, s, (shiftSplit_some hs).1, (shiftSplit_some hs).2, by
        simp [pushWord, hb, hs]⟩)

theorem natToBytesBE_go_length : ∀ (k v : Nat) (acc : List UInt8),
    (natToBytesBE.go k v acc).length = k + acc.length
  | 0, _, acc => by simp [natToBytesBE.go]
  | k + 1, v, acc => by
    simp only [natToBytesBE.go, natToBytesBE_go_length k, List.length_cons]; omega

theorem byteWidth_pos : ∀ (fuel n : Nat), 1 ≤ byteWidth fuel n
  | 0, _ => by simp [byteWidth]
  | fuel + 1, n => by unfold byteWidth; split <;> omega

/-- The bytes `pushMin n` carries are a legal `PUSH1..PUSH32` immediate. -/
theorem pushMin_length (n : Nat) :
    1 ≤ (natToBytesBE (Nat.min 32 (byteWidth 32 n)) n).length ∧
      (natToBytesBE (Nat.min 32 (byteWidth 32 n)) n).length ≤ 32 := by
  simp only [natToBytesBE, natToBytesBE_go_length, List.length_nil, Nat.add_zero]
  exact ⟨Nat.le_min.mpr ⟨by omega, byteWidth_pos 32 n⟩, Nat.min_le_left _ _⟩

/-- The word a constant push leaves on the stack. -/
def pushVal : EvmStmt → Jaune.U256
  | .prim (.pushBytes bs) => Jaune.Bytes.toU256 bs
  | .seq (.prim (.pushBytes m)) (.seq (.prim (.pushBytes s)) _) =>
      Jaune.Bytes.toU256 m <<< (Jaune.Bytes.toU256 s).toNat
  | _ => 0

def pushNat (n : Nat) : EvmStmt :=
  pushWord (BitVec.ofNat 256 n)

def pushU32 (x : UInt32) : EvmStmt :=
  pushNat x.toNat

def seqList : List EvmStmt → EvmStmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (seqList rest)

/-- Binary operator helper: evaluates `rhs` first (`s1`), then `lhs` (`s0`), then `op`. -/
def binOp (op : UInt8) (lhs rhs : EvmStmt) : EvmStmt :=
  seqList [rhs, lhs, .prim (.coreOp op)]

def unOp (op : UInt8) (arg : EvmStmt) : EvmStmt :=
  .seq arg (.prim (.coreOp op))

def eAdd (a b : EvmStmt) : EvmStmt := binOp 0x01 a b
def eMul (a b : EvmStmt) : EvmStmt := binOp 0x02 a b
def eSub (a b : EvmStmt) : EvmStmt := binOp 0x03 a b
def eDiv (a b : EvmStmt) : EvmStmt := binOp 0x04 a b
def eMod (a b : EvmStmt) : EvmStmt := binOp 0x06 a b
/-- Native 8-gas `ADDMOD(a, b, m) = (a + b) mod m` (`0x08`). -/
def eAddMod (a b m : EvmStmt) : EvmStmt := seqList [m, b, a, .prim (.coreOp 0x08)]
/-- Native 8-gas `MULMOD(a, b, m) = (a * b) mod m` (`0x09`). -/
def eMulMod (a b m : EvmStmt) : EvmStmt := seqList [m, b, a, .prim (.coreOp 0x09)]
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
def eExtCodeSize (a : EvmStmt) : EvmStmt := unOp 0x3b a
/-- `CREATE2` (`0xf5`): pops `value, offset, size, salt` and pushes the new address (`0` on failure). -/
def eCreate2 (value off size salt : EvmStmt) : EvmStmt :=
  seqList [salt, size, off, value, .prim (.coreOp 0xf5)]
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

/-- Emit `LOG{1 + indexedTopics.length}` with `dataWords` ABI-encoded in scratch buffer `0x0c00`. -/
def emitEvent (eventSig : String) (indexedTopics : List EvmStmt) (dataWords : List EvmStmt) : EvmStmt :=
  let writes := (dataWords.zipIdx).map fun (w, i) => mstore (pushNat (0x0c00 + 32 * i)) w
  let allTopics := pushWord (abiEventTopic eventSig) :: indexedTopics
  let pushTopicsRev := allTopics.reverse
  let logOpcode : UInt8 := UInt8.ofNat (0xa0 + allTopics.length)
  seqList (writes ++ pushTopicsRev ++ [pushNat (32 * dataWords.length), pushNat 0x0c00, .prim (.coreOp logOpcode)])

/-! ### Canonical ABI Calldata Decoding (Dirty Padding Bit `REVERT` Guards) -/

/-- Require `CALLDATASIZE >= minBytes`, reverting if calldata is truncated. -/
def requireCalldataMin (minBytes : Nat) : EvmStmt :=
  require (eGe eCalldataSize (pushNat minBytes)) "InvalidTerms()"

/-- Decode a right-aligned unsigned `bits`-bit ABI word (`bits ∈ {8,16,24,32,48,64,128,160}`) from
    calldata at `off` into variable `dstSlot`, immediately `REVERT`ing if any upper `(256 - bits)`
    bits are dirty (`(val >>> bits) != 0`). -/
def decodeAbiUintToVar (bits : Nat) (off : EvmStmt) (dstSlot : Nat) : EvmStmt :=
  seqList [
    setVar dstSlot (eCalldataLoad off),
    unlessDo (eIsZero (eShr (getVar dstSlot) (pushNat bits))) (revertErr "InvalidTerms()")
  ]

def decodeAbiBytes32ToVar (off : EvmStmt) (dstSlot : Nat) : EvmStmt :=
  setVar dstSlot (eCalldataLoad off)

/-- Decode a left-aligned `bytesK` (`K ∈ {16, 24}`) ABI word from calldata at `off` into `dstSlot`,
    immediately `REVERT`ing if any lower `(256 - 8*K)` padding bits are dirty. -/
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

/-- Exact packed byte length of a `PackedField`. -/
def PackedField.byteLen : PackedField → Nat
  | .ascii tag => (asciiBytes tag).length
  | .b32 _     => 32
  | .b24 _     => 24
  | .b16 _     => 16
  | .addr _    => 20
  | .u128 _    => 16
  | .u64 _     => 8
  | .u32 _     => 4

/-- Exact total packed byte length of a list of `PackedField`s. -/
def packedFieldsByteLen (fields : List PackedField) : Nat :=
  fields.foldl (fun acc f => acc + f.byteLen) 0

/-- Emit exact 32-byte big-endian `MSTORE` chunks covering every byte of `bs` without silent
    truncation or stale hashed memory gaps (`W5_08 #3`). For `1 ≤ bs.length ≤ 32`, emits one
    identical 32-byte `MSTORE`; for `bs.length > 32`, emits consecutive chunks at `base, base+32, ...`. -/
def writeAsciiChunksAux : Nat → Nat → List UInt8 → List EvmStmt
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, base, bs =>
      let chunk := bs.take 32
      let padded := chunk ++ List.replicate (32 - chunk.length) 0
      let w := bytesToWordBE padded
      mstore (pushNat base) (pushWord w) ::
        writeAsciiChunksAux fuel (base + 32) (bs.drop 32)

/-- Pack a list of `PackedField`s sequentially into scratch memory starting at `bufBase`
    and push their exact `KECCAK256` digest onto the operand stack. Uses `O(n)` prepend+reverse
    accumulation (`W5_08 #11`) and multi-word ASCII chunking (`W5_08 #3`). -/
def eKeccakPackedAt (bufBase : Nat) (fields : List PackedField) : EvmStmt :=
  let step (acc : List EvmStmt × Nat) (f : PackedField) : List EvmStmt × Nat :=
    let (revStmts, curOff) := acc
    match f with
    | .ascii tag =>
      let bs := asciiBytes tag
      let chunks := writeAsciiChunksAux bs.length (bufBase + curOff) bs
      (chunks.reverse ++ revStmts, curOff + bs.length)
    | .b32 e =>
      (mstore (pushNat (bufBase + curOff)) e :: revStmts, curOff + 32)
    | .b24 e =>
      (mstore (pushNat (bufBase + curOff)) e :: revStmts, curOff + 24)
    | .b16 e =>
      (mstore (pushNat (bufBase + curOff)) e :: revStmts, curOff + 16)
    | .addr e =>
      (mstore (pushNat (bufBase + curOff)) (eShl e (pushNat 96)) :: revStmts, curOff + 20)
    | .u128 e =>
      (mstore (pushNat (bufBase + curOff)) (eShl e (pushNat 128)) :: revStmts, curOff + 16)
    | .u64 e =>
      (mstore (pushNat (bufBase + curOff)) (eShl e (pushNat 192)) :: revStmts, curOff + 8)
    | .u32 e =>
      (mstore (pushNat (bufBase + curOff)) (eShl e (pushNat 224)) :: revStmts, curOff + 4)
  let (revWrites, totalLen) := fields.foldl step ([], 0)
  seqList (revWrites.reverse ++ [eKeccakMem (pushNat bufBase) (pushNat totalLen)])

def eKeccakPacked (fields : List PackedField) : EvmStmt :=
  eKeccakPackedAt 0x0600 fields

/-- Balanced binary tree repeating `s` exactly `2^k` times (depth `k`, avoiding deep linear ASTs). -/
def repeatPow2 : Nat → EvmStmt → EvmStmt
  | 0, s => s
  | k + 1, s =>
      let half := repeatPow2 k s
      .seq half half

/-- The limits of two checks. `.ascii` tags of 0, 1, 31, 32, 33, 63 and 64 bytes emit 0, 1, 1, 1, 2, 2
and 2 `MSTORE`s. A program that reaches stack depth 1024 compiles; one that reaches 1025, by pushes or
by a 512-word caller of a 512-word subroutine with its return address, is refused. -/
theorem dsl_ascii_chunks_and_max_stack_depth_teeth :
    (writeAsciiChunksAux 0 0x0600 (List.replicate 0 0x41)).length = 0 ∧
    (writeAsciiChunksAux 1 0x0600 (List.replicate 1 0x41)).length = 1 ∧
    (writeAsciiChunksAux 31 0x0600 (List.replicate 31 0x41)).length = 1 ∧
    (writeAsciiChunksAux 32 0x0600 (List.replicate 32 0x41)).length = 1 ∧
    (writeAsciiChunksAux 33 0x0600 (List.replicate 33 0x41)).length = 2 ∧
    (writeAsciiChunksAux 63 0x0600 (List.replicate 63 0x41)).length = 2 ∧
    (writeAsciiChunksAux 64 0x0600 (List.replicate 64 0x41)).length = 2 ∧
    (let push512 := repeatPow2 9 (pushNat 0)
     let pop512  := repeatPow2 9 (.prim (.coreOp 0x50))
     let push1024 := repeatPow2 10 (pushNat 0)
     let p1024 : EvmProg := { fns := #[], main := push1024 }
     let p1025 : EvmProg := { fns := #[], main := .seq push1024 (pushNat 0) }
     let pNestedOver : EvmProg :=
       { fns := #[{ name := "deep", body := .seq push512 pop512 }]
         main := seqList [push512, .callFn 0, pop512] }
     progMaxStackDepth p1024 = 1024 ∧
     p1024.compile.isOk = true ∧
     progMaxStackDepth p1025 = 1025 ∧
     p1025.compile.isOk = false ∧
     progMaxStackDepth pNestedOver = 1025 ∧
     pNestedOver.compile.isOk = false) := by
  decide +kernel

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
