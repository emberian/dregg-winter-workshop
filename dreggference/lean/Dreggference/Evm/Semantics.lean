-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Keccak256

/-!
# Zero-Mathlib Cancun/Osaka EVM Operational Semantics (`Dreggference.Evm.Semantics`)

Executable, kernel-reducible Cancun/Osaka EVM operational semantics covering the complete
pure-Keccak vault & optimistic-ZK bridge instruction set (Shanghai EIP-3855 `PUSH0`, Cancun
EIP-1153 transient storage `TLOAD`/`TSTORE`, Cancun EIP-5656 `MCOPY`, Yellow Paper quadratic
memory expansion, structural push-immediate-skipping `validJumpDests`, `LOG0..LOG4`, and
bounded-depth open-world `CALL` / `STATICCALL` with atomic frame rollback).
-/

namespace Dreggference.Evm

set_option autoImplicit false

/-! ## 1. World State, Call Environment, and Machine State -/

structure EvmLog where
  addr   : Addr
  topics : List Word
  data   : ByteArray
  deriving DecidableEq

structure WorldState where
  balances : Addr → Word
  storage  : Addr → Word → Word
  tstorage : Addr → Word → Word
  code     : Addr → ByteArray
  logs     : List EvmLog

namespace WorldState

def empty : WorldState where
  balances := fun _ => 0#256
  storage  := fun _ _ => 0#256
  tstorage := fun _ _ => 0#256
  code     := fun _ => ByteArray.empty
  logs     := []

def setStorage (w : WorldState) (a : Addr) (k v : Word) : WorldState :=
  { w with storage := fun a' k' => if a' == a && k' == k then v else w.storage a' k' }

def setTStorage (w : WorldState) (a : Addr) (k v : Word) : WorldState :=
  { w with tstorage := fun a' k' => if a' == a && k' == k then v else w.tstorage a' k' }

def setCode (w : WorldState) (a : Addr) (c : ByteArray) : WorldState :=
  { w with code := fun a' => if a' == a then c else w.code a' }

def setBalance (w : WorldState) (a : Addr) (v : Word) : WorldState :=
  { w with balances := fun a' => if a' == a then v else w.balances a' }

def transferEth (w : WorldState) (src dst : Addr) (val : Word) : Option WorldState :=
  if val == 0#256 then
    some w
  else if (w.balances src).toNat < val.toNat then
    none
  else if src == dst then
    some w
  else
    let srcBal' := BitVec.ofNat 256 ((w.balances src).toNat - val.toNat)
    let dstBal' := BitVec.ofNat 256 ((w.balances dst).toNat + val.toNat)
    some ((w.setBalance src srcBal').setBalance dst dstBal')

def appendLog (w : WorldState) (lg : EvmLog) : WorldState :=
  { w with logs := w.logs ++ [lg] }

def wipeTransient (w : WorldState) : WorldState :=
  { w with tstorage := fun _ _ => 0#256 }

end WorldState

structure CallEnv where
  self      : Addr
  caller    : Addr
  callvalue : Word
  calldata  : ByteArray
  timestamp : UInt64
  chainId   : UInt64
  isStatic  : Bool

structure CoreState where
  stack       : List Word
  mem         : ByteArray
  activeWords : Nat
  gas         : Nat
  returndata  : ByteArray

structure MachineState where
  pc   : Nat
  core : CoreState

namespace MachineState

def init (gas : Nat) : MachineState where
  pc := 0
  core := {
    stack := []
    mem := ByteArray.empty
    activeWords := 0
    gas := gas
    returndata := ByteArray.empty
  }

end MachineState

inductive FrameResult where
  | returnOut (world : WorldState) (ret : ByteArray) (remGas : Nat)
  | revertOut (ret : ByteArray) (remGas : Nat)
  | trap
  deriving Inhabited

inductive StepOutcome where
  | cont (world : WorldState) (ms : MachineState)
  | halt (res : FrameResult)

abbrev SubCallFn := ByteArray → CallEnv → WorldState → Nat → FrameResult

/-! ## 2. Gas Formulas, Memory Expansion, and Structural `validJumpDests` -/

def maxStackDepth : Nat := 1024
def maxCallDepth  : Nat := 1024
def maxCodeSize   : Nat := 24576

def ceilWords (bytes : Nat) : Nat := (bytes + 31) / 32
def memGasCost (words : Nat) : Nat := 3 * words + (words * words) / 512

def expandMem1 (curWords offset size : Nat) : Nat × Nat :=
  if size == 0 then (curWords, 0)
  else
    let nextWords := Nat.max curWords (ceilWords (offset + size))
    (nextWords, memGasCost nextWords - memGasCost curWords)

def expandMem2 (curWords off1 sz1 off2 sz2 : Nat) : Nat × Nat :=
  let (w1, g1) := expandMem1 curWords off1 sz1
  let (w2, g2) := expandMem1 w1 off2 sz2
  (w2, g1 + g2)

def eip150GasCap (avail : Nat) : Nat := avail - avail / 64

def readByteZeroPad (ba : ByteArray) (idx : Nat) : UInt8 :=
  if idx < ba.size then ba.get! idx else 0

def readSliceZeroPad (ba : ByteArray) (off len : Nat) : List UInt8 :=
  (List.range len).map fun i => readByteZeroPad ba (off + i)

def readWordZeroPad (ba : ByteArray) (off : Nat) : Word :=
  bytesToWordBE (readSliceZeroPad ba off 32)

def ensureMemSize (ba : ByteArray) (targetSize : Nat) : ByteArray :=
  if targetSize ≤ ba.size then ba
  else ba ++ ByteArray.mk (Array.replicate (targetSize - ba.size) 0)

def writeMemBytes (mem : ByteArray) (dstOff : Nat) (bs : List UInt8) : ByteArray :=
  match bs with
  | [] => mem
  | _ =>
    let mem1 := ensureMemSize mem (dstOff + bs.length)
    (bs.zipIdx).foldl (fun acc (b, i) => acc.set! (dstOff + i) b) mem1

def writeMemWord (mem : ByteArray) (dstOff : Nat) (w : Word) : ByteArray :=
  writeMemBytes mem dstOff (wordToBytesBE w)

def swapStackTop (k : Nat) (xs : List Word) : Option (List Word) :=
  match xs with
  | [] => none
  | top :: rest =>
    if k == 0 then some (top :: rest)
    else
      let idx := k - 1
      match rest[idx]? with
      | none => none
      | some target => some (target :: rest.set idx top)

/-- Structural push-data-skipping well-formedness check (`skip` remaining immediate bytes). -/
def wfCodeAux : Nat → List UInt8 → Bool
  | 0, [] => true
  | _ + 1, [] => false
  | s + 1, _ :: rest => wfCodeAux s rest
  | 0, b :: rest =>
      if 0x60 ≤ b && b ≤ 0x7f then
        wfCodeAux (b - 0x5f).toNat rest
      else
        wfCodeAux 0 rest

def wfCode (bs : List UInt8) : Bool :=
  wfCodeAux 0 bs

/-- Structural `JUMPDEST` scanner skipping `PUSH1..PUSH32` immediate bytes (`0` `WellFounded.fix`). -/
def scanJumpDestsAux : Nat → List UInt8 → List Bool
  | _, [] => []
  | s + 1, _ :: rest => false :: scanJumpDestsAux s rest
  | 0, b :: rest =>
      if b == 0x5b then
        true :: scanJumpDestsAux 0 rest
      else if 0x60 ≤ b && b ≤ 0x7f then
        false :: scanJumpDestsAux (b - 0x5f).toNat rest
      else
        false :: scanJumpDestsAux 0 rest

def scanJumpDestsList (bs : List UInt8) : List Bool :=
  scanJumpDestsAux 0 bs

def scanJumpDests (code : ByteArray) : Array Bool :=
  (scanJumpDestsList code.data.toList).toArray

def isValidJumpDest (jd : Array Bool) (dest : Nat) : Bool :=
  jd.getD dest false

private theorem scanJumpDestsAux_length (bs : List UInt8) :
    ∀ (s : Nat), (scanJumpDestsAux s bs).length = bs.length := by
  induction bs with
  | nil => intro s; rfl
  | cons b rest ih =>
    intro s
    cases s with
    | succ s' => simp [scanJumpDestsAux, ih]
    | zero =>
      unfold scanJumpDestsAux
      split
      · simp [ih]
      · split <;> simp [ih]

theorem scanJumpDestsList_length (bs : List UInt8) :
    (scanJumpDestsList bs).length = bs.length :=
  scanJumpDestsAux_length bs 0

private theorem wfCodeAux_append (a : List UInt8) :
    ∀ (s : Nat) (b : List UInt8),
      wfCodeAux s a = true →
      wfCodeAux s (a ++ b) = wfCodeAux 0 b ∧
      scanJumpDestsAux s (a ++ b) = scanJumpDestsAux s a ++ scanJumpDestsAux 0 b := by
  induction a with
  | nil =>
    intro s b ha
    cases s with
    | zero => exact ⟨rfl, rfl⟩
    | succ _ => cases ha
  | cons x rest ih =>
    intro s b ha
    cases s with
    | succ s' =>
      simp only [wfCodeAux, scanJumpDestsAux, List.cons_append] at ha ⊢
      obtain ⟨h1, h2⟩ := ih s' b ha
      exact ⟨h1, by rw [h2]⟩
    | zero =>
      simp only [wfCodeAux, scanJumpDestsAux, List.cons_append] at ha ⊢
      by_cases h5b : (x == 0x5b) = true
      · have hNotPush : (0x60 ≤ x && x ≤ 0x7f) = false := by
          have hx : x = 0x5b := beq_iff_eq.mp h5b; subst hx; rfl
        simp only [hNotPush, Bool.false_eq_true, ↓reduceIte, h5b] at ha ⊢
        obtain ⟨h1, h2⟩ := ih 0 b ha
        exact ⟨h1, by rw [h2]; rfl⟩
      · simp only [h5b, Bool.false_eq_true, ↓reduceIte]
        by_cases hPush : (0x60 ≤ x && x ≤ 0x7f) = true
        · simp only [hPush, ↓reduceIte] at ha ⊢
          obtain ⟨h1, h2⟩ := ih (x - 0x5f).toNat b ha
          exact ⟨h1, by rw [h2]; rfl⟩
        · simp only [hPush, Bool.false_eq_true, ↓reduceIte] at ha ⊢
          obtain ⟨h1, h2⟩ := ih 0 b ha
          exact ⟨h1, by rw [h2]; rfl⟩

theorem wfCode_append {a b : List UInt8} (ha : wfCode a = true) (hb : wfCode b = true) :
    wfCode (a ++ b) = true := by
  unfold wfCode at *
  rw [(wfCodeAux_append a 0 b ha).1]
  exact hb

theorem scanJumpDestsList_append {a : List UInt8} (ha : wfCode a = true) (b : List UInt8) :
    scanJumpDestsList (a ++ b) = scanJumpDestsList a ++ scanJumpDestsList b :=
  (wfCodeAux_append a 0 b ha).2

theorem push_imm_0x5b_not_validJumpDest :
    scanJumpDestsList [0x60, 0x5b, 0x5b] = [false, false, true] := by
  decide

/-! ## 3. Core Cancun/Osaka Opcode Execution (`execCoreOpcode` & `evmStep`) -/

def boolWord (b : Bool) : Word := if b then 1#256 else 0#256

def pushWordCap (cap : Nat) (v : Word) (cost : Nat) (cs : CoreState) : Option CoreState :=
  if cost ≤ cs.gas && cs.stack.length < cap then
    some { cs with stack := v :: cs.stack, gas := cs.gas - cost }
  else none

def binPureOp (cost : Nat) (f : Word → Word → Word) (w : WorldState) (cs : CoreState) :
    Option (WorldState × CoreState) :=
  match cs.stack with
  | a :: b :: r => if cost ≤ cs.gas then some (w, { cs with stack := f a b :: r, gas := cs.gas - cost }) else none
  | _ => none

def unPureOp (cost : Nat) (f : Word → Word) (w : WorldState) (cs : CoreState) :
    Option (WorldState × CoreState) :=
  match cs.stack with
  | a :: r => if cost ≤ cs.gas then some (w, { cs with stack := f a :: r, gas := cs.gas - cost }) else none
  | _ => none

def execMessageCall (subExec : Option SubCallFn) (isStaticCall : Bool)
    (gasArg addrW val argsOffW argsSzW retOffW retSzW : Word) (restStack : List Word)
    (env : CallEnv) (w : WorldState) (cs : CoreState) : Option (WorldState × CoreState) :=
  let hasVal := !isStaticCall && (val != 0#256)
  if hasVal && env.isStatic then
    none
  else
    let argsOff := argsOffW.toNat
    let argsSz  := argsSzW.toNat
    let retOff  := retOffW.toNat
    let retSz   := retSzW.toNat
    let memExp  := expandMem2 cs.activeWords argsOff argsSz retOff retSz
    let newWords := memExp.1
    let expGas   := memExp.2
    let valGas := if hasVal then 9000 else 0
    let baseGas := 100 + valGas + expGas
    if cs.gas < baseGas then
      none
    else
      let remAfterBase := cs.gas - baseGas
      let fwd := Nat.min gasArg.toNat (eip150GasCap remAfterBase)
      let stipend := if hasVal then 2300 else 0
      let toAddr := wordToAddr addrW
      let argsBytes := ByteArray.mk (readSliceZeroPad cs.mem argsOff argsSz).toArray
      let memExpanded := if newWords == 0 then cs.mem else ensureMemSize cs.mem (32 * newWords)
      let effVal := if isStaticCall then 0#256 else val
      match subExec, w.transferEth env.self toAddr effVal with
      | some subFn, some wTransferred =>
        let childEnv : CallEnv := {
          self      := toAddr
          caller    := env.self
          callvalue := effVal
          calldata  := argsBytes
          timestamp := env.timestamp
          chainId   := env.chainId
          isStatic  := env.isStatic || isStaticCall
        }
        let childGas := fwd + stipend
        match subFn (wTransferred.code toAddr) childEnv wTransferred childGas with
        | .returnOut wChild ret childRem =>
          let refund := Nat.min childRem childGas
          let copyLen := Nat.min retSz ret.size
          let memOut := writeMemBytes memExpanded retOff ((ret.toList).take copyLen)
          some (wChild, {
            stack       := 1#256 :: restStack
            mem         := memOut
            activeWords := newWords
            gas         := (remAfterBase - fwd) + refund
            returndata  := ret
          })
        | .revertOut ret childRem =>
          let refund := Nat.min childRem childGas
          let copyLen := Nat.min retSz ret.size
          let memOut := writeMemBytes memExpanded retOff ((ret.toList).take copyLen)
          some (w, {
            stack       := 0#256 :: restStack
            mem         := memOut
            activeWords := newWords
            gas         := (remAfterBase - fwd) + refund
            returndata  := ret
          })
        | .trap =>
          some (w, {
            stack       := 0#256 :: restStack
            mem         := memExpanded
            activeWords := newWords
            gas         := remAfterBase - fwd
            returndata  := ByteArray.empty
          })
      | _, _ =>
        some (w, {
          stack       := 0#256 :: restStack
          mem         := memExpanded
          activeWords := newWords
          gas         := remAfterBase
          returndata  := ByteArray.empty
        })

def execCoreOpcode (subExec : Option SubCallFn) (stackCap : Nat) (op : UInt8)
    (env : CallEnv) (w : WorldState) (cs : CoreState) : Option (WorldState × CoreState) :=
  if 0x80 ≤ op && op ≤ 0x8f then
    match cs.stack[(op - 0x80).toNat]? with
    | none => none
    | some v => (pushWordCap stackCap v 3 cs).map (w, ·)
  else if 0x90 ≤ op && op ≤ 0x9f then
    if 3 ≤ cs.gas then
      (swapStackTop (op - 0x8f).toNat cs.stack).map (fun stk' => (w, { cs with stack := stk', gas := cs.gas - 3 }))
    else none
  else if 0xa0 ≤ op && op ≤ 0xa4 then
    if env.isStatic then none
    else
      let n := (op - 0xa0).toNat
      match cs.stack with
      | offW :: szW :: rest =>
        if rest.length < n then none
        else
          let off := offW.toNat
          let sz  := szW.toNat
          let (newWords, expGas) := expandMem1 cs.activeWords off sz
          let cost := 375 + 375 * n + 8 * sz + expGas
          if cs.gas < cost then none
          else
            let data := ByteArray.mk (readSliceZeroPad cs.mem off sz).toArray
            let w' := w.appendLog { addr := env.self, topics := rest.take n, data := data }
            some (w', { cs with stack := rest.drop n, activeWords := newWords, gas := cs.gas - cost })
      | _ => none
  else
    match op.toNat with
    | 0x01 => binPureOp 3 (· + ·) w cs
    | 0x02 => binPureOp 5 (· * ·) w cs
    | 0x03 => binPureOp 3 (· - ·) w cs
    | 0x04 => binPureOp 5 (fun a b => if b == 0#256 then 0#256 else a / b) w cs
    | 0x06 => binPureOp 5 (fun a b => if b == 0#256 then 0#256 else a % b) w cs
    | 0x10 => binPureOp 3 (fun a b => boolWord (a < b)) w cs
    | 0x11 => binPureOp 3 (fun a b => boolWord (b < a)) w cs
    | 0x12 => binPureOp 3 (fun a b => boolWord (a.slt b)) w cs
    | 0x13 => binPureOp 3 (fun a b => boolWord (b.slt a)) w cs
    | 0x14 => binPureOp 3 (fun a b => boolWord (a == b)) w cs
    | 0x15 => unPureOp 3 (fun a => boolWord (a == 0#256)) w cs
    | 0x16 => binPureOp 3 (· &&& ·) w cs
    | 0x17 => binPureOp 3 (· ||| ·) w cs
    | 0x18 => binPureOp 3 (· ^^^ ·) w cs
    | 0x19 => unPureOp 3 (~~~·) w cs
    | 0x1a => binPureOp 3 (fun iW x =>
        let i := iW.toNat; if i < 32 then (x >>> ((31 - i) * 8)) &&& 0xff#256 else 0#256) w cs
    | 0x1b => binPureOp 3 (fun shW x =>
        let sh := shW.toNat; if sh < 256 then x <<< sh else 0#256) w cs
    | 0x1c => binPureOp 3 (fun shW x =>
        let sh := shW.toNat; if sh < 256 then x >>> sh else 0#256) w cs
    | 0x1d => binPureOp 3 (fun shW x =>
        let sh := shW.toNat
        if sh < 256 then x.sshiftRight sh else (if x.msb then ~~~(0#256) else 0#256)) w cs
    | 0x20 => -- KECCAK256
      match cs.stack with
      | offW :: szW :: r =>
        let (newWords, expGas) := expandMem1 cs.activeWords offW.toNat szW.toNat
        let cost := 30 + 6 * ceilWords szW.toNat + expGas
        if cost ≤ cs.gas then
          let digest := keccak256Word (readSliceZeroPad cs.mem offW.toNat szW.toNat)
          some (w, { cs with stack := digest :: r, activeWords := newWords, gas := cs.gas - cost })
        else none
      | _ => none
    | 0x30 => (pushWordCap stackCap (addrToWord env.self) 2 cs).map (w, ·)
    | 0x31 => unPureOp 100 (fun aW => w.balances (wordToAddr aW)) w cs
    | 0x33 => (pushWordCap stackCap (addrToWord env.caller) 2 cs).map (w, ·)
    | 0x34 => (pushWordCap stackCap env.callvalue 2 cs).map (w, ·)
    | 0x35 => unPureOp 3 (fun offW => readWordZeroPad env.calldata offW.toNat) w cs
    | 0x36 => (pushWordCap stackCap (BitVec.ofNat 256 env.calldata.size) 2 cs).map (w, ·)
    | 0x37 => -- CALLDATACOPY
      match cs.stack with
      | dstW :: srcW :: szW :: r =>
        let (newWords, expGas) := expandMem1 cs.activeWords dstW.toNat szW.toNat
        let cost := 3 + 3 * ceilWords szW.toNat + expGas
        if cost ≤ cs.gas then
          let mem' := writeMemBytes cs.mem dstW.toNat (readSliceZeroPad env.calldata srcW.toNat szW.toNat)
          some (w, { cs with stack := r, mem := mem', activeWords := newWords, gas := cs.gas - cost })
        else none
      | _ => none
    | 0x3d => (pushWordCap stackCap (BitVec.ofNat 256 cs.returndata.size) 2 cs).map (w, ·)
    | 0x3e => -- RETURNDATACOPY
      match cs.stack with
      | dstW :: srcW :: szW :: r =>
        if cs.returndata.size < srcW.toNat + szW.toNat then none
        else
          let (newWords, expGas) := expandMem1 cs.activeWords dstW.toNat szW.toNat
          let cost := 3 + 3 * ceilWords szW.toNat + expGas
          if cost ≤ cs.gas then
            let mem' := writeMemBytes cs.mem dstW.toNat (readSliceZeroPad cs.returndata srcW.toNat szW.toNat)
            some (w, { cs with stack := r, mem := mem', activeWords := newWords, gas := cs.gas - cost })
          else none
      | _ => none
    | 0x42 => (pushWordCap stackCap (BitVec.ofNat 256 env.timestamp.toNat) 2 cs).map (w, ·)
    | 0x46 => (pushWordCap stackCap (BitVec.ofNat 256 env.chainId.toNat) 2 cs).map (w, ·)
    | 0x47 => (pushWordCap stackCap (w.balances env.self) 5 cs).map (w, ·)
    | 0x50 => -- POP
      match cs.stack with
      | _ :: r => if 2 ≤ cs.gas then some (w, { cs with stack := r, gas := cs.gas - 2 }) else none
      | _ => none
    | 0x51 => -- MLOAD
      match cs.stack with
      | offW :: r =>
        let (newWords, expGas) := expandMem1 cs.activeWords offW.toNat 32
        let cost := 3 + expGas
        if cost ≤ cs.gas then
          some (w, { cs with stack := readWordZeroPad cs.mem offW.toNat :: r, activeWords := newWords, gas := cs.gas - cost })
        else none
      | _ => none
    | 0x52 => -- MSTORE
      match cs.stack with
      | offW :: val :: r =>
        let (newWords, expGas) := expandMem1 cs.activeWords offW.toNat 32
        let cost := 3 + expGas
        if cost ≤ cs.gas then
          some (w, { cs with stack := r, mem := writeMemWord cs.mem offW.toNat val, activeWords := newWords, gas := cs.gas - cost })
        else none
      | _ => none
    | 0x53 => -- MSTORE8
      match cs.stack with
      | offW :: val :: r =>
        let (newWords, expGas) := expandMem1 cs.activeWords offW.toNat 1
        let cost := 3 + expGas
        if cost ≤ cs.gas then
          let b := UInt8.ofNat (val.toNat % 256)
          some (w, { cs with stack := r, mem := writeMemBytes cs.mem offW.toNat [b], activeWords := newWords, gas := cs.gas - cost })
        else none
      | _ => none
    | 0x54 => unPureOp 100 (fun key => w.storage env.self key) w cs
    | 0x55 => -- SSTORE
      if env.isStatic then none
      else
        match cs.stack with
        | key :: val :: r =>
          let cur := w.storage env.self key
          let cost := if cur == val then 100 else if cur == 0#256 then 20000 else 2900
          if cost ≤ cs.gas then
            some (w.setStorage env.self key val, { cs with stack := r, gas := cs.gas - cost })
          else none
        | _ => none
    | 0x59 => (pushWordCap stackCap (BitVec.ofNat 256 (32 * cs.activeWords)) 2 cs).map (w, ·)
    | 0x5a =>
      if 2 ≤ cs.gas && cs.stack.length < stackCap then
        let rem := cs.gas - 2
        some (w, { cs with stack := BitVec.ofNat 256 rem :: cs.stack, gas := rem })
      else none
    | 0x5c => unPureOp 100 (fun key => w.tstorage env.self key) w cs
    | 0x5d => -- TSTORE (Cancun EIP-1153)
      if env.isStatic then none
      else
        match cs.stack with
        | key :: val :: r =>
          if 100 ≤ cs.gas then
            some (w.setTStorage env.self key val, { cs with stack := r, gas := cs.gas - 100 })
          else none
        | _ => none
    | 0x5e => -- MCOPY (Cancun EIP-5656)
      match cs.stack with
      | dstW :: srcW :: szW :: r =>
        let (newWords, expGas) := expandMem2 cs.activeWords dstW.toNat szW.toNat srcW.toNat szW.toNat
        let cost := 3 + 3 * ceilWords szW.toNat + expGas
        if cost ≤ cs.gas then
          let mem' := writeMemBytes cs.mem dstW.toNat (readSliceZeroPad cs.mem srcW.toNat szW.toNat)
          some (w, { cs with stack := r, mem := mem', activeWords := newWords, gas := cs.gas - cost })
        else none
      | _ => none
    | 0x5f => (pushWordCap stackCap 0#256 2 cs).map (w, ·)
    | 0xf1 => -- CALL
      match cs.stack with
      | gasArg :: addrW :: val :: aOff :: aSz :: rOff :: rSz :: rest =>
        execMessageCall subExec false gasArg addrW val aOff aSz rOff rSz rest env w cs
      | _ => none
    | 0xfa => -- STATICCALL
      match cs.stack with
      | gasArg :: addrW :: aOff :: aSz :: rOff :: rSz :: rest =>
        execMessageCall subExec true gasArg addrW 0#256 aOff aSz rOff rSz rest env w cs
      | _ => none
    | _ => none

/-! ## 4. Full Byte-Addressed Step (`evmStep`), Fuel-Free Loop (`evmRun`), and Multi-Frame Entry -/

def evmStep (subExec : Option SubCallFn) (code : ByteArray) (jd : Array Bool)
    (env : CallEnv) (w : WorldState) (ms : MachineState) : StepOutcome :=
  let op := readByteZeroPad code ms.pc
  let cs := ms.core
  if 0x60 ≤ op && op ≤ 0x7f then
    let n := (op - 0x5f).toNat
    let imm := bytesToWordBE (readSliceZeroPad code (ms.pc + 1) n)
    match pushWordCap maxStackDepth imm 3 cs with
    | none => .halt .trap
    | some cs' => .cont w { pc := ms.pc + 1 + n, core := cs' }
  else if op == 0x00 then
    .halt (.returnOut w ByteArray.empty cs.gas)
  else if op == 0x38 then
    match pushWordCap maxStackDepth (BitVec.ofNat 256 code.size) 2 cs with
    | none => .halt .trap
    | some cs' => .cont w { pc := ms.pc + 1, core := cs' }
  else if op == 0x39 then
    match cs.stack with
    | dstW :: srcW :: szW :: r =>
      let (newWords, expGas) := expandMem1 cs.activeWords dstW.toNat szW.toNat
      let cost := 3 + 3 * ceilWords szW.toNat + expGas
      if cost ≤ cs.gas then
        let mem' := writeMemBytes cs.mem dstW.toNat (readSliceZeroPad code srcW.toNat szW.toNat)
        .cont w { pc := ms.pc + 1, core := { cs with stack := r, mem := mem', activeWords := newWords, gas := cs.gas - cost } }
      else .halt .trap
    | _ => .halt .trap
  else if op == 0x56 then
    match cs.stack with
    | destW :: r =>
      if 8 ≤ cs.gas && isValidJumpDest jd destW.toNat then
        .cont w { pc := destW.toNat, core := { cs with stack := r, gas := cs.gas - 8 } }
      else .halt .trap
    | _ => .halt .trap
  else if op == 0x57 then
    match cs.stack with
    | destW :: condW :: r =>
      if 10 ≤ cs.gas then
        let cs' := { cs with stack := r, gas := cs.gas - 10 }
        if condW != 0#256 then
          if isValidJumpDest jd destW.toNat then .cont w { pc := destW.toNat, core := cs' }
          else .halt .trap
        else .cont w { pc := ms.pc + 1, core := cs' }
      else .halt .trap
    | _ => .halt .trap
  else if op == 0x58 then
    match pushWordCap maxStackDepth (BitVec.ofNat 256 ms.pc) 2 cs with
    | none => .halt .trap
    | some cs' => .cont w { pc := ms.pc + 1, core := cs' }
  else if op == 0x5b then
    if 1 ≤ cs.gas then .cont w { pc := ms.pc + 1, core := { cs with gas := cs.gas - 1 } }
    else .halt .trap
  else if op == 0xf3 then
    match cs.stack with
    | offW :: szW :: _ =>
      let (_, expGas) := expandMem1 cs.activeWords offW.toNat szW.toNat
      if expGas ≤ cs.gas then
        .halt (.returnOut w (ByteArray.mk (readSliceZeroPad cs.mem offW.toNat szW.toNat).toArray) (cs.gas - expGas))
      else .halt .trap
    | _ => .halt .trap
  else if op == 0xfd then
    match cs.stack with
    | offW :: szW :: _ =>
      let (_, expGas) := expandMem1 cs.activeWords offW.toNat szW.toNat
      if expGas ≤ cs.gas then
        .halt (.revertOut (ByteArray.mk (readSliceZeroPad cs.mem offW.toNat szW.toNat).toArray) (cs.gas - expGas))
      else .halt .trap
    | _ => .halt .trap
  else if op == 0xfe then
    .halt .trap
  else
    match execCoreOpcode subExec maxStackDepth op env w cs with
    | none => .halt .trap
    | some (w', cs') => .cont w' { pc := ms.pc + 1, core := cs' }

def evmRunLoop (subExec : Option SubCallFn) (code : ByteArray) (jd : Array Bool)
    (env : CallEnv) (w : WorldState) (ms : MachineState) : Nat → FrameResult
  | 0 => .trap
  | fuel + 1 =>
    match evmStep subExec code jd env w ms with
    | .halt res => res
    | .cont w' ms' => evmRunLoop subExec code jd env w' ms' fuel

def evmRun (subExec : Option SubCallFn) (code : ByteArray) (jd : Array Bool)
    (env : CallEnv) (w : WorldState) (ms : MachineState) : FrameResult :=
  evmRunLoop subExec code jd env w ms (ms.core.gas + 1)

def evmExecFrameDepth : Nat → ByteArray → CallEnv → WorldState → Nat → FrameResult
  | 0, code, env, w, gas =>
      evmRun none code (scanJumpDests code) env w (MachineState.init gas)
  | d + 1, code, env, w, gas =>
      evmRun (some (evmExecFrameDepth d)) code (scanJumpDests code) env w (MachineState.init gas)

def evmExecFrame (code : ByteArray) (env : CallEnv) (w : WorldState) (gas : Nat) : FrameResult :=
  evmExecFrameDepth maxCallDepth code env w gas

def evmExecTx (code : ByteArray) (env : CallEnv) (preWorld : WorldState) (gas : Nat) :
    WorldState × FrameResult :=
  let preClean := preWorld.wipeTransient
  match evmExecFrame code env preClean gas with
  | .returnOut postWorld ret rem =>
    let committed := postWorld.wipeTransient
    (committed, .returnOut committed ret rem)
  | .revertOut ret rem => (preClean, .revertOut ret rem)
  | .trap => (preClean, .trap)

end Dreggference.Evm

#assert_std_axioms
  Dreggference.Evm.scanJumpDestsList_length
  Dreggference.Evm.wfCode_append
  Dreggference.Evm.scanJumpDestsList_append
  Dreggference.Evm.push_imm_0x5b_not_validJumpDest


