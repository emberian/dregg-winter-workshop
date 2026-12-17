-- SPDX-License-Identifier: AGPL-3.0-or-later
import Jaune
import Dreggference.Evm.SymCode

/-!
# Lifting EVM bytecode to a stack-free relation

`exec` walks arbitrary runtime bytecode on a symbolic stack and a symbolic memory and returns a
`Tree`: per execution path, the gas charges, the storage reads and writes, the logs, the branch
conditions and the returned or reverted words, all as expressions (`Expr`) over the call data,
the call context and the recipient's storage at frame entry. A `Tree` has no program counter, no
stack, no memory and no jump. `Tree.run` is its meaning on a frame state.

`Dreggference.Evm.SymSound.exec_sound` states that `Jaune.Frame.run` from the lifted program
counter equals `Tree.run` of the returned tree, for every call context whose code is the lifted
bytes and every frame state that matches the symbolic one. The storage effects of a tree are
Jaune's own `SLOAD` and `SSTORE` instructions on a bare machine (`effStep`), so their gas,
warming, refund and static-call rules are Jaune's at every fork.

`exec` is written for kernel evaluation: structural recursion on fuel, Jaune's own decoder for
the instruction at a program counter, and no array loops.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-! ## Pure word operations -/

inductive Op1 where
  | iszero | not
  deriving DecidableEq, Repr

inductive Op2 where
  | add | sub | mul | div | mod | sdiv | smod
  | lt | gt | slt | sgt | eq
  | and | or | xor | byte | signextend
  | shl | shr | sar
  deriving DecidableEq, Repr

/-- Data a frame reads from its call context alone. -/
inductive EnvOp where
  | address | origin | caller | callvalue | calldatasize | codesize | gasprice
  | number | timestamp | gaslimit | prevrandao | coinbase
  deriving DecidableEq, Repr

def Op1.plain : Op1 → PlainOp
  | .iszero => .iszero
  | .not => .not

def Op1.fn : Op1 → U256 → U256
  | .iszero => (·.eqCheck 0)
  | .not => (~~~ ·)

def Op1.ofPlain : PlainOp → Option Op1
  | .iszero => some .iszero
  | .not => some .not
  | _ => none

def Op2.plain : Op2 → PlainOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod
  | .sdiv => .sdiv | .smod => .smod
  | .lt => .lt | .gt => .gt | .slt => .slt | .sgt => .sgt | .eq => .eq
  | .and => .and | .or => .or | .xor => .xor | .byte => .byte | .signextend => .signextend
  | .shl => .shl | .shr => .shr | .sar => .sar

/-- The word function, applied to the top of the stack first. -/
def Op2.fn : Op2 → U256 → U256 → U256
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·) | .div => (· / ·) | .mod => (· % ·)
  | .sdiv => U256.sdiv | .smod => U256.smod
  | .lt => .ltCheck | .gt => .gtCheck | .slt => .sltCheck | .sgt => .sgtCheck | .eq => .eqCheck
  | .and => U256.and | .or => U256.or | .xor => U256.xor
  | .byte => fun x y => (List.getD y.toBytes x.toNat 0).toU256
  | .signextend => U256.signextend
  | .shl => fun x y => y <<< x.toNat
  | .shr => fun x y => y >>> x.toNat
  | .sar => fun x y => U256.arithmeticShiftRight y x.toNat

def Op2.cost : Op2 → Nat
  | .mul | .div | .mod | .sdiv | .smod | .signextend => Gas.low
  | _ => Gas.veryLow

/-- `SHL`, `SHR` and `SAR` exist from Constantinople. -/
def Op2.isShift : Op2 → Bool
  | .shl | .shr | .sar => true
  | _ => false

def Op2.ofPlain : PlainOp → Option Op2
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div
  | .mod => some .mod | .sdiv => some .sdiv | .smod => some .smod
  | .lt => some .lt | .gt => some .gt | .slt => some .slt | .sgt => some .sgt | .eq => some .eq
  | .and => some .and | .or => some .or | .xor => some .xor | .byte => some .byte
  | .signextend => some .signextend
  | .shl => some .shl | .shr => some .shr | .sar => some .sar
  | _ => none

def EnvOp.plain : EnvOp → PlainOp
  | .address => .address | .origin => .origin | .caller => .caller | .callvalue => .callvalue
  | .calldatasize => .calldatasize | .codesize => .codesize | .gasprice => .gasprice
  | .number => .number | .timestamp => .timestamp | .gaslimit => .gaslimit
  | .prevrandao => .prevrandao | .coinbase => .coinbase

def EnvOp.read (ctx : CallContext) : EnvOp → U256
  | .address => ctx.recipient.toU256
  | .origin => ctx.tx.origin.toU256
  | .caller => ctx.caller.toU256
  | .callvalue => ctx.value
  | .calldatasize => ctx.calldata.length.toU256
  | .codesize => ctx.code.size.toU256
  | .gasprice => ctx.tx.gasPrice.toU256
  | .number => ctx.block.number.toU256
  | .timestamp => ctx.block.timestamp
  | .gaslimit => ctx.block.gasLimit.toU256
  | .prevrandao => ctx.block.prevRandao
  | .coinbase => ctx.block.coinbase.toU256

def EnvOp.ofPlain : PlainOp → Option EnvOp
  | .address => some .address | .origin => some .origin | .caller => some .caller
  | .callvalue => some .callvalue | .calldatasize => some .calldatasize
  | .codesize => some .codesize | .gasprice => some .gasprice | .number => some .number
  | .timestamp => some .timestamp | .gaslimit => some .gaslimit
  | .prevrandao => some .prevrandao | .coinbase => some .coinbase
  | _ => none

/-- The word modulus. -/
def W : Nat := 2 ^ 256

def Op1.nat : Op1 → Nat → Nat
  | .iszero => fun a => if a % W = 0 then 1 else 0
  | .not => fun a => W - 1 - a % W

/-- The operations the lifter folds on literals, as functions of naturals read modulo `W`. -/
def Op2.nat? : Op2 → Option (Nat → Nat → Nat)
  | .add => some fun a b => (a + b) % W
  | .sub => some fun a b => (W + a % W - b % W) % W
  | .mul => some fun a b => (a * b) % W
  | .div => some fun a b => if b % W = 0 then 0 else a % W / (b % W)
  | .lt => some fun a b => if a % W < b % W then 1 else 0
  | .gt => some fun a b => if b % W < a % W then 1 else 0
  | .eq => some fun a b => if a % W = b % W then 1 else 0
  | .and => some fun a b => a % W &&& b % W
  | .or => some fun a b => a % W ||| b % W
  | .xor => some fun a b => a % W ^^^ b % W
  | .shr => some fun n x => (x % W) >>> (n % W)
  | _ => none

/-! ## Expressions -/

mutual
/-- A 256-bit word as a function of the call and of the recipient's storage at frame entry. -/
inductive Expr where
  /-- The word `n mod 2^256`. Literals are naturals so that the kernel folds them natively. -/
  | lit (n : Nat)
  /-- The 32 call data bytes at `off`, zero-filled past the end. -/
  | arg (off : Nat)
  | env (e : EnvOp)
  | op1 (o : Op1) (a : Expr)
  /-- `a` was on top of the stack. -/
  | op2 (o : Op2) (a b : Expr)
  /-- Keccak-256 of the concatenated 32-byte words. -/
  | keccak (ws : Data)
  /-- The recipient's storage at `k` after the writes of `h`. -/
  | load (h : Store) (k : Expr)
inductive Data where
  | nil
  | cons (w : Expr) (ws : Data)
/-- The recipient's storage: the entry storage and the writes made since, oldest innermost. -/
inductive Store where
  | init
  | write (h : Store) (k v : Expr)
end

/-- What an expression is read against. -/
structure Env where
  ctx : CallContext
  /-- The recipient's storage at frame entry. -/
  store : U256 → U256

mutual
def Expr.eval (env : Env) : Expr → U256
  | .lit n => n.toU256
  | .arg off => Bytes.toU256 (env.ctx.calldata.sliceD off 32 0)
  | .env e => e.read env.ctx
  | .op1 o a => o.fn (a.eval env)
  | .op2 o a b => o.fn (a.eval env) (b.eval env)
  | .keccak ws => (ws.bytes env).keccak
  | .load h k => h.eval env (k.eval env)
def Data.bytes (env : Env) : Data → Bytes
  | .nil => []
  | .cons w ws => (w.eval env).toBytes ++ ws.bytes env
def Store.eval (env : Env) : Store → U256 → U256
  | .init => env.store
  | .write h k v => fun x => if x = k.eval env then v.eval env else h.eval env x
end

def Data.length : Data → Nat
  | .nil => 0
  | .cons _ ws => ws.length + 1

/-! ## Trees -/

/-- One frame's behaviour from a program counter on. -/
inductive Tree where
  /-- Charge execution gas; too little gas is an exceptional halt. -/
  | charge (n : Nat) (k : Tree)
  /-- Jaune's `SLOAD` of the recipient's slot `key`: its price, warming and read record. The value
  read is `Expr.load` in the expressions that follow. -/
  | sload (key : Expr) (k : Tree)
  /-- Jaune's `SSTORE` of `val` to the recipient's slot `key`. -/
  | sstore (key val : Expr) (k : Tree)
  /-- Append one log of the recipient; a static frame halts. The charge precedes this node. -/
  | log (topics : List Expr) (data : Data) (k : Tree)
  /-- `nz` when `c` is nonzero. -/
  | branch (c : Expr) (nz z : Tree)
  /-- Return the first `len` bytes of the words. -/
  | ret (data : Data) (len : Nat)
  /-- Revert with the first `len` bytes of the words. -/
  | revert (data : Data) (len : Nat)
  | stop
  /-- An undefined instruction. -/
  | invalid

/-- A frame state without its stack and memory. -/
def strip (s : Frame.State) : Frame.State :=
  s.withMachine { s.machine with stack := [], memory := .empty }

/-- A frame's raw outcome without the stack and memory it ended with, and without the state of
an exceptional halt, which the caller discards. -/
inductive Res where
  | finished (out : Bytes) (s : Frame.State)
  | reverted (out : Bytes) (s : Frame.State)
  | halted
  | fault

def Res.of : Except Fault Frame.Exit → Res
  | .ok (.finished out s) => .finished out (strip s)
  | .ok (.reverted out s) => .reverted out (strip s)
  | .ok (.halted _ _) => .halted
  | .error _ => .fault

/-- One of Jaune's plain instructions on a machine whose stack is exactly its operands. -/
def effStep (ctx : CallContext) (op : PlainOp) (args : List U256) (e : Frame.State) :
    Option Frame.State :=
  match PlainOp.stepCore 0 ctx (e.withMachine { e.machine with stack := args }) op with
  | .ok s => some (strip s)
  | .error _ => none

def setGas (e : Frame.State) (g : Nat) : Frame.State :=
  e.withMachine { e.machine with gasLeft := g }

def Tree.run (env : Env) : Tree → Frame.State → Res
  | .charge n k, e =>
    if n ≤ e.machine.gasLeft then k.run env (setGas e (e.machine.gasLeft - n)) else .halted
  | .sload key k, e =>
    match effStep env.ctx .sload [key.eval env] e with
    | some e' => k.run env e'
    | none => .halted
  | .sstore key val k, e =>
    match effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | some e' => k.run env e'
    | none => .halted
  | .log topics data k, e =>
    if env.ctx.isStatic then .halted
    else k.run env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), data.bytes env⟩)
  | .branch c nz z, e => if c.eval env = 0 then z.run env e else nz.run env e
  | .ret data len, e => .finished ((data.bytes env).take len) e
  | .revert data len, e => .reverted ((data.bytes env).take len) e
  | .stop, e => .finished [] e
  | .invalid, _ => .halted

/-! ## The symbolic machine -/

/-- What the lifter assumes about the call beyond its code. -/
structure Cfg where
  /-- `SHL`, `SHR` and `SAR` are defined at the block's fork. -/
  shifts : Bool := false
  /-- `PUSH0` is defined at the block's fork. -/
  push0 : Bool := false
  /-- The first four call data bytes as a word, when the entry point is fixed. -/
  selector : Option Nat := none
  /-- The call data length, when it is fixed. -/
  cdsize : Option Nat := none

structure SymState where
  pc : Nat
  stack : List Expr
  /-- Word writes at fixed offsets, newest first. Memory is zero elsewhere. -/
  mem : List (Nat × Expr)
  /-- The memory size in bytes. -/
  msize : Nat
  store : Store

def SymState.entry : SymState := ⟨0, [], [], 0, .init⟩

/-- Build an expression: literal operands fold, and the two facts of `Cfg` replace the selector
word and the call data size. -/
def mk (cfg : Cfg) (e : Expr) : Expr :=
  match e with
  | .op1 o (.lit a) => .lit (o.nat a)
  | .op2 .div (.arg 0) (.lit d) =>
    match cfg.selector with
    | some v => if d = 2 ^ 224 then .lit v else e
    | none => e
  | .op2 .shr (.lit n) (.arg 0) =>
    match cfg.selector with
    | some v => if n = 224 then .lit v else e
    | none => e
  | .op2 o (.lit a) (.lit b) =>
    match o.nat? with
    | some f => .lit (f a b)
    | none => e
  | .env .calldatasize =>
    match cfg.cdsize with
    | some v => .lit v
    | none => e
  | e => e

/-- The word at `off`, when every earlier write is that word or misses it. -/
def readWord : List (Nat × Expr) → Nat → Option Expr
  | [], _ => some (.lit 0)
  | (o, v) :: rest, off =>
    if o = off then some v
    else if o + 32 ≤ off ∨ off + 32 ≤ o then readWord rest off
    else none

def readWords (mem : List (Nat × Expr)) : Nat → Nat → Option Data
  | _, 0 => some .nil
  | off, n + 1 =>
    match readWord mem off, readWords mem (off + 32) n with
    | some w, some ws => some (.cons w ws)
    | _, _ => none

/-- The words of a memory range whose length is a multiple of 32. -/
def readRange (mem : List (Nat × Expr)) (off len : Nat) : Option Data :=
  if len % 32 = 0 then readWords mem off (len / 32) else none

/-- The words covering a memory range of any length. -/
def readSpan (mem : List (Nat × Expr)) (off len : Nat) : Option Data :=
  readWords mem off ((len + 31) / 32)

/-- The price of extending memory of `msize` bytes over one range. -/
def expCost (msize off len : Nat) : Nat :=
  calculateMemoryGasCost (memorySizeAfterAccess msize off len) - calculateMemoryGasCost msize

def takeLits : Nat → List Expr → Option (List Expr × List Expr)
  | 0, s => some ([], s)
  | n + 1, x :: s =>
    match takeLits n s with
    | some (ts, r) => some (x :: ts, r)
    | none => none
  | _ + 1, [] => none

/-- One plain instruction: the tree node it adds, if any, and the next symbolic state. `none`
when the instruction or its operands are outside what is lifted. -/
def plainStep (cfg : Cfg) (σ : SymState) (op : PlainOp) : Option ((Tree → Tree) × SymState) :=
  let next := σ.pc + 1
  match op with
  | .pop =>
    match σ.stack with
    | _ :: rest => some (.charge Gas.base, { σ with pc := next, stack := rest })
    | _ => none
  | .dup n =>
    match σ.stack[n.val]? with
    | some x =>
      if σ.stack.length < 1024 then
        some (.charge Gas.veryLow, { σ with pc := next, stack := x :: σ.stack })
      else none
    | none => none
  | .swap n =>
    match List.swap σ.stack n.val with
    | some stack => some (.charge Gas.veryLow, { σ with pc := next, stack := stack })
    | none => none
  | .calldataload =>
    match σ.stack with
    | .lit off :: rest =>
      some (.charge Gas.veryLow, { σ with pc := next, stack := mk cfg (.arg (off % W)) :: rest })
    | _ => none
  | .mload =>
    match σ.stack with
    | .lit off :: rest =>
      match readWord σ.mem (off % W) with
      | some x =>
        some (.charge (Gas.veryLow + expCost σ.msize (off % W) 32),
          { σ with pc := next, stack := x :: rest
                   msize := memorySizeAfterAccess σ.msize (off % W) 32 })
      | none => none
    | _ => none
  | .mstore =>
    match σ.stack with
    | .lit off :: x :: rest =>
      some (.charge (Gas.veryLow + expCost σ.msize (off % W) 32),
        { σ with pc := next, stack := rest, mem := ((off % W), x) :: σ.mem
                 msize := memorySizeAfterAccess σ.msize (off % W) 32 })
    | _ => none
  | .keccak256 =>
    match σ.stack with
    | .lit off :: .lit len :: rest =>
      match readRange σ.mem (off % W) (len % W) with
      | some ws =>
        some (.charge (Gas.keccak256 + Gas.keccak256Word * ceilDiv (len % W) 32 +
            expCost σ.msize (off % W) (len % W)),
          { σ with pc := next, stack := .keccak ws :: rest
                   msize := memorySizeAfterAccess σ.msize (off % W) (len % W) })
      | none => none
    | _ => none
  | .sload =>
    match σ.stack with
    | k :: rest => some (.sload k, { σ with pc := next, stack := .load σ.store k :: rest })
    | _ => none
  | .sstore =>
    match σ.stack with
    | k :: v :: rest =>
      some (.sstore k v, { σ with pc := next, stack := rest, store := .write σ.store k v })
    | _ => none
  | .log n =>
    match σ.stack with
    | .lit off :: .lit len :: more =>
      match takeLits n.val more, readRange σ.mem (off % W) (len % W) with
      | some (topics, rest), some data =>
        some (fun k => .charge (Gas.log + Gas.logData * (len % W) + Gas.logTopic * n.val +
              expCost σ.msize (off % W) (len % W)) (.log topics data k),
          { σ with pc := next, stack := rest
                   msize := memorySizeAfterAccess σ.msize (off % W) (len % W) })
      | _, _ => none
    | _ => none
  | op =>
    match Op2.ofPlain op, Op1.ofPlain op, EnvOp.ofPlain op with
    | some o, _, _ =>
      match σ.stack with
      | a :: b :: rest =>
        if o.isShift && !cfg.shifts then none
        else some (.charge o.cost, { σ with pc := next, stack := mk cfg (.op2 o a b) :: rest })
      | _ => none
    | none, some o, _ =>
      match σ.stack with
      | a :: rest =>
        some (.charge Gas.veryLow, { σ with pc := next, stack := mk cfg (.op1 o a) :: rest })
      | _ => none
    | none, none, some o =>
      if σ.stack.length < 1024 then
        some (.charge Gas.base, { σ with pc := next, stack := mk cfg (.env o) :: σ.stack })
      else none
    | none, none, none => none

/-- Lift from a symbolic state. `getOp` is the code's decoder and `jumpOk` accepts only valid jump
destinations (`Reads`). `none` when the fuel runs out
or an instruction is outside what is lifted: a message call, a creation, a copy, a jump whose
target is not a literal, a memory range that is not whole words at a fixed offset. -/
def exec (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) :
    Nat → SymState → Option Tree
  | 0, _ => none
  | fuel + 1, σ =>
    match getOp σ.pc with
    | none => some .invalid
    | some (.halt .stop) => some .stop
    | some (.halt .return_) =>
      match σ.stack with
      | .lit off :: .lit len :: _ =>
        match readSpan σ.mem (off % W) (len % W) with
        | some data => some (.charge (expCost σ.msize (off % W) (len % W)) (.ret data (len % W)))
        | none => none
      | _ => none
    | some (.halt .revert) =>
      match σ.stack with
      | .lit off :: .lit len :: _ =>
        match readSpan σ.mem (off % W) (len % W) with
        | some data => some (.charge (expCost σ.msize (off % W) (len % W)) (.revert data (len % W)))
        | none => none
      | _ => none
    | some (.halt .selfdestruct) => none
    | some (.jump .jumpdest) =>
      (exec cfg getOp jumpOk fuel { σ with pc := σ.pc + 1 }).map (.charge Gas.jumpdest)
    | some (.jump .jump) =>
      match σ.stack with
      | .lit d :: rest =>
        if jumpOk (d % W) then
          (exec cfg getOp jumpOk fuel { σ with pc := (d % W), stack := rest }).map (.charge Gas.mid)
        else none
      | _ => none
    | some (.jump .jumpi) =>
      match σ.stack with
      | .lit d :: .lit c :: rest =>
        if c % W = 0 then
          (exec cfg getOp jumpOk fuel { σ with pc := σ.pc + 1, stack := rest }).map
            (.charge Gas.high)
        else if jumpOk (d % W) then
          (exec cfg getOp jumpOk fuel { σ with pc := (d % W), stack := rest }).map
            (.charge Gas.high)
        else none
      | .lit d :: c :: rest =>
        if jumpOk (d % W) then
          match exec cfg getOp jumpOk fuel { σ with pc := (d % W), stack := rest },
              exec cfg getOp jumpOk fuel { σ with pc := σ.pc + 1, stack := rest } with
          | some nz, some z => some (.charge Gas.high (.branch c nz z))
          | _, _ => none
        else none
      | _ => none
    | some (.next (.push bs _)) =>
      if (!bs.isEmpty || cfg.push0) && decide (σ.stack.length < 1024) then
        (exec cfg getOp jumpOk fuel
          { σ with pc := σ.pc + bs.length + 1, stack := .lit (Bytes.toNat bs) :: σ.stack }).map
          (.charge (SymbolicPush.cost bs))
      else none
    | some (.next (.plain op)) =>
      match plainStep cfg σ op with
      | some (node, σ') => (exec cfg getOp jumpOk fuel σ').map node
      | none => none
    | some (.next _) => none

/-! ## Measures of a tree -/

def Tree.paths : Tree → Nat
  | .charge _ k | .sload _ k | .sstore _ _ k | .log _ _ k => k.paths
  | .branch _ nz z => nz.paths + z.paths
  | _ => 1

/-- The number of nodes of each kind: charges, reads, writes, logs, branches, leaves. -/
structure Census where
  charges : Nat := 0
  sloads : Nat := 0
  sstores : Nat := 0
  logs : Nat := 0
  branches : Nat := 0
  leaves : Nat := 0
  deriving Repr, DecidableEq

def Census.add (a b : Census) : Census :=
  ⟨a.charges + b.charges, a.sloads + b.sloads, a.sstores + b.sstores, a.logs + b.logs,
    a.branches + b.branches, a.leaves + b.leaves⟩

def Tree.census : Tree → Census
  | .charge _ k => Census.add { charges := 1 } k.census
  | .sload _ k => Census.add { sloads := 1 } k.census
  | .sstore _ _ k => Census.add { sstores := 1 } k.census
  | .log _ _ k => Census.add { logs := 1 } k.census
  | .branch _ nz z => Census.add { branches := 1 } (Census.add nz.census z.census)
  | _ => { leaves := 1 }

end Dreggference.Evm.Sym
