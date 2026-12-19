-- SPDX-License-Identifier: AGPL-3.0-or-later
import Jaune
import Dreggference.Evm.SymCode
import Dreggference.Evm.SymCall

/-!
# Lifting EVM bytecode to a stack-free relation

`lift` walks runtime bytecode on a symbolic stack and a symbolic memory and returns a `Tree`: the
gas charges, the storage reads and writes, the other reads and writes of the world, the logs, the
branch conditions and the returned or reverted words, all as expressions (`Expr`) over the call
data, the call context, the recipient's storage at frame entry and the words the run observed
(`Env.obs`). A `Tree` has no program counter, no stack, no memory and no jump. `Tree.run` is its
meaning on a frame state.

A tree may hold guards: facts about its expressions under which it describes the run. Where a
guard fails the tree runs to `Res.off`, "this tree does not describe this run". The soundness
statements (`Dreggference.Evm.SymSound`) say: whenever the tree's run is not `off`, it is
`Jaune.Frame.run` from the lifted program counter, for every call context whose code is the lifted
bytes and every frame state that matches the symbolic one. A tree without guards and without
observations (`Tree.closed`) never runs to `off`.

There are two ways to lift, sharing every instruction step (`plainStep`, `haltStep`):
* `exec` lifts every execution: both sides of every branch, no guards. It stops (`Stuck`) where it
  needs a value it holds only as an expression.
* `trace` lifts one execution. It is given the execution's stack words before each instruction
  (`Steps`); where it needs a literal (a branch condition, a jump target, a memory offset or
  length, the byte size of an exponent) and holds an expression, it adds the guard that the
  expression has the execution's word there and goes on with the literal. A loop lifts as its
  iterations in that execution. In `trace` an observation's index is the number of the instruction
  that left it on the stack, and a word that is not small (`Expr.small`) is shared: it becomes
  that instruction's observation under the guard that the two are equal (`share`), so the tree's
  expressions are a DAG written once instead of a tree that `DUP` copies.

Where the lifter stops, it returns the tree lifted until there (`Stuck.pre`) and the symbolic state
at the stop (`Stuck.state`).

The storage effects of a tree are Jaune's own `SLOAD` and `SSTORE` instructions on a bare machine
(`effStep`), and its other effects (`eff`) Jaune's own instruction on a bare machine (`effRun`),
so their gas, warming, refund and static-call rules are Jaune's at every fork.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

instance instReprOp : Repr Op := ⟨fun o _ => o.toString⟩

/-! ## Instructions available at some forks -/

/-- An instruction set extension: the instructions it adds exist from some fork on. -/
inductive Feature where
  | shifts | push0 | clz | chainId | baseFee | blobBaseFee | blobHash | slotnum | mcopy
  deriving DecidableEq, Repr

def Feature.get : Feature → OpcodeRules → Bool
  | .mcopy => OpcodeRules.mcopy
  | .shifts => OpcodeRules.shifts
  | .push0 => OpcodeRules.push0
  | .clz => OpcodeRules.clz
  | .chainId => OpcodeRules.chainId
  | .baseFee => OpcodeRules.baseFee
  | .blobBaseFee => OpcodeRules.blobBaseFee
  | .blobHash => OpcodeRules.blobHash
  | .slotnum => OpcodeRules.slotnum

/-- Whether an instruction that needs `f` (if anything) is defined under the opcode rules. -/
def Feature.avail : Option Feature → OpcodeRules → Bool
  | none => fun _ => true
  | some f => f.get

/-! ## Pure word operations -/

inductive Op1 where
  | iszero | not | clz | blobhash | blockhash
  deriving DecidableEq, Repr

inductive Op2 where
  | add | sub | mul | div | mod | sdiv | smod | exp
  | lt | gt | slt | sgt | eq
  | and | or | xor | byte | signextend
  | shl | shr | sar
  deriving DecidableEq, Repr

inductive Op3 where
  | addmod | mulmod
  deriving DecidableEq, Repr

/-- Data a frame reads from its call context alone. -/
inductive EnvOp where
  | address | origin | caller | callvalue | calldatasize | codesize | gasprice
  | number | timestamp | gaslimit | prevrandao | coinbase
  | chainid | basefee | blobbasefee | slotnum
  deriving DecidableEq, Repr

def Op1.plain : Op1 → PlainOp
  | .iszero => .iszero
  | .not => .not
  | .clz => .clz
  | .blobhash => .blobhash
  | .blockhash => .blockhash

/-- The word function; `BLOBHASH` and `BLOCKHASH` read the call context. -/
def Op1.fn : Op1 → CallContext → U256 → U256
  | .iszero, _ => (·.eqCheck 0)
  | .not, _ => (~~~ ·)
  | .clz, _ => fun x => (U256.leadingZeros x).toU256
  | .blobhash, ctx => fun x => ctx.tx.blobVersionedHashes.getD x.toNat 0
  | .blockhash, ctx => fun x => PlainOp.blockHashAt ctx x.toNat

def Op1.cost : Op1 → Nat
  | .iszero | .not => Gas.veryLow
  | .clz => Gas.low
  | .blobhash => Gas.hashOpcodeGas
  | .blockhash => Gas.blockhash

def Op1.feature : Op1 → Option Feature
  | .clz => some .clz
  | .blobhash => some .blobHash
  | _ => none

def Op1.ofPlain : PlainOp → Option Op1
  | .iszero => some .iszero
  | .not => some .not
  | .clz => some .clz
  | .blobhash => some .blobhash
  | .blockhash => some .blockhash
  | _ => none

def Op2.plain : Op2 → PlainOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod
  | .sdiv => .sdiv | .smod => .smod | .exp => .exp
  | .lt => .lt | .gt => .gt | .slt => .slt | .sgt => .sgt | .eq => .eq
  | .and => .and | .or => .or | .xor => .xor | .byte => .byte | .signextend => .signextend
  | .shl => .shl | .shr => .shr | .sar => .sar

/-- The word function, applied to the top of the stack first. -/
def Op2.fn : Op2 → U256 → U256 → U256
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·) | .div => (· / ·) | .mod => (· % ·)
  | .sdiv => U256.sdiv | .smod => U256.smod | .exp => U256.exp
  | .lt => .ltCheck | .gt => .gtCheck | .slt => .sltCheck | .sgt => .sgtCheck | .eq => .eqCheck
  | .and => U256.and | .or => U256.or | .xor => U256.xor
  | .byte => fun x y => (List.getD y.toBytes x.toNat 0).toU256
  | .signextend => U256.signextend
  | .shl => fun x y => y <<< x.toNat
  | .shr => fun x y => y >>> x.toNat
  | .sar => fun x y => U256.arithmeticShiftRight y x.toNat

/-- The price of every operation but `EXP`, whose price depends on its exponent (`expCharge`). -/
def Op2.cost : Op2 → Nat
  | .mul | .div | .mod | .sdiv | .smod | .signextend => Gas.low
  | _ => Gas.veryLow

def Op2.feature : Op2 → Option Feature
  | .shl | .shr | .sar => some .shifts
  | _ => none

/-- The operations lifted with a fixed price. `EXP` is lifted on its own (`plainStep`). -/
def Op2.ofPlain : PlainOp → Option Op2
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div
  | .mod => some .mod | .sdiv => some .sdiv | .smod => some .smod
  | .lt => some .lt | .gt => some .gt | .slt => some .slt | .sgt => some .sgt | .eq => some .eq
  | .and => some .and | .or => some .or | .xor => some .xor | .byte => some .byte
  | .signextend => some .signextend
  | .shl => some .shl | .shr => some .shr | .sar => some .sar
  | _ => none

def Op3.plain : Op3 → PlainOp
  | .addmod => .addmod
  | .mulmod => .mulmod

/-- The word function, applied to the top of the stack first. -/
def Op3.fn : Op3 → U256 → U256 → U256 → U256
  | .addmod => U256.addmod
  | .mulmod => U256.mulmod

def Op3.ofPlain : PlainOp → Option Op3
  | .addmod => some .addmod
  | .mulmod => some .mulmod
  | _ => none

def EnvOp.plain : EnvOp → PlainOp
  | .address => .address | .origin => .origin | .caller => .caller | .callvalue => .callvalue
  | .calldatasize => .calldatasize | .codesize => .codesize | .gasprice => .gasprice
  | .number => .number | .timestamp => .timestamp | .gaslimit => .gaslimit
  | .prevrandao => .prevrandao | .coinbase => .coinbase
  | .chainid => .chainid | .basefee => .basefee | .blobbasefee => .blobbasefee
  | .slotnum => .slotnum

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
  | .chainid => ctx.block.chainId.toU256
  | .basefee => ctx.block.baseFeePerGas.toU256
  | .blobbasefee => (getBaseFeePerBlobGas ctx.block.rules.blob ctx.block.excessBlobGas).toU256
  | .slotnum => ctx.block.slotNumber.toNat.toU256

def EnvOp.feature : EnvOp → Option Feature
  | .chainid => some .chainId
  | .basefee => some .baseFee
  | .blobbasefee => some .blobBaseFee
  | .slotnum => some .slotnum
  | _ => none

def EnvOp.ofPlain : PlainOp → Option EnvOp
  | .address => some .address | .origin => some .origin | .caller => some .caller
  | .callvalue => some .callvalue | .calldatasize => some .calldatasize
  | .codesize => some .codesize | .gasprice => some .gasprice | .number => some .number
  | .timestamp => some .timestamp | .gaslimit => some .gaslimit
  | .prevrandao => some .prevrandao | .coinbase => some .coinbase
  | .chainid => some .chainid | .basefee => some .basefee | .blobbasefee => some .blobbasefee
  | .slotnum => some .slotnum
  | _ => none

/-- The word modulus. -/
def W : Nat := 2 ^ 256

/-- The operations the lifter folds on a literal, as functions of naturals read modulo `W`. -/
def Op1.nat? : Op1 → Option (Nat → Nat)
  | .iszero => some fun a => if a % W = 0 then 1 else 0
  | .not => some fun a => W - 1 - a % W
  | _ => none

/-- The operations the lifter folds on literals, as functions of naturals read modulo `W`. -/
def Op2.nat? : Op2 → Option (Nat → Nat → Nat)
  | .add => some fun a b => (a + b) % W
  | .sub => some fun a b => (W + a % W - b % W) % W
  | .mul => some fun a b => (a * b) % W
  | .div => some fun a b => if b % W = 0 then 0 else a % W / (b % W)
  | .exp => some fun a b => _root_.Nat.powMod (a % W) (b % W) W
  | .lt => some fun a b => if a % W < b % W then 1 else 0
  | .gt => some fun a b => if b % W < a % W then 1 else 0
  | .eq => some fun a b => if a % W = b % W then 1 else 0
  | .and => some fun a b => a % W &&& b % W
  | .or => some fun a b => a % W ||| b % W
  | .xor => some fun a b => a % W ^^^ b % W
  | .shr => some fun n x => (x % W) >>> (n % W)
  | _ => none

/-- The number of bytes of `v` without its leading zero bytes, for `v < 256 ^ 32`: the size of an
exponent that `EXP` pays for (`U256.significantByteCount`). -/
def byteLen (v : Nat) : Nat := go 32 v
where
  go : Nat → Nat → Nat
    | 0, _ => 0
    | k + 1, v => if v = 0 then 0 else go k (v / 256) + 1

/-- `EXP`'s price for an exponent of `n` significant bytes. -/
def expCharge (n : Nat) : Nat := Gas.exp + Gas.expByte * n

/-! ## Expressions -/

/-- Where a copy into memory (`Mem.copy`) reads its bytes. -/
inductive Src where
  /-- The call data, zero past its end (`CALLDATACOPY`). -/
  | cd
  /-- The running code, zero past its end (`CODECOPY`). -/
  | code
  /-- The return data of the frame's call `j` (`Env.rd j`), zero past its end (`RETURNDATACOPY`;
  `EXTCODECOPY`'s bytes, an observation of the same table). -/
  | rd (j : Nat)
  /-- The return data of call `j` as the call writes it to its output range: only the bytes it
  has, at most the range's length. -/
  | out (j : Nat)
  /-- The memory copied into, as it was before the copy (`MCOPY`). -/
  | mem
  deriving DecidableEq, Repr

mutual
/-- A 256-bit word as a function of the call, of the recipient's storage at frame entry and of the
words the run observed. -/
inductive Expr where
  /-- The word `n mod 2^256`. Literals are naturals so that the kernel folds them natively. -/
  | lit (n : Nat)
  /-- The 32 call data bytes from byte `base + off` on (`base` read as a natural), zero-filled
  past the end. A literal offset is `arg (.lit 0) off`; `CALLDATALOAD` at a computed offset `x`
  is `arg x 0`. -/
  | arg (base : Expr) (off : Nat)
  | env (e : EnvOp)
  /-- The word the run's `i`-th observing instruction returned (`Tree.eff`). -/
  | obs (i : Nat)
  | op1 (o : Op1) (a : Expr)
  /-- `a` was on top of the stack. -/
  | op2 (o : Op2) (a b : Expr)
  /-- `a` was on top of the stack, then `b`. -/
  | op3 (o : Op3) (a b c : Expr)
  /-- Keccak-256 of the bytes. -/
  | keccak (ws : Data)
  /-- The recipient's storage at `k` after the writes of `h`. -/
  | load (h : Store) (k : Expr)
  /-- The big-endian word of the bytes (`MLOAD` of a range that is not one whole written word). -/
  | word (d : Data)
  /-- The length of the return data of the frame's call `j` (`Env.rd`), as `RETURNDATASIZE`
  reads it. -/
  | rdsize (j : Nat)
  /-- Keccak-256 of the `len` bytes of the memory `h` from byte `off` on, both words read as
  naturals: the hash of a range whose length is not a literal (`Mem.range`). -/
  | keccakR (h : Mem) (off len : Expr)
/-- A byte string as a function of the environment, a sequence of pieces of static lengths. -/
inductive Data where
  | nil
  /-- The 32 big-endian bytes of a word. -/
  | cons (w : Expr) (ws : Data)
  /-- Bytes `[start, start + len)` of a word's 32 bytes, zero past them. -/
  | part (e : Expr) (start len : Nat) (ws : Data)
  /-- Call data bytes `[base + off, base + off + len)` (`base` read as a natural), zero past the
  end of the call data. -/
  | cd (base : Expr) (off len : Nat) (ws : Data)
  /-- Literal bytes (code copied to memory). -/
  | lit (bs : List UInt8) (ws : Data)
  /-- Bytes `[off, off + len)` of the return data of the frame's call `j`, zero past its end. -/
  | rd (j off len : Nat) (ws : Data)
  | zeros (len : Nat) (ws : Data)
  /-- The `len` bytes of the memory `h` from byte `base + off` on (`base` read as a natural): a
  read the lifter does not resolve into the bytes written. -/
  | mem (h : Mem) (base : Expr) (off len : Nat) (ws : Data)
/-- The recipient's storage: the entry storage and the writes made since, oldest innermost. -/
inductive Store where
  | init
  | write (h : Store) (k v : Expr)
/-- A frame's memory: the memory a lift starts from and the writes made since, oldest innermost.
Memory is treated as storage is: the writes are at any address, and a read is resolved where the
lifter can (`readAt`) and otherwise stays a read of the memory (`Data.mem`). -/
inductive Mem where
  /-- The empty memory of frame entry. -/
  | zero
  /-- The memory of the environment's snapshot `b` (`Env.mem`): a segment's entry memory. -/
  | entry (b : Nat)
  /-- The bytes of `d` written from byte `base + off` on (`base` read as a natural). -/
  | write (h : Mem) (base : Expr) (off : Nat) (d : Data)
  /-- The memory `h` with `len` bytes copied to it from byte `dst` on, read from the source `src`
  from byte `off` on (the three words read as naturals): a copy whose length or source offset is
  not a literal. `Src.out` writes only the bytes the return data has (`Src.count`). -/
  | copy (h : Mem) (dst : Expr) (src : Src) (off len : Expr)
end

/-- What a frame's gas depends on in the state beyond its own words: the words `SymGas.Tree.meter`
reads at the nodes whose price or whose gas left after them the frame's terms do not fix. Nothing
in `Tree.run` reads them; `SymGas.Tree.GasMatch` says they are the run's. -/
structure GasWords where
  /-- The account the observation `i` reads was cold: an observing instruction's, `EXTCODECOPY`'s,
  a call's code address. -/
  cold : Nat → Bool := fun _ => false
  /-- Call `i`'s code address holds a delegation designator (where the fork resolves them) whose
  target was cold (`some true`) or warm (`some false`); `none`, no delegation. -/
  dcold : Nat → Option Bool := fun _ => none
  /-- Call `i`'s callee account is empty: a `CALL` of a nonzero value pays for a new account. -/
  empty : Nat → Bool := fun _ => false
  /-- Call `i` fails at its entry (the caller's balance below the value, or no depth left): the
  child's grant comes back. -/
  fail : Nat → Bool := fun _ => false
  /-- The gas left of call `i`'s child. -/
  cgas : Nat → Nat := fun _ => 0
  /-- What call `i`'s child adds to its caller's refund counter. -/
  cref : Nat → Int := fun _ => 0
  /-- Which of the recipient's keys are warm after call `i`. -/
  warm : Nat → U256 → Bool := fun _ _ => false
  /-- The recipient's storage after call `i`. -/
  cur : Nat → U256 → U256 := fun _ _ => 0

/-- What an expression is read against. -/
structure Env where
  ctx : CallContext
  /-- The recipient's storage at frame entry. -/
  store : U256 → U256
  /-- The words the run's state-reading instructions returned, by observation index. -/
  obs : Nat → U256 := fun _ => 0
  /-- The return data of the frame's calls, by call index. -/
  rd : Nat → Bytes := fun _ => []
  /-- The memory bytes of snapshot `b` (`Mem.entry`), by byte index. -/
  mem : Nat → Nat → UInt8 := fun _ _ => 0
  /-- The memory size in bytes of snapshot `b` (`Size.entry`). -/
  msize : Nat → Nat := fun _ => 0
  /-- The frame's gas words (`SymGas.Tree.meter`). -/
  gas : GasWords := {}

/-- The byte at `i` of a copy's source; `m` is the memory copied into, before the copy. -/
def Src.byte (env : Env) (m : Nat → UInt8) : Src → Nat → UInt8
  | .cd, i => env.ctx.calldata.getD i 0
  | .code, i => env.ctx.code.byteD i
  | .rd j, i | .out j, i => (env.rd j).getD i 0
  | .mem, i => m i

/-- How many bytes a copy of `n` bytes from the source writes: `n`, or for a call's output at
most the bytes its return data has. -/
def Src.count (env : Env) : Src → Nat → Nat
  | .out j, n => min n (env.rd j).length
  | _, n => n

mutual
def Expr.eval (env : Env) : Expr → U256
  | .lit n => n.toU256
  | .arg b off => Bytes.toU256 (env.ctx.calldata.sliceD ((b.eval env).toNat + off) 32 0)
  | .env e => e.read env.ctx
  | .obs i => env.obs i
  | .op1 o a => o.fn env.ctx (a.eval env)
  | .op2 o a b => o.fn (a.eval env) (b.eval env)
  | .op3 o a b c => o.fn (a.eval env) (b.eval env) (c.eval env)
  | .keccak ws => (ws.bytes env).keccak
  | .load h k => h.eval env (k.eval env)
  | .word d => Bytes.toU256 (d.bytes env)
  | .rdsize j => (env.rd j).length.toU256
  | .keccakR h x l =>
    Bytes.keccak ((List.range (l.eval env).toNat).map (fun k => h.byte env ((x.eval env).toNat + k)))
def Data.bytes (env : Env) : Data → Bytes
  | .nil => []
  | .cons w ws => (w.eval env).toBytes ++ ws.bytes env
  | .part e s l ws => (e.eval env).toBytes.sliceD s l 0 ++ ws.bytes env
  | .cd b o l ws => env.ctx.calldata.sliceD ((b.eval env).toNat + o) l 0 ++ ws.bytes env
  | .lit bs ws => bs ++ ws.bytes env
  | .rd j o l ws => (env.rd j).sliceD o l 0 ++ ws.bytes env
  | .zeros l ws => List.replicate l 0 ++ ws.bytes env
  | .mem h c o l ws => (List.range l).map (fun k => h.byte env ((c.eval env).toNat + o + k)) ++ ws.bytes env
def Store.eval (env : Env) : Store → U256 → U256
  | .init => env.store
  | .write h k v => fun x => if x = k.eval env then v.eval env else h.eval env x
/-- The memory's byte at `j`: the newest write that covers it, else the memory written to. -/
def Mem.byte (env : Env) : Mem → Nat → UInt8
  | .zero, _ => 0
  | .entry b, j => env.mem b j
  | .write h c o d, j =>
    if (c.eval env).toNat + o ≤ j ∧ j < (c.eval env).toNat + o + (d.bytes env).length then
      (d.bytes env).getD (j - ((c.eval env).toNat + o)) 0
    else h.byte env j
  | .copy h c s o l, j =>
    if (c.eval env).toNat ≤ j ∧ j < (c.eval env).toNat + s.count env (l.eval env).toNat then
      s.byte env (h.byte env) ((o.eval env).toNat + (j - (c.eval env).toNat))
    else h.byte env j
end

/-- The `len` bytes of the memory from byte `off` on, both words read as naturals: the range a
`RETURN`, `REVERT`, `LOG`, `KECCAK256` or call input reads at a length that is not a literal. -/
def Mem.range (env : Env) (h : Mem) (off len : Expr) : Bytes :=
  (List.range (len.eval env).toNat).map (fun k => h.byte env ((off.eval env).toNat + k))

deriving instance DecidableEq for Expr

/-- A memory size in bytes, as a function of the environment. -/
inductive Size where
  | lit (n : Nat)
  /-- The memory size of the environment's snapshot `b` (`Env.msize`): a segment's entry size. -/
  | entry (b : Nat)
  /-- The size after an access of `len` bytes from the word `off` (`memorySizeAfterAccess`). -/
  | after (s : Size) (off : Expr) (len : Nat)
  /-- The size after an access of the length word `len` from the word `off`. -/
  | afterR (s : Size) (off len : Expr)
  deriving DecidableEq

def Size.eval (env : Env) : Size → Nat
  | .lit n => n
  | .entry b => env.msize b
  | .after s x l => memorySizeAfterAccess (s.eval env) (x.eval env).toNat l
  | .afterR s x l => memorySizeAfterAccess (s.eval env) (x.eval env).toNat (l.eval env).toNat

/-- The size after an access: a literal of a literal size at a literal offset, unchanged by an
empty access. -/
def Size.grow (s : Size) (x : Expr) (l : Nat) : Size :=
  if l = 0 then s
  else
    match s, x with
    | .lit m, .lit o => .lit (memorySizeAfterAccess m (o % W) l)
    | s, x => .after s x l

/-- The size after an access of the length word `l`: `grow` at a literal length. -/
def Size.growR (s : Size) (x l : Expr) : Size :=
  match l with
  | .lit n => s.grow x (n % W)
  | l => .afterR s x l

/-- The size after accesses, in order. -/
def Size.grows (s : Size) : List (Expr × Nat) → Size
  | [] => s
  | (x, l) :: rs => (s.grow x l).grows rs

/-! ## Byte strings -/

/-- The number of bytes, the same in every environment (`Data.length_bytes`). -/
def Data.size : Data → Nat
  | .nil => 0
  | .cons _ ws => 32 + ws.size
  | .part _ _ l ws | .cd _ _ l ws | .rd _ _ l ws | .zeros l ws | .mem _ _ _ l ws => l + ws.size
  | .lit bs ws => bs.length + ws.size

/-- A word's bytes `[s, s + l)`, or the whole word as `cons`. -/
def Data.wordPart (e : Expr) (s l : Nat) (ws : Data) : Data :=
  if s = 0 ∧ l = 32 then .cons e ws else .part e s l ws

/-- `part`, merged with the next piece when that piece continues the same word. -/
def Data.mkPart (e : Expr) (s l : Nat) (ws : Data) : Data :=
  if l = 0 then ws
  else
    match ws with
    | .part e' s' l' ws' =>
      if e = e' ∧ s + l = s' then Data.wordPart e s (l + l') ws' else Data.wordPart e s l ws
    | _ => Data.wordPart e s l ws

/-- `cd`, merged with a next call data piece of the same base that continues it. -/
def Data.mkCd (b : Expr) (o l : Nat) (ws : Data) : Data :=
  if l = 0 then ws
  else
    match ws with
    | .cd b' o' l' ws' => if b = b' ∧ o + l = o' then .cd b o (l + l') ws' else .cd b o l ws
    | _ => .cd b o l ws

/-- `rd`, merged with a next piece of the same return data that continues it. -/
def Data.mkRd (j o l : Nat) (ws : Data) : Data :=
  if l = 0 then ws
  else
    match ws with
    | .rd j' o' l' ws' => if j = j' ∧ o + l = o' then .rd j o (l + l') ws' else .rd j o l ws
    | _ => .rd j o l ws

def Data.mkLit (bs : List UInt8) (ws : Data) : Data :=
  match bs with
  | [] => ws
  | _ :: _ =>
    match ws with
    | .lit bs' ws' => .lit (bs ++ bs') ws'
    | _ => .lit bs ws

/-- `mem`, unless empty. -/
def Data.mkMem (h : Mem) (c : Expr) (o l : Nat) (ws : Data) : Data :=
  if l = 0 then ws else .mem h c o l ws

def Data.mkZeros (l : Nat) (ws : Data) : Data :=
  if l = 0 then ws
  else
    match ws with
    | .zeros l' ws' => .zeros (l + l') ws'
    | _ => .zeros l ws

/-- The bytes of `a`, then those of `b`. -/
def Data.cat : Data → Data → Data
  | .nil, d => d
  | .cons w ws, d => .cons w (ws.cat d)
  | .part e s l ws, d => Data.mkPart e s l (ws.cat d)
  | .cd b o l ws, d => Data.mkCd b o l (ws.cat d)
  | .lit bs ws, d => Data.mkLit bs (ws.cat d)
  | .rd j o l ws, d => Data.mkRd j o l (ws.cat d)
  | .zeros l ws, d => Data.mkZeros l (ws.cat d)
  | .mem h c o l ws, d => Data.mkMem h c o l (ws.cat d)

/-- The `l` bytes from byte `a` on (fewer past the end). -/
def Data.slice (d : Data) (a l : Nat) : Data :=
  if l = 0 then .nil
  else
    match d with
    | .nil => .nil
    | .cons w ws =>
      if 32 ≤ a then ws.slice (a - 32) l
      else if a = 0 ∧ 32 ≤ l then .cons w (ws.slice 0 (l - 32))
      else Data.mkPart w a (min l (32 - a)) (ws.slice 0 (l - (32 - a)))
    | .part e s n ws =>
      if n ≤ a then ws.slice (a - n) l
      else Data.mkPart e (s + a) (min l (n - a)) (ws.slice 0 (l - (n - a)))
    | .cd b o n ws =>
      if n ≤ a then ws.slice (a - n) l
      else Data.mkCd b (o + a) (min l (n - a)) (ws.slice 0 (l - (n - a)))
    | .lit bs ws =>
      if bs.length ≤ a then ws.slice (a - bs.length) l
      else Data.mkLit ((bs.drop a).take l) (ws.slice 0 (l - (bs.length - a)))
    | .rd j o n ws =>
      if n ≤ a then ws.slice (a - n) l
      else Data.mkRd j (o + a) (min l (n - a)) (ws.slice 0 (l - (n - a)))
    | .zeros n ws =>
      if n ≤ a then ws.slice (a - n) l
      else Data.mkZeros (min l (n - a)) (ws.slice 0 (l - (n - a)))
    | .mem h c o n ws =>
      if n ≤ a then ws.slice (a - n) l
      else Data.mkMem h c (o + a) (min l (n - a)) (ws.slice 0 (l - (n - a)))
termination_by structural d

/-- The word of 32 bytes: one whole written word is that word, 32 call data bytes are `arg`,
literal and zero bytes are a literal. -/
def wordOf (d : Data) : Expr :=
  match d with
  | .cons x .nil => x
  | .cd b o 32 .nil => .arg b o
  | .zeros 32 .nil => .lit 0
  | .lit bs .nil => if bs.length = 32 then .lit (Bytes.toNat bs) else .word d
  | d => .word d

/-- The price of extending memory of `msize` bytes over one range. -/
def expCost (msize off len : Nat) : Nat :=
  calculateMemoryGasCost (memorySizeAfterAccess msize off len) - calculateMemoryGasCost msize

/-- The price of extending memory of `msize` bytes over ranges, in order. -/
def expCosts (msize : Nat) (ranges : List (Nat × Nat)) : Nat :=
  calculateMemoryGasCost (memorySizeAfterAccesses msize ranges) - calculateMemoryGasCost msize

/-! ## Trees -/

/-- One frame's behaviour from a program counter on. -/
inductive Tree where
  /-- Charge execution gas; too little gas is an exceptional halt. -/
  | charge (n : Nat) (k : Tree)
  /-- Charge `n` and the extension of a memory of size `s` over the ranges `rs` (each an offset
  word and a length), in order (`expCosts`); too little gas is an exceptional halt. The memory
  instructions at an offset or size that is not a literal charge with it (`chargeMem`). -/
  | grow (n : Nat) (s : Size) (rs : List (Expr × Nat)) (k : Tree)
  /-- Jaune's `SLOAD` of the recipient's slot `key`: its price, warming and read record. The value
  read is `Expr.load` in the expressions that follow. -/
  | sload (key : Expr) (k : Tree)
  /-- Jaune's `SSTORE` of `val` to the recipient's slot `key`. -/
  | sstore (key val : Expr) (k : Tree)
  /-- Append one log of the recipient; a static frame halts. The charge precedes this node. -/
  | log (topics : List Expr) (data : Data) (k : Tree)
  /-- `nz` when `c` is nonzero. -/
  | branch (c : Expr) (nz z : Tree)
  /-- The run is described only if `c` is nonzero exactly when `d`. -/
  | guard (c : Expr) (d : Bool) (k : Tree)
  /-- Jaune's plain instruction `op` on a machine whose stack is exactly `args`: its gas, warming,
  read records and state changes are Jaune's at every fork. The words it leaves on the stack are
  the observations `out` of the environment. -/
  | eff (op : PlainOp) (args : List Expr) (out : List Nat) (k : Tree)
  /-- Jaune's own `EXTCODECOPY` on a machine whose stack is exactly `args` (the address, the
  destination, the code offset and the size) and whose memory has `msize` bytes: its price,
  warming, read record and memory growth are Jaune's at every fork. The bytes it copies out of the
  other account's code are the environment's byte observation `Env.rd j`. -/
  | extcopy (args : List Expr) (msize : Size) (j : Nat) (k : Tree)
  /-- Jaune's own message operation `op` (`CALL`, `CALLCODE`, `DELEGATECALL`, `STATICCALL`, or a
  creation, `CREATE` or `CREATE2`) on a machine whose stack is exactly `args` and whose memory, of
  `msize` bytes, holds `input` at the input offset (a creation's init code): its gas, warming, value
  transfer and static-call rule, the new address and the creator's nonce, the child's whole run
  (`settled`: a precompile at entry, any other code by `Frame.run`, then settlement, which for a
  creation charges and deposits the returned code) and the caller's resumption are Jaune's at
  every fork. The word it pushes is the observation `i` (for a creation the new address, or
  zero), the return data is the environment's `Env.rd i`, and its first `n` bytes are what a call
  writes to the output range (a creation writes none: `n = 0`). -/
  | call (op : MessageOp) (args : List Expr) (msize : Size) (input : Data) (i n : Nat) (k : Tree)
  /-- Return the first `len` bytes of the data. -/
  | ret (data : Data) (len : Nat)
  /-- Revert with the first `len` bytes of the data. -/
  | revert (data : Data) (len : Nat)
  | stop
  /-- Jaune's own `SELFDESTRUCT` on a machine whose stack is exactly the beneficiary: its price,
  warming, the static-call rule, the balance it moves and the account it schedules for deletion
  are Jaune's at every fork, and the frame finishes with no output, halts or faults as Jaune's
  step does. -/
  | selfdestruct (donee : Expr) (msize : Size)
  /-- An exceptional halt that no gas avoids: an undefined instruction, or `RETURNDATACOPY` past
  the end of the return data. -/
  | invalid
  /-- Charge `n`, `w` per 32-byte word and `b` per byte of the length word `len`, and the
  extension of a memory of size `s` over the ranges `rs` (each an offset word and a length word),
  in order; too little gas is an exceptional halt. The instructions over a range whose length is
  not a literal charge with it. -/
  | growR (n w b : Nat) (len : Expr) (s : Size) (rs : List (Expr × Expr)) (k : Tree)
  /-- `log` of the memory range `h` from `off`, of the length word `len` (`Mem.range`). -/
  | logR (topics : List Expr) (h : Mem) (off len : Expr) (k : Tree)
  /-- `call` whose input is the memory range of `h` at the operation's input offset and size
  operands (`callArg` 0 and 1), whatever their words: Jaune's own message operation on the bare
  machine, the status word the observation `i`, the return data `Env.rd i`. What the call writes
  to its output range follows in the symbolic memory (`Src.out i`). -/
  | callR (op : MessageOp) (args : List Expr) (msize : Size) (h : Mem) (i : Nat) (k : Tree)
  /-- Return the memory range of `h` from `off`, of the length word `len`. -/
  | retR (h : Mem) (off len : Expr)
  /-- Revert with the memory range of `h` from `off`, of the length word `len`. -/
  | revertR (h : Mem) (off len : Expr)

/-- A frame state without its stack and memory. -/
def strip (s : Frame.State) : Frame.State :=
  s.withMachine { s.machine with stack := [], memory := .empty }

/-- A frame's raw outcome without the stack and memory it ended with. Of an exceptional halt it
keeps what a caller's settlement reads (`HaltView`: the state-gas meter, the trail and the
RIPEMD-160 touch); the reason, the gas, the world and the rest of the substate are discarded. -/
inductive Res where
  | finished (out : Bytes) (s : Frame.State)
  | reverted (out : Bytes) (s : Frame.State)
  | halted (v : HaltView)
  | fault
  /-- The tree does not describe this run: a guard failed, or an observation is not the word the
  instruction returned. -/
  | off

def Res.of : Except Fault Frame.Exit → Res
  | .ok (.finished out s) => .finished out (strip s)
  | .ok (.reverted out s) => .reverted out (strip s)
  | .ok (.halted _ s) => .halted (HaltView.of s)
  | .error _ => .fault

/-- A tree's outcome agrees with the real one: the tree does not describe the run, or it is the
run's outcome. -/
def Res.Agrees (real tree : Res) : Prop := tree = .off ∨ real = tree

@[simp, refl] theorem Res.Agrees.refl (r : Res) : r.Agrees r := Or.inr rfl

@[simp] theorem Res.Agrees.off (r : Res) : r.Agrees .off := Or.inl rfl

theorem Res.Agrees.of_eq {real tree : Res} (h : real = tree) : real.Agrees tree := Or.inr h

theorem Res.Agrees.trans_eq {real tree tree' : Res} (h : real.Agrees tree) (e : tree = tree') :
    real.Agrees tree' := e ▸ h

theorem Res.of_ne_off (x : Except Fault Frame.Exit) : Res.of x ≠ .off := by
  rcases x with _ | (_ | _ | _) <;> intro h <;> cases h

theorem Res.Agrees.eq {real tree : Res} (h : real.Agrees tree) (hne : tree ≠ .off) : real = tree :=
  h.resolve_left hne

/-- One of Jaune's plain instructions on a machine whose stack is exactly its operands: the state
it goes on with, or the halt view of the state it halts with. -/
def effStep (ctx : CallContext) (op : PlainOp) (args : List U256) (e : Frame.State) :
    Except HaltView Frame.State :=
  match PlainOp.stepCore 0 ctx (e.withMachine { e.machine with stack := args }) op with
  | .ok s => .ok (strip s)
  | .error (_, s) => .error (HaltView.of s)

/-- `effStep`, with the words the instruction leaves on its bare stack. -/
def effRun (ctx : CallContext) (op : PlainOp) (args : List U256) (e : Frame.State) :
    Except HaltView (Frame.State × List U256) :=
  match PlainOp.stepCore 0 ctx (e.withMachine { e.machine with stack := args }) op with
  | .ok s => .ok (strip s, s.machine.stack)
  | .error (_, s) => .error (HaltView.of s)

def setGas (e : Frame.State) (g : Nat) : Frame.State :=
  e.withMachine { e.machine with gasLeft := g }

def Tree.run (env : Env) : Tree → Frame.State → Res
  | .charge n k, e =>
    if n ≤ e.machine.gasLeft then k.run env (setGas e (e.machine.gasLeft - n))
    else .halted (HaltView.of e)
  | .grow n s rs k, e =>
    let c := n + expCosts (s.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
    if c ≤ e.machine.gasLeft then k.run env (setGas e (e.machine.gasLeft - c))
    else .halted (HaltView.of e)
  | .sload key k, e =>
    match effStep env.ctx .sload [key.eval env] e with
    | .ok e' => k.run env e'
    | .error v => .halted v
  | .sstore key val k, e =>
    match effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | .ok e' => k.run env e'
    | .error v => .halted v
  | .log topics data k, e =>
    if env.ctx.isStatic then .halted (HaltView.of e)
    else k.run env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), data.bytes env⟩)
  | .branch c nz z, e => if c.eval env = 0 then z.run env e else nz.run env e
  | .guard c d k, e => if decide (c.eval env ≠ 0) = d then k.run env e else .off
  | .eff op args out k, e =>
    match effRun env.ctx op (args.map (·.eval env)) e with
    | .error v => .halted v
    | .ok (e', outs) => if outs = out.map env.obs then k.run env e' else .off
  | .extcopy args msize j k, e =>
    let vs := args.map (·.eval env)
    match PlainOp.stepCore 0 env.ctx (bareCall e vs (msize.eval env) 0 []) .extcodecopy with
    | .error (_, s) => .halted (HaltView.of s)
    | .ok s =>
      if s.machine.memory.data.sliceD (vs.getD 1 0).toNat (vs.getD 3 0).toNat 0 = env.rd j ∧
          (env.rd j).length = (vs.getD 3 0).toNat then k.run env (strip s)
      else .off
  | .call op args msize input i n k, e =>
    let vs := args.map (·.eval env)
    let go : Frame.State → Res := fun s =>
      if s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W ∧
          min (callArg op vs 3) (env.rd i).length = n then k.run env (strip s)
      else .off
    match MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0) (input.bytes env)) op with
    | .done (.error (_, s)) => .halted (HaltView.of s)
    | .done (.ok s) => go s
    | .spawn child p =>
      match resumeCaller env.ctx.block.rules child p (settled child) with
      | .error out => Res.of out
      | .ok s => go s
  | .ret data len, e => .finished ((data.bytes env).take len) e
  | .revert data len, e => .reverted ((data.bytes env).take len) e
  | .stop, e => .finished [] e
  | .selfdestruct donee msize, e =>
    Res.of (HaltOp.step env.ctx (bareCall e [donee.eval env] (msize.eval env) 0 []) .selfdestruct)
  | .invalid, e => .halted (HaltView.of e)
  | .growR n w b len s rs k, e =>
    let l := (len.eval env).toNat
    let c := n + w * ceilDiv l 32 + b * l +
      expCosts (s.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    if c ≤ e.machine.gasLeft then k.run env (setGas e (e.machine.gasLeft - c))
    else .halted (HaltView.of e)
  | .logR topics h x l k, e =>
    if env.ctx.isStatic then .halted (HaltView.of e)
    else k.run env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), Mem.range env h x l⟩)
  | .callR op args msize h i k, e =>
    let vs := args.map (·.eval env)
    let input := (List.range (callArg op vs 1)).map fun q => h.byte env (callArg op vs 0 + q)
    let go : Frame.State → Res := fun s =>
      if s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W then
        k.run env (strip s)
      else .off
    match MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0) input) op with
    | .done (.error (_, s)) => .halted (HaltView.of s)
    | .done (.ok s) => go s
    | .spawn child p =>
      match resumeCaller env.ctx.block.rules child p (settled child) with
      | .error out => Res.of out
      | .ok s => go s
  | .retR h x l, e => .finished (Mem.range env h x l) e
  | .revertR h x l, e => .reverted (Mem.range env h x l) e

/-- A tree without guards, without observing instructions and without `SELFDESTRUCT`: its run is
never `off` (`Tree.run_ne_off`) and it changes no account but the recipient's storage
(`Tree.callFree_of_closed`). -/
def Tree.closed : Tree → Bool
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k => k.closed
  | .growR _ _ _ _ _ _ k | .logR _ _ _ _ k => k.closed
  | .branch _ nz z => nz.closed && z.closed
  | .guard _ _ _ | .eff _ _ _ _ | .extcopy _ _ _ _ | .call _ _ _ _ _ _ _ => false
  | .callR _ _ _ _ _ _ => false
  | .selfdestruct _ _ => false
  | .ret _ _ | .revert _ _ | .stop | .invalid | .retR _ _ _ | .revertR _ _ _ => true

/-! ## The symbolic machine -/

/-- What the lifter assumes about the call beyond its code. -/
structure Cfg where
  /-- Instruction set extensions defined at the block's fork. -/
  features : List Feature := []
  /-- The first four call data bytes as a word, when the entry point is fixed. -/
  selector : Option Nat := none
  /-- The call data length, when it is fixed. -/
  cdsize : Option Nat := none
  /-- The code's table, for the bytes `CODECOPY` copies. -/
  code : Option Code := none

/-- The extension an instruction needs and `cfg` does not assume, if any. -/
def Cfg.missing (cfg : Cfg) : Option Feature → Option Feature
  | none => none
  | some f => if f ∈ cfg.features then none else some f

structure SymState where
  pc : Nat
  stack : List Expr
  /-- The memory: where the lift started, and the writes since. -/
  mem : Mem
  /-- The memory size in bytes. -/
  msize : Size
  store : Store
  /-- The index of the next observation. -/
  obs : Nat
  /-- The frame's return data is that of its call `j` (`Env.rd j`); `none` where the lifter does
  not know it, as at frame entry. -/
  rd : Option Nat := none
  /-- A message call has run: the recipient's storage may have been written by the callee (or by
  a re-entry), so `store` no longer describes it and `SLOAD` reads it as an observation. -/
  called : Bool := false

def SymState.entry : SymState :=
  { pc := 0, stack := [], mem := .zero, msize := .lit 0, store := .init, obs := 0 }

/-- Build an expression: literal operands fold, and the two facts of `Cfg` replace the selector
word and the call data size. -/
def mk (cfg : Cfg) (e : Expr) : Expr :=
  match e with
  | .op1 o (.lit a) =>
    match o.nat? with
    | some f => .lit (f a)
    | none => e
  | .op2 .div (.arg (.lit 0) 0) (.lit d) =>
    match cfg.selector with
    | some v => if d = 2 ^ 224 then .lit v else e
    | none => e
  | .op2 .shr (.lit n) (.arg (.lit 0) 0) =>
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

/-- The bytes `[off, off + len)` of a memory whose newest writes are at literal offsets: each
write's bytes where it is the newest write, and zero where nothing was written down to the empty
memory; from the first write at a computed offset, or an entry memory, on, the bytes are that
memory's read (`Data.mem`). Of a memory written at literal offsets from frame entry this is the
whole read. -/
def readLit : Mem → Nat → Nat → Data
  | .zero, _, len => Data.mkZeros len .nil
  | .entry b, off, len => Data.mkMem (.entry b) (.lit 0) off len .nil
  | .write h c o d, off, len =>
    match c with
    | .lit 0 =>
      if len = 0 then .nil
      else if o + d.size ≤ off ∨ off + len ≤ o then readLit h off len
      else
        let lo := max off o
        let hi := min (off + len) (o + d.size)
        (readLit h off (lo - off)).cat ((d.slice (lo - o) (hi - lo)).cat (readLit h hi (off + len - hi)))
    | _ => Data.mkMem (.write h c o d) (.lit 0) off len .nil
  | .copy h c s o l, off, len => Data.mkMem (.copy h c s o l) (.lit 0) off len .nil

/-- The bytes `[x, x + len)` of a memory, at a computed offset `x`: zero in the empty memory; the
bytes of the newest write where it was made at the same offset word and covers the range; else
the memory's read (`Data.mem`). -/
def readSym (h : Mem) (x : Expr) (len : Nat) : Data :=
  match h with
  | .zero => Data.mkZeros len .nil
  | .write _ c 0 d => if c = x ∧ len ≤ d.size then d.slice 0 len else Data.mkMem h x 0 len .nil
  | _ => Data.mkMem h x 0 len .nil

/-- The bytes `[x, x + len)` of the symbolic memory, for an offset word `x` (`readLit` at a literal,
`readSym` at any other word). -/
def readAt (h : Mem) (x : Expr) (len : Nat) : Data :=
  match x with
  | .lit o => readLit h (o % W) len
  | x => readSym h x len

/-- A literal offset word as a displacement over base zero, any other word as the base: the
address form of `Expr.arg`, `Data.cd` and `Mem.write`. -/
def offBase : Expr → Expr
  | .lit _ => .lit 0
  | x => x

def offDisp : Expr → Nat
  | .lit o => o % W
  | _ => 0

/-- The memory with `d` written at the offset word `x`. -/
def Mem.put (h : Mem) (x : Expr) (d : Data) : Mem := .write h (offBase x) (offDisp x) d

/-- The literal ranges, when every offset is a literal. -/
def litRanges : List (Expr × Nat) → Option (List (Nat × Nat))
  | [] => some []
  | (.lit o, l) :: rs => (litRanges rs).map ((o % W, l) :: ·)
  | _ => none

/-- The charge of `n` and the memory's extension over `rs`: one `charge` of a literal size and
literal offsets (the price is a number), else `grow`. -/
def chargeMem (n : Nat) (s : Size) (rs : List (Expr × Nat)) : Tree → Tree :=
  match s, litRanges rs with
  | .lit m, some ls => .charge (n + expCosts m ls)
  | _, _ => .grow n s rs

/-- `len` rounded up to whole words: `RETURN` and `REVERT` read the words that cover their range. -/
def span (len : Nat) : Nat := 32 * ((len + 31) / 32)

/-- The bytes `CODECOPY` copies from the code of table `c`: the code's bytes, zero past its end. -/
def Code.copy (c : Code) (o n : Nat) : Data :=
  Data.mkLit ((List.range (min n (c.size - o))).map fun k => c.byteAt (o + k))
    (Data.mkZeros (n - min n (c.size - o)) .nil)

/-- The first `n` entries and the rest. -/
def takeN : Nat → List Expr → Option (List Expr × List Expr)
  | 0, s => some ([], s)
  | n + 1, x :: s =>
    match takeN n s with
    | some (ts, r) => some (x :: ts, r)
    | none => none
  | _ + 1, [] => none

/-- The instructions lifted as `eff` nodes, with how many words each takes and leaves. `SLOAD`
and `SSTORE` have their own nodes, which keep the recipient's storage as a `Store`. -/
def effSpec : PlainOp → Option (Nat × Nat)
  | .balance | .extcodesize | .extcodehash | .tload => some (1, 1)
  | .selfbalance | .gas | .returndatasize => some (0, 1)
  | .tstore => some (2, 0)
  | _ => none

/-! ## Where the lifter stops -/

/-- Why the lifter stopped. -/
inductive Stuck.Why where
  /-- The fuel ran out. -/
  | fuel
  /-- An instruction the lifter does not model: an EIP-8024 stack instruction, `CODECOPY` without the code (`Cfg.code`), or `RETURNDATACOPY` of
  return data the lifter does not know (`SymState.rd`). -/
  | outside
  /-- The stack operand at `pos` (`0` is the top) must be a literal. -/
  | literal (pos : Nat)
  /-- The stack has too few operands or no room for the result. -/
  | stack
  /-- An instruction whose existence at the fork the configuration does not fix. -/
  | fork (f : Feature)
  /-- A jump target that the jump test does not accept. -/
  | jumpdest (d : Nat)
  /-- `MSIZE` of a memory size that is not a literal. -/
  | size
  deriving Repr, DecidableEq

/-- Where and why the lifter stopped, the symbolic state there and the tree lifted before it:
`pre k` is the tree from where the lift started, with `k` the tree from the state where it
stopped (`lift_stuck`). -/
structure Stuck where
  pc : Nat
  /-- The instruction, when the byte decodes. -/
  op : Option Op
  why : Stuck.Why
  /-- The symbolic state at the instruction where the lifter stopped. -/
  state : SymState
  /-- The tree lifted before it, as a function of the tree from `state` on. -/
  pre : Tree → Tree := id

instance : Repr Stuck := ⟨fun s _ => s!"⟨pc {s.pc}, {repr s.op}, {repr s.why}⟩"⟩

/-- The lifter stops at `σ`'s instruction, with nothing lifted before it. -/
def SymState.stuck (σ : SymState) (op : Option Op) (why : Stuck.Why) : Stuck :=
  { pc := σ.pc, op, why, state := σ }

/-- The lift of the rest of the code under the tree `f` puts before it: the tree, or the stop with
`f` before the tree lifted until there. -/
def wrap (f : Tree → Tree) : Except Stuck Tree → Except Stuck Tree
  | .ok t => .ok (f t)
  | .error st => .error { st with pre := f ∘ st.pre }

/-- The first position below `n` whose operand is not a literal, or a short stack. -/
def Stuck.Why.lits (stack : List Expr) : Nat → Nat → Stuck.Why
  | 0, _ => .stack
  | k + 1, p =>
    match stack with
    | [] => .stack
    | .lit _ :: rest => Stuck.Why.lits rest k (p + 1)
    | _ :: _ => .literal p

/-! ## One execution -/

/-- What `trace` reads of the execution it follows, by the number of instructions since it
started (`SymState.obs` in `trace`): `word n p` is the stack word at position `p` (`0` the top)
before instruction `n`, and `rdsize n` the length of the return data after instruction `n`. Nothing
is assumed of them: where one is not the run's, the guard that holds it fails and the tree is `off`
on the run. -/
structure Steps where
  word : Nat → Nat → Nat
  rdsize : Nat → Nat

/-- The word at stack position `p` before the instruction of `σ`, in `trace`. -/
def wordAt (ev : Option Steps) (σ : SymState) (p : Nat) : Option Nat :=
  ev.map fun f => f.word σ.obs p

/-- The literal an operand has, with the guard that says so: a literal has it already; in one
execution, any expression has the word `v` the execution has there. -/
def litOf (v : Option Nat) (e : Expr) : Option ((Tree → Tree) × Nat) :=
  match e with
  | .lit n => some (id, n)
  | e =>
    match v with
    | some d => some (.guard (.op2 .eq e (.lit d)) true, d)
    | none => none

/-- Make the operands at the positions `ps` literal (`litOf`), with the words of the execution
`trace` follows; in `exec` (no `ev`) nothing changes. -/
def conc (ev : Option Steps) : List Nat → SymState → (Tree → Tree) × SymState
  | [], σ => (id, σ)
  | p :: ps, σ =>
    let (g, σ₁) : (Tree → Tree) × SymState :=
      match σ.stack[p]? with
      | some e =>
        match litOf (wordAt ev σ p) e with
        | some (g, v) => (g, { σ with stack := σ.stack.set p (.lit v) })
        | none => (id, σ)
      | none => (id, σ)
    let (g₂, σ₂) := conc ev ps σ₁
    (g ∘ g₂, σ₂)

/-- The operands a plain instruction needs as literals. -/
def plainLits : PlainOp → List Nat
  | .calldataload | .mload | .mstore | .mstore8 => [0]
  | .keccak256 | .log _ => [0, 1]
  | .calldatacopy | .codecopy | .returndatacopy | .mcopy => [0, 1, 2]
  | .extcodecopy => [1, 2, 3]
  | _ => []

/-- The operands a halt needs as literals. -/
def haltLits : HaltOp → List Nat
  | .return_ | .revert => [0, 1]
  | _ => []

/-- The number of significant bytes of the word `x` (`byteLen`) as a word, from its low `k` bytes
on: one for each of `x`, `x >> 8`, ..., `x >> 8 (k - 1)` that is nonzero (`byteLenE_eval32`). -/
def byteLenE : Nat → Expr → Expr
  | 0, _ => .lit 0
  | k + 1, y => .op2 .add (.op1 .iszero (.op1 .iszero y)) (byteLenE k (.op2 .shr (.lit 8) y))

/-- The guards that an exponent `x` has `n` significant bytes: below `256 ^ n` and, for `n > 0`,
not below `256 ^ (n - 1)`. -/
def expGuards (x : Expr) (n : Nat) (k : Tree) : Tree :=
  let lo : Tree := if n = 0 then k else .guard (.op2 .lt x (.lit (256 ^ (n - 1)))) false k
  if n < 32 then .guard (.op2 .lt x (.lit (256 ^ n))) true lo else lo

/-- `RETURNDATACOPY` of `n` bytes from `o` of the return data of call `j`, with the charge `c`: an
exceptional halt where the return data is shorter than `o + n` (EIP-211), else the charge. -/
def rdCopy (j o n : Nat) (c : Tree → Tree) : Tree → Tree :=
  if W ≤ o + n then fun _ => .invalid
  else fun k => .branch (.op2 .lt (.rdsize j) (.lit (o + n))) .invalid (c k)

/-- `RETURNDATACOPY` over the words `o` and `n` of the return data of call `j`, with the charge
`c`: an exceptional halt where `o + n` passes `2^256` (the sum wraps below `o`) or the return
data's length (EIP-211), else the charge. -/
def rdCopyR (j : Nat) (o n : Expr) (c : Tree → Tree) : Tree → Tree :=
  fun k => .branch (.op2 .lt (.op2 .add o n) o) .invalid
    (.branch (.op2 .lt (.rdsize j) (.op2 .add o n)) .invalid (c k))

/-! ## One instruction -/

/-- One plain instruction: the tree node it adds and the next symbolic state, or where the lifter
stops. `ev` is the execution `trace` follows; it is read only for the size of a symbolic
exponent of `EXP`, which `trace` guards; `exec` charges for it by the word `byteLenE 32 x`
(`growR` with no memory range), so a template's shape does not depend on the exponent. -/
def plainStep (cfg : Cfg) (ev : Option Steps) (σ : SymState) (op : PlainOp) :
    Except Stuck ((Tree → Tree) × SymState) :=
  let next := σ.pc + 1
  let stuck : Stuck.Why → Except Stuck ((Tree → Tree) × SymState) :=
    fun why => .error (σ.stuck (some (.next (.plain op))) why)
  match op with
  | .pop =>
    match σ.stack with
    | _ :: rest => .ok (.charge Gas.base, { σ with pc := next, stack := rest })
    | _ => stuck .stack
  | .dup n =>
    match σ.stack[n.val]? with
    | some x =>
      if σ.stack.length < 1024 then
        .ok (.charge Gas.veryLow, { σ with pc := next, stack := x :: σ.stack })
      else stuck .stack
    | none => stuck .stack
  | .swap n =>
    match List.swap σ.stack n.val with
    | some stack => .ok (.charge Gas.veryLow, { σ with pc := next, stack := stack })
    | none => stuck .stack
  | .calldataload =>
    match σ.stack with
    | x :: rest =>
      .ok (.charge Gas.veryLow, { σ with pc := next, stack := mk cfg (.arg (offBase x) (offDisp x)) :: rest })
    | [] => stuck .stack
  | .mload =>
    match σ.stack with
    | x :: rest =>
      .ok (chargeMem Gas.veryLow σ.msize [(x, 32)],
        { σ with pc := next, stack := wordOf (readAt σ.mem x 32) :: rest, msize := σ.msize.grow x 32 })
    | [] => stuck .stack
  | .mstore =>
    match σ.stack with
    | x :: v :: rest =>
      .ok (chargeMem Gas.veryLow σ.msize [(x, 32)],
        { σ with pc := next, stack := rest, mem := σ.mem.put x (.cons v .nil), msize := σ.msize.grow x 32 })
    | _ => stuck .stack
  | .keccak256 =>
    match σ.stack with
    | x :: .lit len :: rest =>
      .ok (chargeMem (Gas.keccak256 + Gas.keccak256Word * ceilDiv (len % W) 32) σ.msize [(x, len % W)],
        { σ with pc := next, stack := .keccak (readAt σ.mem x (len % W)) :: rest
                 msize := σ.msize.grow x (len % W) })
    | x :: l :: rest =>
      .ok (.growR Gas.keccak256 Gas.keccak256Word 0 l σ.msize [(x, l)],
        { σ with pc := next, stack := .keccakR σ.mem x l :: rest, msize := .afterR σ.msize x l })
    | _ => stuck .stack
  | .mstore8 =>
    match σ.stack with
    | x :: v :: rest =>
      .ok (chargeMem Gas.veryLow σ.msize [(x, 1)],
        { σ with pc := next, stack := rest, mem := σ.mem.put x (Data.mkPart v 31 1 .nil)
                 msize := σ.msize.grow x 1 })
    | _ => stuck .stack
  | .calldatacopy =>
    match σ.stack with
    | d :: o :: .lit n :: rest =>
      .ok (chargeMem (Gas.veryLow + Gas.copy * ceilDiv (n % W) 32) σ.msize [(d, n % W)],
        { σ with pc := next, stack := rest, mem := σ.mem.put d (Data.mkCd (offBase o) (offDisp o) (n % W) .nil)
                 msize := σ.msize.grow d (n % W) })
    | d :: o :: n :: rest =>
      .ok (.growR Gas.veryLow Gas.copy 0 n σ.msize [(d, n)],
        { σ with pc := next, stack := rest, mem := .copy σ.mem d .cd o n, msize := .afterR σ.msize d n })
    | _ => stuck .stack
  | .codecopy =>
    match σ.stack with
    | d :: .lit o :: .lit n :: rest =>
      match cfg.code with
      | some c =>
        .ok (chargeMem (Gas.veryLow + Gas.copy * ceilDiv (n % W) 32) σ.msize [(d, n % W)],
          { σ with pc := next, stack := rest, mem := σ.mem.put d (c.copy (o % W) (n % W))
                   msize := σ.msize.grow d (n % W) })
      | none =>
        .ok (.growR Gas.veryLow Gas.copy 0 (.lit n) σ.msize [(d, .lit n)],
          { σ with pc := next, stack := rest, mem := .copy σ.mem d .code (.lit o) (.lit n)
                   msize := .afterR σ.msize d (.lit n) })
    | d :: o :: n :: rest =>
      .ok (.growR Gas.veryLow Gas.copy 0 n σ.msize [(d, n)],
        { σ with pc := next, stack := rest, mem := .copy σ.mem d .code o n, msize := .afterR σ.msize d n })
    | _ => stuck .stack
  | .extcodecopy =>
    match σ.stack with
    | a :: d :: .lit o :: .lit n :: rest =>
      let j := σ.obs
      .ok (.extcopy [a, d, .lit o, .lit n] σ.msize j,
        { σ with pc := next, stack := rest, obs := j + 1
                 mem := σ.mem.put d (Data.mkRd j 0 (n % W) .nil)
                 msize := σ.msize.grow d (n % W) })
    | a :: d :: o :: n :: rest =>
      let j := σ.obs
      .ok (.extcopy [a, d, o, n] σ.msize j,
        { σ with pc := next, stack := rest, obs := j + 1, mem := .copy σ.mem d (.rd j) (.lit 0) n
                 msize := .afterR σ.msize d n })
    | _ => stuck .stack
  | .returndatacopy =>
    match σ.stack with
    | d :: .lit o :: .lit n :: rest =>
      match σ.rd with
      | some j =>
        .ok (rdCopy j (o % W) (n % W)
            (chargeMem (Gas.veryLow + Gas.returnDataCopy * ceilDiv (n % W) 32) σ.msize [(d, n % W)]),
          { σ with pc := next, stack := rest, mem := σ.mem.put d (Data.mkRd j (o % W) (n % W) .nil)
                   msize := σ.msize.grow d (n % W) })
      | none => stuck .outside
    | d :: o :: n :: rest =>
      match σ.rd with
      | some j =>
        .ok (rdCopyR j o n (.growR Gas.veryLow Gas.returnDataCopy 0 n σ.msize [(d, n)]),
          { σ with pc := next, stack := rest, mem := .copy σ.mem d (.rd j) o n
                   msize := .afterR σ.msize d n })
      | none => stuck .outside
    | _ => stuck .stack
  | .mcopy =>
    match σ.stack with
    | d :: x :: .lit n :: rest =>
      match cfg.missing (some .mcopy) with
      | some f => stuck (.fork f)
      | none =>
        .ok (chargeMem (Gas.veryLow + Gas.copy * ceilDiv (n % W) 32) σ.msize [(x, n % W), (d, n % W)],
          { σ with pc := next, stack := rest, mem := σ.mem.put d (readAt σ.mem x (n % W))
                   msize := σ.msize.grows [(x, n % W), (d, n % W)] })
    | d :: x :: n :: rest =>
      match cfg.missing (some .mcopy) with
      | some f => stuck (.fork f)
      | none =>
        .ok (.growR Gas.veryLow Gas.copy 0 n σ.msize [(x, n), (d, n)],
          { σ with pc := next, stack := rest, mem := .copy σ.mem d .mem x n
                   msize := .afterR (.afterR σ.msize x n) d n })
    | _ => stuck .stack
  | .sload =>
    match σ.stack with
    | k :: rest =>
      if σ.called then
        .ok (.eff .sload [k] [σ.obs], { σ with pc := next, stack := .obs σ.obs :: rest, obs := σ.obs + 1 })
      else .ok (.sload k, { σ with pc := next, stack := .load σ.store k :: rest })
    | _ => stuck .stack
  | .sstore =>
    match σ.stack with
    | k :: v :: rest =>
      .ok (.sstore k v, { σ with pc := next, stack := rest, store := .write σ.store k v })
    | _ => stuck .stack
  | .log n =>
    match σ.stack with
    | x :: .lit len :: more =>
      match takeN n.val more with
      | some (topics, rest) =>
        .ok (fun k => chargeMem (Gas.log + Gas.logData * (len % W) + Gas.logTopic * n.val) σ.msize
              [(x, len % W)] (.log topics (readAt σ.mem x (len % W)) k),
          { σ with pc := next, stack := rest, msize := σ.msize.grow x (len % W) })
      | none => stuck .stack
    | x :: l :: more =>
      match takeN n.val more with
      | some (topics, rest) =>
        .ok (fun k => .growR (Gas.log + Gas.logTopic * n.val) 0 Gas.logData l σ.msize [(x, l)]
              (.logR topics σ.mem x l k),
          { σ with pc := next, stack := rest, msize := .afterR σ.msize x l })
      | none => stuck .stack
    | _ => stuck .stack
  | .exp =>
    match σ.stack with
    | a :: x :: rest =>
      let σ' := { σ with pc := next, stack := mk cfg (.op2 .exp a x) :: rest }
      match x, ev with
      | .lit e, _ => .ok (.charge (expCharge (byteLen (e % W))), σ')
      | x, some f =>
        let n := byteLen (f.word σ.obs 1 % W)
        .ok (fun k => expGuards x n (.charge (expCharge n) k), σ')
      | x, none => .ok (fun k => .growR Gas.exp 0 Gas.expByte (byteLenE 32 x) σ.msize [] k, σ')
    | _ => stuck .stack
  | .msize =>
    match σ.msize with
    | .lit m =>
      if σ.stack.length < 1024 then
        .ok (.charge Gas.base, { σ with pc := next, stack := .lit m :: σ.stack })
      else stuck .stack
    | _ => stuck .size
  | .pc =>
    if σ.stack.length < 1024 then
      .ok (.charge Gas.base, { σ with pc := next, stack := .lit σ.pc :: σ.stack })
    else stuck .stack
  | op =>
    match effSpec op with
    | some (n, m) =>
      match takeN n σ.stack with
      | some (args, rest) =>
        if rest.length + m ≤ 1024 then
          .ok (.eff op args (List.range' σ.obs m),
            { σ with pc := next, stack := (List.range' σ.obs m).map .obs ++ rest, obs := σ.obs + m })
        else stuck .stack
      | none => stuck .stack
    | none =>
      match Op2.ofPlain op, Op1.ofPlain op, Op3.ofPlain op, EnvOp.ofPlain op with
      | some o, _, _, _ =>
        match σ.stack with
        | a :: b :: rest =>
          match cfg.missing o.feature with
          | some f => stuck (.fork f)
          | none => .ok (.charge o.cost, { σ with pc := next, stack := mk cfg (.op2 o a b) :: rest })
        | _ => stuck .stack
      | none, some o, _, _ =>
        match σ.stack with
        | a :: rest =>
          match cfg.missing o.feature with
          | some f => stuck (.fork f)
          | none => .ok (.charge o.cost, { σ with pc := next, stack := mk cfg (.op1 o a) :: rest })
        | _ => stuck .stack
      | none, none, some o, _ =>
        match σ.stack with
        | a :: b :: c :: rest =>
          .ok (.charge Gas.mid, { σ with pc := next, stack := .op3 o a b c :: rest })
        | _ => stuck .stack
      | none, none, none, some e =>
        match cfg.missing e.feature with
        | some f => stuck (.fork f)
        | none =>
          if σ.stack.length < 1024 then
            .ok (.charge Gas.base, { σ with pc := next, stack := mk cfg (.env e) :: σ.stack })
          else stuck .stack
      | none, none, none, none => stuck .outside

/-- A message call over the memory ranges at the operands `io il oo ol`: the `callR` node, and
the state after it. The status word is the next observation `i`, the return data is the call's
(`Env.rd i`), the memory grows over the input and output ranges, and what the call writes to its
output range is its return data's bytes, at most the output length (`Src.out`): exact for every
length of the return data. After it `SLOAD` is an observation (`called`). -/
def callRStep (σ : SymState) (op : MessageOp) (args rest : List Expr) (io il oo ol : Expr) :
    (Tree → Tree) × SymState :=
  let i := σ.obs
  (.callR op args σ.msize σ.mem i,
    { σ with pc := σ.pc + 1, stack := .obs i :: rest, obs := i + 1, rd := some i, called := true
             msize := (σ.msize.growR io il).growR oo ol
             mem := .copy σ.mem oo (.out i) (.lit 0) ol })

/-- A message call. With the four memory operands literal, in `trace` it is the `call` node: the
status word is the next observation `i`, the return data is the call's (`Env.rd i`), the memory
grows over the input and output ranges, and the first `n` bytes of the return data are written to
the output range, `n` the length the call writes in the execution. In `exec` the literal form is
taken only for an empty output range (`n = 0` whatever the return data); any other call is
`callRStep`, whose output write is exact for every length of the return data, so a template
describes a callee that returns fewer bytes than the output length (a token whose `transfer`
returns nothing). After it `SLOAD` is an observation (`called`). -/
def callStep (ev : Option Steps) (σ : SymState) (op : MessageOp) (m : Nat) :
    Except Stuck ((Tree → Tree) × SymState) :=
  let stuck : Stuck.Why → Except Stuck ((Tree → Tree) × SymState) :=
    fun why => .error (σ.stuck (some (.next (.message op))) why)
  match takeN m σ.stack with
  | none => stuck .stack
  | some (args, rest) =>
    match args.drop (m - 4) with
    | [io, .lit is, oo, .lit os] =>
      if ev.isNone ∧ os % W ≠ 0 then .ok (callRStep σ op args rest io (.lit is) oo (.lit os))
      else
        let i := σ.obs
        let n : Nat := match ev with
          | none => os % W
          | some f => min (os % W) (f.rdsize i)
        .ok (.call op args σ.msize (readAt σ.mem io (is % W)) i n,
          { σ with pc := σ.pc + 1, stack := .obs i :: rest, obs := i + 1, rd := some i, called := true
                   msize := σ.msize.grows [(io, is % W), (oo, os % W)]
                   mem := if n = 0 then σ.mem else σ.mem.put oo (.rd i 0 n .nil) })
    | [io, il, oo, ol] => .ok (callRStep σ op args rest io il oo ol)
    | _ => stuck .stack

/-- A creation (`CREATE`, `CREATE2`) whose init code range is literal: the `call` node with the
creation as its operation, and the state after it. The status word (the new address, or zero) is
the next observation `i`, the return data is `Env.rd i` (none after a successful creation, the
child's output after a failed one), the memory grows over the init code's range, and nothing is
written to memory. After it `SLOAD` is an observation (`called`): the init code may call back. -/
def createStep (σ : SymState) (op : MessageOp) (m : Nat) : Except Stuck ((Tree → Tree) × SymState) :=
  let stuck : Stuck.Why → Except Stuck ((Tree → Tree) × SymState) :=
    fun why => .error (σ.stuck (some (.next (.message op))) why)
  match takeN m σ.stack with
  | none => stuck .stack
  | some (args, rest) =>
    match args with
    | _ :: io :: .lit is :: _ =>
      let i := σ.obs
      .ok (.call op args σ.msize (readAt σ.mem io (is % W)) i 0,
        { σ with pc := σ.pc + 1, stack := .obs i :: rest, obs := i + 1, rd := some i, called := true
                 msize := σ.msize.grows [(io, is % W)] })
    | _ :: io :: il :: _ =>
      let i := σ.obs
      .ok (.callR op args σ.msize σ.mem i,
        { σ with pc := σ.pc + 1, stack := .obs i :: rest, obs := i + 1, rd := some i, called := true
                 msize := σ.msize.growR io il })
    | _ => stuck .stack

/-- `STOP`; `RETURN` or `REVERT` of a memory range at literal offsets, read as the words that
cover it (`span`); `SELFDESTRUCT` of the beneficiary on top of the stack, as Jaune's own step. -/
def haltStep (σ : SymState) (h : HaltOp) : Except Stuck Tree :=
  let stuck : Stuck.Why → Except Stuck Tree := fun why => .error (σ.stuck (some (.halt h)) why)
  match h with
  | .stop => .ok .stop
  | .return_ =>
    match σ.stack with
    | x :: .lit len :: _ =>
      .ok (chargeMem 0 σ.msize [(x, len % W)] (.ret (readAt σ.mem x (span (len % W))) (len % W)))
    | x :: l :: _ => .ok (.growR 0 0 0 l σ.msize [(x, l)] (.retR σ.mem x l))
    | _ => stuck .stack
  | .revert =>
    match σ.stack with
    | x :: .lit len :: _ =>
      .ok (chargeMem 0 σ.msize [(x, len % W)] (.revert (readAt σ.mem x (span (len % W))) (len % W)))
    | x :: l :: _ => .ok (.growR 0 0 0 l σ.msize [(x, l)] (.revertR σ.mem x l))
    | _ => stuck .stack
  | .selfdestruct =>
    match σ.stack with
    | x :: _ => .ok (.selfdestruct x σ.msize)
    | [] => stuck .stack

/-- The side of a `JUMPI` on condition `c`: a literal's own, or the one the execution's word `v`
for it takes. -/
def taken (v : Option Nat) (c : Expr) : Option Bool :=
  match c with
  | .lit n => some (n % W != 0)
  | _ => v.map fun d => d % W != 0

/-- The guard that `c` has the side `b`, unless `c` is a literal. -/
def guardCond (c : Expr) (b : Bool) : Tree → Tree :=
  match c with
  | .lit _ => id
  | c => .guard c b

/-! ## Shared subterms -/

/-- A literal, a call data word, a call context word, an observation or a return data size. -/
def Expr.atom : Expr → Bool
  | .lit _ | .arg (.lit _) _ | .env _ | .obs _ | .rdsize _ => true
  | _ => false

/-- An expression `trace` keeps on its stack as it is: an atom, or one word operation on atoms.
Anything larger is shared (`share`). -/
def Expr.small : Expr → Bool
  | .op1 _ a => a.atom
  | .op2 _ a b => a.atom && b.atom
  | .op3 _ a b c => a.atom && b.atom && c.atom
  | e => e.atom

/-- After the instruction lifted from a state whose observation index was `n`, in `trace`: the
next index is `n + 1`, so that in `trace` an observation's index is the number of the instruction
that left it on the stack; and a word on top of the stack that is not small becomes the
observation `.obs n`, under the guard that it equals the word (a shared subterm: every later use
reads `.obs n`). In `exec` nothing changes. -/
def share (ev : Option Steps) (n : Nat) (σ : SymState) : (Tree → Tree) × SymState :=
  match ev, σ.stack with
  | none, _ => (id, σ)
  | some _, e :: rest =>
    if e.small then (id, { σ with obs := n + 1 })
    else (.guard (.op2 .eq (.obs n) e) true, { σ with stack := .obs n :: rest, obs := n + 1 })
  | some _, [] => (id, { σ with obs := n + 1 })

/-- The lift `k` of the rest of the code from `σ'`, the state after an instruction lifted from a
state whose observation index was `n`, after `share`, under the tree `f` of the instruction. -/
def andThen (ev : Option Steps) (n : Nat) (σ' : SymState) (k : SymState → Except Stuck Tree)
    (f : Tree → Tree) : Except Stuck Tree :=
  let (h, σ'') := share ev n σ'
  wrap (f ∘ h) (k σ'')

/-! ## Lifting -/

/-- Lift from a symbolic state. `getOp` is the code's decoder and `jumpOk` accepts only valid jump
destinations (`Reads`). Without `ev` (`exec`) both sides of every branch are lifted and nothing
is guarded; with `ev` (`trace`) one execution is followed, every expression the lifter needs as a
literal is guarded to have the word the execution has there, and words that are not small are
shared. Where the lifter stops, the `Stuck` it returns carries the tree lifted until there. -/
def lift (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (ev : Option Steps) :
    Nat → SymState → Except Stuck Tree
  | 0, σ => .error (σ.stuck (getOp σ.pc) .fuel)
  | fuel + 1, σ =>
    match getOp σ.pc with
    | none => .ok .invalid
    | some (.halt h) =>
      let (g, σ₁) := conc ev (haltLits h) σ
      wrap g (haltStep σ₁ h)
    | some (.jump .jumpdest) =>
      andThen ev σ.obs { σ with pc := σ.pc + 1 } (lift cfg getOp jumpOk ev fuel) (.charge Gas.jumpdest)
    | some (.jump .jump) =>
      match σ.stack with
      | dx :: rest =>
        match litOf (wordAt ev σ 0) dx with
        | some (g, d) =>
          if jumpOk (d % W) then
            andThen ev σ.obs { σ with pc := d % W, stack := rest } (lift cfg getOp jumpOk ev fuel)
              (g ∘ .charge Gas.mid)
          else .error (σ.stuck (some (.jump .jump)) (.jumpdest (d % W)))
        | none => .error (σ.stuck (some (.jump .jump)) (.literal 0))
      | [] => .error (σ.stuck (some (.jump .jump)) .stack)
    | some (.jump .jumpi) =>
      match σ.stack with
      | dx :: c :: rest =>
        match taken (wordAt ev σ 1) c with
        | some false =>
          andThen ev σ.obs { σ with pc := σ.pc + 1, stack := rest } (lift cfg getOp jumpOk ev fuel)
            (guardCond c false ∘ .charge Gas.high)
        | some true =>
          match litOf (wordAt ev σ 0) dx with
          | some (g, d) =>
            if jumpOk (d % W) then
              andThen ev σ.obs { σ with pc := d % W, stack := rest } (lift cfg getOp jumpOk ev fuel)
                (guardCond c true ∘ g ∘ .charge Gas.high)
            else .error (σ.stuck (some (.jump .jumpi)) (.jumpdest (d % W)))
          | none => .error (σ.stuck (some (.jump .jumpi)) (.literal 0))
        | none =>
          match dx with
          | .lit d =>
            if jumpOk (d % W) then
              match andThen ev σ.obs { σ with pc := d % W, stack := rest } (lift cfg getOp jumpOk ev fuel) id,
                  andThen ev σ.obs { σ with pc := σ.pc + 1, stack := rest } (lift cfg getOp jumpOk ev fuel) id with
              | .ok nz, .ok z => .ok (.charge Gas.high (.branch c nz z))
              | .error e, _ => wrap (.guard c true ∘ .charge Gas.high) (.error e)
              | .ok _, .error e => wrap (.guard c false ∘ .charge Gas.high) (.error e)
            else .error (σ.stuck (some (.jump .jumpi)) (.jumpdest (d % W)))
          | _ => .error (σ.stuck (some (.jump .jumpi)) (.literal 0))
      | _ => .error (σ.stuck (some (.jump .jumpi)) .stack)
    | some (.next (.push bs le)) =>
      match cfg.missing (if bs.isEmpty then some .push0 else none) with
      | some f => .error (σ.stuck (some (.next (.push bs le))) (.fork f))
      | none =>
        if σ.stack.length < 1024 then
          andThen ev σ.obs { σ with pc := σ.pc + bs.length + 1, stack := .lit (Bytes.toNat bs) :: σ.stack }
            (lift cfg getOp jumpOk ev fuel) (.charge (SymbolicPush.cost bs))
        else .error (σ.stuck (some (.next (.push bs le))) .stack)
    | some (.next (.plain op)) =>
      let (g, σ₁) := conc ev (plainLits op) σ
      match plainStep cfg ev σ₁ op with
      | .ok (node, σ') => andThen ev σ.obs σ' (lift cfg getOp jumpOk ev fuel) (g ∘ node)
      | .error e => wrap g (.error e)
    | some (.next (.message x)) =>
      match callArity x with
      | some m =>
        let (g, σ₁) := conc ev [m - 4, m - 3, m - 2, m - 1] σ
        match callStep ev σ₁ x m with
        | .ok (node, σ') => andThen ev σ.obs σ' (lift cfg getOp jumpOk ev fuel) (g ∘ node)
        | .error e => wrap g (.error e)
      | none =>
        match createArity x with
        | none => .error (σ.stuck (some (.next (.message x))) .outside)
        | some m =>
          let (g, σ₁) := conc ev [1, 2] σ
          match createStep σ₁ x m with
          | .ok (node, σ') => andThen ev σ.obs σ' (lift cfg getOp jumpOk ev fuel) (g ∘ node)
          | .error e => wrap g (.error e)
    | some (.next n) => .error (σ.stuck (some (.next n)) .outside)

/-- Lift every execution from a symbolic state: both sides of every branch, no guards. -/
def exec (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) :
    Nat → SymState → Except Stuck Tree :=
  lift cfg getOp jumpOk none

/-- Lift along one execution. `ev` gives the execution's stack words before each instruction.
Where the lifter needs a literal (a branch condition, a jump target, a memory offset or length,
the byte size of `EXP`'s exponent) and holds an expression, it reads the execution's word there,
adds the guard that the expression has it, and goes on with the literal. Nothing is assumed of
`ev`: a wrong word yields a tree that is `off` on the run. A word on top of the stack that is not
small is shared (`share`), so the tree's expressions are a DAG written once. -/
def trace (cfg : Cfg) (getOp : Nat → Option Op) (jumpOk : Nat → Bool) (ev : Steps) :
    Nat → SymState → Except Stuck Tree :=
  lift cfg getOp jumpOk (some ev)

/-- The lift succeeded with a closed tree. -/
def Lifted : Except Stuck Tree → Bool
  | .ok t => t.closed
  | .error _ => false

/-! ## Measures of a tree -/

def Tree.paths : Tree → Nat
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .guard _ _ k | .eff _ _ _ k
  | .extcopy _ _ _ k | .call _ _ _ _ _ _ k | .growR _ _ _ _ _ _ k | .logR _ _ _ _ k
  | .callR _ _ _ _ _ k => k.paths
  | .branch _ nz z => nz.paths + z.paths
  | _ => 1

/-- The number of nodes of each kind. -/
structure Census where
  charges : Nat := 0
  sloads : Nat := 0
  sstores : Nat := 0
  logs : Nat := 0
  branches : Nat := 0
  leaves : Nat := 0
  guards : Nat := 0
  effs : Nat := 0
  calls : Nat := 0
  deriving Repr, DecidableEq

def Census.add (a b : Census) : Census :=
  ⟨a.charges + b.charges, a.sloads + b.sloads, a.sstores + b.sstores, a.logs + b.logs,
    a.branches + b.branches, a.leaves + b.leaves, a.guards + b.guards, a.effs + b.effs,
    a.calls + b.calls⟩

def Tree.census : Tree → Census
  | .charge _ k | .grow _ _ _ k | .growR _ _ _ _ _ _ k => Census.add { charges := 1 } k.census
  | .sload _ k => Census.add { sloads := 1 } k.census
  | .sstore _ _ k => Census.add { sstores := 1 } k.census
  | .log _ _ k | .logR _ _ _ _ k => Census.add { logs := 1 } k.census
  | .branch _ nz z => Census.add { branches := 1 } (Census.add nz.census z.census)
  | .guard _ _ k => Census.add { guards := 1 } k.census
  | .extcopy _ _ _ k => Census.add { effs := 1 } k.census
  | .eff _ _ _ k => Census.add { effs := 1 } k.census
  | .call _ _ _ _ _ _ k | .callR _ _ _ _ _ k => Census.add { calls := 1 } k.census
  | _ => { leaves := 1 }

end Dreggference.Evm.Sym
