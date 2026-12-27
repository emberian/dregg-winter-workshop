-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirInvoke
import Dsig.Tactics.StdAxioms

/-!
# Contracts with storage and calls, by weakest precondition

`EvmStraight` gives straight-line code over a fixed world its meaning. This module adds what a
contract does to the world: a small statement language `Cmd` (word expressions over call data,
storage, named memory words and Keccak; storage writes; branches; loops; reverts; events; value
transfers; message calls; raw static calls, as a precompile takes them), its compiler `Cmd.comp` to `EvmStmt`, and `wp`, a weakest precondition over an
abstract state of the 48 memory words and Jaune's world.

`Cmd.sound`: if `wp ctx Z Rv c Q σ` holds, then running `c.comp` under Jaune from a frame state that
represents `σ` halts exceptionally (gas, stack, a write in a static frame), or reverts and then `Rv`
holds, or finishes with an output and world that satisfy `Z`, or continues in a state that
represents some `σ'` with `Q σ'`. `Cmd.run_sound` carries it to the compiled bytes. With
`Rv := False` the theorem says that no path reverts.

A message call is not axiomatized: `Ran` is a completed run of Jaune's own `CALL` or `STATICCALL`
from the caller's world on the stated target, value and input bytes, with success status and a
reply of the stated words. `Ran.child` opens it for a target that is not a precompile or a
delegation: the target's code ran on that input from the caller's world and finished with those
words. Events are emitted but `wp` does not speak of them.
-/

namespace Dreggference.Evm.Wp
open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.Straight
open Dreggference.Evm.ViewCall Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3WideTimes (word word_length toNat_word rd_upd_word rd_upd_apart)
open Dreggference.Evm.P3WideRead (hp hq cond_st branch_st)
open Dreggference.Evm.Tactics (EvmHoare IsRevertOrHalt hoare_seq hoare_weaken hoare_skip)
set_option autoImplicit false

/-! ## Syntax -/

/-- Words read from the call and block context. -/
inductive Env where
  | caller | value | time | self | chain | cdsize | balance
  deriving DecidableEq, Repr

inductive Bin where
  | add | sub | mul | lt | gt | eq | and | or | xor
  /-- `shl a k = a <<< k`. -/
  | shl
  /-- `shr a k = a >>> k`. -/
  | shr
  deriving DecidableEq, Repr

mutual
inductive Exp where
  | lit (n : Nat)
  | var (i : Fin 48)
  | env (e : Env)
  | sload (k : Exp)
  /-- The call-data word at a byte offset. -/
  | cd (o : Exp)
  | isz (a : Exp)
  | bin (op : Bin) (a b : Exp)
  /-- Keccak-256 of the first `len` bytes of the words. -/
  | hash (len : Nat) (a : Args)
  /-- Keccak-256 of a range of the call data. -/
  | hashCd (off len : Exp)
inductive Args where
  | nil
  | cons (e : Exp) (r : Args)
end

/-- One piece of the input of a raw static call, of a length known when the statement is written. -/
inductive Piece where
  /-- The first `n` bytes of the words `a`. -/
  | words (n : Nat) (a : Args)
  /-- `n` bytes of the call data from `o` on, zero past its end. -/
  | data (n : Nat) (o : Exp)
  /-- `n` bytes: the `l` bytes of the call data from `o` on, cut or filled up with zeros to `n`. -/
  | pad (n : Nat) (o l : Exp)

/-- How many bytes a piece is. -/
def Piece.len : Piece → Nat
  | .words n _ | .data n _ | .pad n _ _ => n

def Args.ofList : List Exp → Args
  | [] => .nil
  | e :: l => .cons e (.ofList l)

instance : Coe (List Exp) Args := ⟨Args.ofList⟩
instance (n : Nat) : OfNat Exp n := ⟨.lit n⟩

def Args.size : Args → Nat
  | .nil => 0
  | .cons _ r => r.size + 1

inductive Cmd where
  | skip
  | seq (a b : Cmd)
  | set (i : Fin 48) (e : Exp)
  | sstore (k x : Exp)
  | ite (c : Exp) (a b : Cmd)
  /-- Revert with a four-byte selector and ABI words. -/
  | revert (sel : Nat) (a : Args)
  | stop
  | ret (a : Args)
  | log (topics data : Args)
  /-- `CALL` of `to` with a value and no input; a failed call reverts with `err`. -/
  | pay (to amt : Exp) (err : Nat)
  /-- `CALL` (value 0) or `STATICCALL` of `to` with a selector, ABI words and optionally a call-data
  range (shorter than `2^64` bytes) as the tail of a `bytes` argument; the reply words go to `out`. A
  failed call or a short reply reverts with the selector `err` and the words `ea`. -/
  | call (static : Bool) (to : Exp) (sel : Nat) (a : Args) (tail : Option (Exp × Exp))
      (out : List (Fin 48)) (err : Nat) (ea : Args := .nil)
  /-- `STATICCALL` of the address `to` on the bytes of the pieces and nothing before them; the reply words
  go to `out`. A failed call or a short reply reverts with the selector `err` and the words `ea`. -/
  | raw (to : Nat) (input : List Piece) (out : List (Fin 48)) (err : Nat) (ea : Args := .nil)
  /-- As long as `c` is not zero, `b`. -/
  | loop (c : Exp) (b : Cmd)

/-- Go on when `c` is not zero, revert otherwise. -/
def Cmd.require (c : Exp) (sel : Nat) (a : Args := .nil) : Cmd := .ite c .skip (.revert sel a)

def Cmd.block : List Cmd → Cmd
  | [] => .skip
  | [c] => c
  | c :: l => .seq c (.block l)

/-! ## Compiler -/

def Env.op : Env → UInt8
  | .caller => 0x33 | .value => 0x34 | .time => 0x42 | .self => 0x30 | .chain => 0x46
  | .cdsize => 0x36 | .balance => 0x47

def opS (b : UInt8) : EvmStmt := .prim (.coreOp b)

/-- `MSTORE` of the top word at `a`. -/
def putAt (a : Nat) : EvmStmt := .seq (pushNat a) (opS 0x52)

/-- `MSTORE` of the top `n` words at `b`, `b + 32`, ... -/
def storeArgs : Nat → Nat → EvmStmt
  | _, 0 => .skip
  | b, n + 1 => .seq (putAt b) (storeArgs (b + 32) n)

mutual
def Exp.comp : Exp → EvmStmt
  | .lit n => pushNat n
  | .var i => getVar i.val
  | .env e => opS e.op
  | .sload k => .seq k.comp (opS 0x54)
  | .cd o => .seq o.comp (opS 0x35)
  | .isz a => .seq a.comp (opS 0x15)
  | .bin op a b => match op with
    | .add => .seq b.comp (.seq a.comp (opS 0x01))
    | .sub => .seq b.comp (.seq a.comp (opS 0x03))
    | .mul => .seq b.comp (.seq a.comp (opS 0x02))
    | .lt => .seq b.comp (.seq a.comp (opS 0x10))
    | .gt => .seq b.comp (.seq a.comp (opS 0x11))
    | .eq => .seq b.comp (.seq a.comp (opS 0x14))
    | .and => .seq b.comp (.seq a.comp (opS 0x16))
    | .or => .seq b.comp (.seq a.comp (opS 0x17))
    | .xor => .seq b.comp (.seq a.comp (opS 0x18))
    | .shl => .seq a.comp (.seq b.comp (opS 0x1b))
    | .shr => .seq a.comp (.seq b.comp (opS 0x1c))
  | .hash len a => .seq a.comp (.seq (storeArgs 0x600 a.size)
      (.seq (pushNat len) (.seq (pushNat 0x600) (opS 0x20))))
  | .hashCd o l => .seq l.comp (.seq (opS 0x80) (.seq o.comp (.seq (pushNat 0x1000)
      (.seq (opS 0x37) (.seq (pushNat 0x1000) (opS 0x20))))))
/-- The words, the first on top. -/
def Args.comp : Args → EvmStmt
  | .nil => .skip
  | .cons e r => .seq r.comp e.comp
end

def revertS (sel : Nat) (a : Args) : EvmStmt :=
  .seq a.comp (.seq (pushNat (sel <<< 224)) (.seq (putAt 0xe00) (.seq (storeArgs 0xe04 a.size)
    (.seq (pushNat (4 + 32 * a.size)) (.seq (pushNat 0xe00) (.halt .revertOp))))))

/-- Go on when the top word is not zero, revert otherwise. -/
def orRevert (err : Nat) (ea : Args := .nil) : EvmStmt := .ifNz .skip (revertS err ea)

def loadOut : Nat → List (Fin 48) → EvmStmt
  | _, [] => .skip
  | a, i :: l => .seq (.seq (eMload (pushNat a)) (putAt (32 * i.val))) (loadOut (a + 32) l)

/-- The input of a call at `0x1000`, from the stack `args ..., [off, len]`; leaves its size. -/
def inputS (sel n : Nat) (tail : Bool) : EvmStmt :=
  .seq (pushNat (sel <<< 224)) (.seq (putAt 0x1000) (.seq (storeArgs 0x1004 n)
    (if tail then
      let b := 0x1004 + 32 * n
      seqList [
        pushNat 0, opS 0x82, pushNat b, opS 0x01, opS 0x52,            -- a zero word past the range
        opS 0x81, opS 0x90, pushNat b, opS 0x37,                       -- the range
        pushNat 31, opS 0x01, pushNat 5, opS 0x1c, pushNat 5, opS 0x1b, pushNat (4 + 32 * n), opS 0x01]
    else pushNat (4 + 32 * n))))

/-- After a call and `RETURNDATASIZE`: the reply's length and the status word are on top of three
spent words. -/
def afterCall (n err : Nat) (ea : Args) (out : List (Fin 48)) : EvmStmt :=
  .seq (.seq (pushNat (32 * n)) (.seq (opS 0x90) (.seq (opS 0x10) (opS 0x15)))) (.seq (orRevert err ea)
    (.seq (orRevert err ea) (.seq (.seq (opS 0x50) (.seq (opS 0x50) (opS 0x50))) (loadOut 0xc00 out))))

/-- What a piece takes from the stack. -/
def Piece.args : Piece → Args
  | .words _ a => a
  | .data _ o => .cons o .nil
  | .pad _ o l => .cons o (.cons l .nil)

/-- The words of the pieces, those of the first on top. -/
def evalPieces : List Piece → EvmStmt
  | [] => .skip
  | p :: ps => .seq (evalPieces ps) p.args.comp

/-- `n` zero words from `b` on. -/
def zeros : Nat → Nat → EvmStmt
  | _, 0 => .skip
  | b, n + 1 => .seq (.seq (pushNat 0) (putAt b)) (zeros (b + 32) n)

/-- A piece at `b`, from its words on the stack. -/
def Piece.write (b : Nat) : Piece → EvmStmt
  | .words _ a => storeArgs b a.size
  | .data n _ => seqList [pushNat n, opS 0x90, pushNat b, opS 0x37]
  | .pad n _ _ => .seq (zeros b ((n + 31) / 32)) (seqList [pushNat b, opS 0x37])

/-- The pieces one after another from `b` on. What a piece writes past its length, the next ones overwrite. -/
def writePieces : Nat → List Piece → EvmStmt
  | _, [] => .skip
  | b, p :: ps => .seq (p.write b) (writePieces (b + p.len) ps)

/-- How many bytes the pieces are. -/
def piecesLen (ps : List Piece) : Nat := (ps.map Piece.len).sum

def Cmd.comp : Cmd → EvmStmt
  | .skip => .skip
  | .seq a b => .seq a.comp b.comp
  | .set i e => .seq e.comp (putAt (32 * i.val))
  | .sstore k x => .seq x.comp (.seq k.comp (opS 0x55))
  | .ite c a b => .seq c.comp (.ifNz a.comp b.comp)
  | .revert sel a => revertS sel a
  | .stop => .halt .stop
  | .ret a => .seq a.comp (.seq (storeArgs 0xc00 a.size)
      (.seq (pushNat (32 * a.size)) (.seq (pushNat 0xc00) (.halt .returnOp))))
  | .log t d => .seq t.comp (.seq d.comp (.seq (storeArgs 0xc00 d.size)
      (.seq (pushNat (32 * d.size)) (.seq (pushNat 0xc00) (opS (UInt8.ofNat (0xa0 + t.size)))))))
  | .pay to amt err => .seq to.comp (.seq amt.comp (.seq (pushNat 0) (.seq
      (seqList [pushNat 0, pushNat 0xc00, opS 0x82, pushNat 0x1000, opS 0x85, opS 0x87])
      (.seq (opS 0x5a) (.seq (.seq (opS 0xf1) (opS 0x3d)) (afterCall 0 err .nil []))))))
  | .call st to sel a tail out err ea =>
    .seq to.comp (.seq (pushNat 0) (.seq
      (match tail with
        | some (o, l) => .seq l.comp (.seq (.seq (pushNat (2 ^ 64)) (.seq (opS 0x81) (opS 0x10))) (.seq (orRevert err ea) o.comp))
        | none => .skip)
      (.seq a.comp (.seq (inputS sel a.size tail.isSome) (.seq
        (seqList ([pushNat (32 * out.length), pushNat 0xc00, opS 0x82, pushNat 0x1000] ++
          if st then [opS 0x86] else [opS 0x85, opS 0x87]))
        (.seq (opS 0x5a) (.seq (.seq (opS (if st then 0xfa else 0xf1)) (opS 0x3d)) (afterCall out.length err ea out))))))))
  | .raw to ps out err ea => .seq (evalPieces ps) (.seq (writePieces 0x1000 ps) (.seq
      (seqList [pushNat 0, pushNat 0, pushNat 0, pushNat (32 * out.length), pushNat 0xc00, pushNat (piecesLen ps), pushNat 0x1000, pushNat to])
      (.seq (opS 0x5a) (.seq (.seq (opS 0xfa) (opS 0x3d)) (afterCall out.length err ea out)))))
  | .loop c b => .whileNz c.comp b.comp

/-! ## Meaning -/

/-- The 48 memory words and the world. -/
structure St where
  v : Fin 48 → Nat
  w : World

def St.set (σ : St) (i : Fin 48) (x : Nat) : St := { σ with v := fun j => if j = i then x else σ.v j }

@[simp] theorem St.set_v (σ : St) (i j : Fin 48) (x : Nat) :
    (σ.set i x).v j = if j = i then x else σ.v j := rfl
@[simp] theorem St.set_w (σ : St) (i : Fin 48) (x : Nat) : (σ.set i x).w = σ.w := rfl

variable (ctx : CallContext)

/-- A storage word of the running account. -/
def slot (w : World) (k : Nat) : Nat :=
  ((Jaune.State.get w.state ctx.recipient).storage.get (Nat.toU256 k)).toNat

/-- The world after `SSTORE`. -/
def write (w : World) (k x : Nat) : World :=
  { w with state := w.state.setStorageValue ctx.recipient (Nat.toU256 k) (Nat.toU256 x)
           storageWrites := w.storageWrites.insert (ctx.recipient, Nat.toU256 k) }

def Env.ev (w : World) : Env → Nat
  | .caller => ctx.caller.toU256.toNat
  | .value => ctx.value.toNat
  | .time => ctx.block.timestamp.toNat
  | .self => ctx.recipient.toU256.toNat
  | .chain => (Jaune.UInt64.toU256 ctx.block.chainId).toNat
  | .cdsize => (Nat.toU256 ctx.calldata.length).toNat
  | .balance => (Jaune.State.get w.state ctx.recipient).balance.toNat

def Bin.ev : Bin → Nat → Nat → Nat
  | .add, a, b => (a + b) % 2 ^ 256
  | .sub, a, b => (2 ^ 256 + a - b) % 2 ^ 256
  | .mul, a, b => (a * b) % 2 ^ 256
  | .lt, a, b => if a < b then 1 else 0
  | .gt, a, b => if b < a then 1 else 0
  | .eq, a, b => if a = b then 1 else 0
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => (a <<< b) % 2 ^ 256
  | .shr, a, b => a >>> b

/-- The bytes of a list of ABI words. -/
def abi (l : List Nat) : Bytes := l.flatMap word

/-- Keccak-256 as a number. -/
def keccakNat (b : Bytes) : Nat := (Bytes.keccak b).toNat

/-- A range of the call data, zero past its end. -/
def cdRange (o n : Nat) : Bytes := ctx.calldata.sliceD o n 0

mutual
def Exp.ev (σ : St) : Exp → Nat
  | .lit n => n % 2 ^ 256
  | .var i => σ.v i
  | .env e => e.ev ctx σ.w
  | .sload k => slot ctx σ.w (k.ev σ)
  | .cd o => Bytes.toNat (cdRange ctx (o.ev σ) 32)
  | .isz a => if a.ev σ = 0 then 1 else 0
  | .bin op a b => op.ev (a.ev σ) (b.ev σ)
  | .hash len a => keccakNat ((abi (a.ev σ)).take len)
  | .hashCd o l => keccakNat (cdRange ctx (o.ev σ) (l.ev σ))
def Args.ev (σ : St) : Args → List Nat
  | .nil => []
  | .cons e r => e.ev σ :: r.ev σ
end

mutual
/-- The static sizes the compiler relies on. -/
def Exp.ok : Exp → Bool
  | .lit _ | .var _ | .env _ => true
  | .sload a | .cd a | .isz a => a.ok
  | .bin _ a b => a.ok && b.ok
  | .hash len a => a.ok && decide (a.size ≤ 48) && decide (len ≤ 32 * a.size)
  | .hashCd a b => a.ok && b.ok
def Args.ok : Args → Bool
  | .nil => true
  | .cons e r => e.ok && r.ok
end

def Piece.ok : Piece → Bool
  | .words n a => a.ok && decide (a.size ≤ 48) && decide (n ≤ 32 * a.size)
  | .data _ o => o.ok
  | .pad _ o l => o.ok && l.ok

def Cmd.ok : Cmd → Bool
  | .skip | .stop => true
  | .seq a b => a.ok && b.ok
  | .set _ e => e.ok
  | .sstore k x => k.ok && x.ok
  | .ite c a b => c.ok && a.ok && b.ok
  | .revert _ a => a.ok && decide (a.size ≤ 8)
  | .ret a => a.ok && decide (a.size ≤ 16)
  | .log t d => t.ok && d.ok && decide (t.size ≤ 4) && decide (d.size ≤ 16)
  | .pay a b _ => a.ok && b.ok
  | .call _ to _ a tail out _ ea => to.ok && a.ok && decide (a.size ≤ 16) && decide (out.length ≤ 8) && ea.ok && decide (ea.size ≤ 8) &&
      (match tail with | some (o, l) => o.ok && l.ok | none => true)
  | .raw to ps out _ ea => ps.all Piece.ok && decide (piecesLen ps ≤ 2 ^ 16) && decide (to < 2 ^ 160) && decide (out.length ≤ 8) &&
      ea.ok && decide (ea.size ≤ 8)
  | .loop c b => c.ok && b.ok

/-- `ceil (n / 32) * 32`. -/
def pad32 (n : Nat) : Nat := (n + 31) / 32 * 32

/-- The input of a message call: a selector, ABI words, and a range padded with zeros. -/
def callInput (sel : Nat) (l : List Nat) (tail : Bytes) : Bytes :=
  (word (sel * 2 ^ 224)).take 4 ++ abi l ++ tail ++ List.replicate (pad32 tail.length - tail.length) 0

/-- The bytes of a piece. -/
def Piece.ev (σ : St) : Piece → Bytes
  | .words n a => (abi (a.ev ctx σ)).take n
  | .data n o => cdRange ctx (o.ev ctx σ) n
  | .pad n o l => (cdRange ctx (o.ev ctx σ) (l.ev ctx σ) ++ List.replicate n 0).take n

/-- The input of a raw static call. -/
def rawInput (σ : St) (ps : List Piece) : Bytes := ps.flatMap (Piece.ev ctx σ)

/-- **A completed message call of the running frame**: Jaune's `CALL` or `STATICCALL`, from the
world `w`, of the account `to` with value `val` on the bytes `input`, completes with success status,
in the world `w'`, and `outs` are the first words of its reply. -/
def Ran (static : Bool) (w w' : World) (to val : Nat) (input : Bytes) (outs : List Nat) : Prop :=
  ∃ (s t : Frame.State) (g : U256) (rest rest' : List U256), s.world = w ∧
    s.machine.stack = g :: Nat.toU256 to :: ((if static then [] else [Nat.toU256 val]) ++
      Nat.toU256 0x1000 :: Nat.toU256 input.length :: Nat.toU256 0xc00 :: Nat.toU256 (32 * outs.length) :: rest) ∧
    rd (mb s.machine.memory) 0x1000 input.length = input ∧
    runNextOpJaune ctx s (.message (if static then .staticcall else .call)) = .cont t ∧
    (∃ f, f ≠ 0 ∧ t.machine.stack = f :: rest') ∧ t.world = w' ∧
    32 * outs.length ≤ (Nat.toU256 t.machine.returnData.length).toNat ∧
    outs = (List.range outs.length).map fun i => val' (mb t.machine.memory) (0xc00 + 32 * i)
where val' := P3OrdinaryRun.val

/-- Store the reply words. -/
def St.sets (σ : St) : List (Fin 48) → List Nat → St
  | i :: is, x :: xs => (σ.set i x).sets is xs
  | _, _ => σ

/-- **Weakest precondition.** `Z` is what a finished frame's output words and world must satisfy,
`Rv` what a revert requires. A loop asks for an invariant and says nothing about its end: a run without
one halts for gas. -/
def wp (Z : List Nat → World → Prop) (Rv : Prop) : Cmd → (St → Prop) → St → Prop
  | .skip, Q, σ => Q σ
  | .seq a b, Q, σ => wp Z Rv a (wp Z Rv b Q) σ
  | .set i e, Q, σ => Q (σ.set i (e.ev ctx σ))
  | .sstore k x, Q, σ => ctx.isStatic = false → Q { σ with w := write ctx σ.w (k.ev ctx σ) (x.ev ctx σ) }
  | .ite c a b, Q, σ => (c.ev ctx σ ≠ 0 → wp Z Rv a Q σ) ∧ (c.ev ctx σ = 0 → wp Z Rv b Q σ)
  | .revert _ _, _, _ => Rv
  | .stop, _, σ => Z [] σ.w
  | .ret a, _, σ => Z (a.ev ctx σ) σ.w
  | .log _ _, Q, σ => Q σ
  | .pay to amt _, Q, σ => Rv ∧ ∀ w', Ran ctx false σ.w w' (to.ev ctx σ) (amt.ev ctx σ) [] [] → Q { σ with w := w' }
  | .call st to sel a tail out _ _, Q, σ => Rv ∧ ∀ w' outs, outs.length = out.length →
      (match tail with
        | none => Ran ctx st σ.w w' (to.ev ctx σ) 0 (callInput sel (a.ev ctx σ) []) outs
        | some (o, l) => l.ev ctx σ < 2 ^ 64 ∧
            Ran ctx st σ.w w' (to.ev ctx σ) 0 (callInput sel (a.ev ctx σ) (cdRange ctx (o.ev ctx σ) (l.ev ctx σ))) outs) →
      Q ({ σ with w := w' }.sets out outs)
  | .raw to ps out _ _, Q, σ => Rv ∧ ∀ w' outs, outs.length = out.length →
      Ran ctx true σ.w w' to 0 (rawInput ctx σ ps) outs → Q ({ σ with w := w' }.sets out outs)
  | .loop c b, Q, σ => ∃ I : St → Prop, I σ ∧ (∀ τ, I τ → c.ev ctx τ ≠ 0 → wp Z Rv b I τ) ∧ ∀ τ, I τ → c.ev ctx τ = 0 → Q τ

end Dreggference.Evm.Wp
