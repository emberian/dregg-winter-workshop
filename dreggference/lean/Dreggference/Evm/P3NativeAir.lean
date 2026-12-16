-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3Wide
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
DWWP3N01 direct gate and wiring reductions. The public statement (352 bytes)
and bit commitment (32) precede the gate packets (1632), endpoint claims
(72), wiring packets (1080) and proposed reading (24). On success this
contract returns a pending root, point and value. Authenticating that exact
608-byte statement and applying the vault policy are separate obligations.

The compiler theorem relates this DSL program to its Jaune execution.
NativePaymentSound gives the interactive algebra separately.
-/
namespace Dreggference.Evm.P3NativeAir
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def c := pushNat
private def g (p : Nat) := eMload (c p)
private def put (p : Nat) := mstore (c p)
private def inc (p n : Nat) := put p (eAdd (g p) (c n))
private def dec (p n : Nat) := put p (eSub (g p) (c n))
private def slot (p : Nat) (j : EvmStmt) := eAdd (c p) (eShl j (c 5))
private def entry (p : Nat) (j : EvmStmt) := eMload (slot p j)
private def times := P3Wide.times
private def must (p : EvmStmt) (n : Nat) :=
  unlessDo p (seqList [put 0 (c n), c 32, c 0, .halt .revertOp])

-- P3Wide owns scratch below 0x400. Coordinate arrays are packed field
-- values in 32-byte slots. The linked evaluators take 24-byte LE fields.
private def j := 0x400
private def pos := 0x420
private def bytes := 0x440
private def t := 0x460
private def sigma := 0x480
private def wt := 0x4a0
private def gamma := 0x4c0
private def eta := 0x4e0
private def ptr := 0x500
private def poly := 0x520
private def linear := 0x540
private def coef := 0x560
private def a := 0x580
private def b := 0x5a0
private def d := 0x5c0
private def tmp := 0x5e0
private def k := 0x600
private def mask := 0x620
private def state := 0x800
private def r := 0xa00
private def u := 0xd00
private def v := 0x1000
private def raw := 0x1300
private def aux := 0x1900
private def table := 0x2400
private def readF := P3Wide.readF table

private def loop (n : Nat) (body : List EvmStmt) := seqList [
  put j (c 0), whileDo (eLt (g j) (c n)) (seqList (body ++ [inc j 1]))]

private def pre (tag : Nat) := put (state-32) (c (0x445757503353303300+tag))
private def digest (salted : Bool) (n : EvmStmt) :=
  if salted then eKeccakMem (c (state-9)) (eAdd n (c 9))
  else eKeccakMem (c state) n

private def absorb (salted : Bool) (src len : EvmStmt) := seqList [
  calldataCopy (c (state+32)) src len,
  put state (digest salted (eAdd (c 32) len))]

private def squeeze (dst : Nat) := put dst (P3Wide.readMem table (c state))
private def save (offset : Nat) :=
  mcopy (eAdd (c (raw+offset)) (eMul (g j) (c 24))) (c state) (c 24)

-- The ascending packet stores c0,c2,...,cd. Recover the linear term
-- from the running claim and start Horner at cd. The mask recurrence
-- uses the same circuit, with the previous mask as its incoming claim.
private def advance (stride : Nat) (load : EvmStmt → EvmStmt) :=
  let first := eAdd (g pos) (c stride)
  seqList [
    put ptr (eSub (eAdd (g pos) (g bytes)) (c stride)),
    put poly (load (g ptr)), put linear (eXor (g sigma) (g poly)),
    whileDo (eGt (g ptr) first) (seqList [
      dec ptr stride, put coef (load (g ptr)),
      put linear (eXor (g linear) (g coef)),
      put poly (eXor (g coef) (times (g poly) (g t)))]),
    put poly (eXor (g linear) (times (g poly) (g t))),
    put sigma (eXor (load (g pos)) (times (g t) (g poly))),
    put pos (eAdd (g pos) (g bytes))]

private def outer (salted : Bool) := seqList [
  loop 22 [
    put state (digest salted (c 32)),
    mstore (slot r (g j)) (P3Wide.readMem table (c state))],
  put wt (c 1), put sigma (c 0), put pos (c 384),
  loop 22 [
    put bytes (eAdd (c 72) (eMul (c 48) (eIsZero (g j)))),
    absorb salted (g pos) (g bytes), save 0, squeeze t,
    whenDo (eIsZero (g j)) (must (eGt (g t) (c 1)) 1),
    mstore (slot u (g j)) (g t),
    put wt (times (g wt) (eXor (c 1) (eXor (entry r (g j)) (g t)))),
    advance 24 readF],
  absorb salted (c 2016) (c 72), mcopy (c (raw+1080)) (c state) (c 24), squeeze gamma,
  put state (digest salted (c 32)), squeeze eta,
  put a (readF (c 2016)), put b (readF (c 2040)), put d (readF (c 2064)),
  put tmp (eXor (times (g a) (g b)) (g d)),
  put tmp (eXor (g sigma) (times (g wt) (g tmp))),
  put tmp (times (g eta) (g tmp)),
  put b (eXor (g b) (times (g gamma) (g d))),
  put sigma (eXor (g tmp) (eXor (g a) (times (g gamma) (g b))))]

-- Both shares have the same wiring weights. Fold their selector first
-- using a linear packet, then perform 22 quadratic reductions. Delay
-- the public constant until the final comparison via wt = product(v).
private def inner (salted : Bool) := seqList [
  absorb salted (c 2088) (c 24), mcopy (c (raw+1056)) (c state) (c 24), squeeze t,
  put (v+704) (g t), put wt (g t),
  put sigma (eXor (readF (c 2088)) (times (g t) (g sigma))),
  put pos (c 2112), put bytes (c 48),
  loop 22 [
    absorb salted (g pos) (g bytes), save 528, squeeze t,
    mstore (slot v (g j)) (g t),
    advance 24 readF, put wt (times (g wt) (g t))],
  calldataCopy (c (raw+1104)) (c 0) (c 352)]

-- Mask j occupies the first three words of logical slot 65024 + 4j.
-- The low six bit coordinates select monomials 1,X,...,X^63. The two
-- limb coordinates select 1,Y,Y² in the packed extension.
private def maskBasis :=
  let factor := fun i => eXor (c 1)
    (times (g (v+32*i)) (c (P3Wide.pack64 (1 <<< (1 <<< i)) ^^^ 1)))
  let lo := g (v+6*32)
  let hi := g (v+7*32)
  seqList [
    put k (factor 0),
    seqList ((List.range 5).map fun i => put k (times (g k) (factor (i+1)))),
    put tmp (times lo hi),
    put a (eXor (c 1) (eXor lo (eXor hi (g tmp)))),
    put a (eXor (g a) (eXor (times (c 4) (eXor lo (g tmp)))
                             (times (c 16) (eXor hi (g tmp))))),
    put k (times (g k) (g a)),
    seqList ((List.range 7).map fun i => put k (times (g k) (g (v+32*(15+i)))))]

-- Expand only prefixes with a descendant in [0,70]. The final split
-- also writes an unused sibling at slot 71. A descending pass keeps
-- each unread parent intact as the next level replaces this one.
private def expandMasks := seqList [
  put aux (c 1),
  seqList ((List.range 7).reverse.map fun i => seqList [
    put j (c (1 + (70 >>> (i+1)))),
    whileDo (g j) (seqList [
      dec j 1, put a (entry aux (g j)),
      put b (times (g (v + 32*(i+8))) (g a)),
      put ptr (eAdd (c aux) (eShl (g j) (c 6))),
      mstore (g ptr) (eXor (g a) (g b)), mstore (eAdd (g ptr) (c 32)) (g b)])])]

private def maskWeight := seqList [
  maskBasis, expandMasks,
  put d (g sigma), put sigma (c 0), put pos (c (aux+96)),
  loop 22 [
    put t (entry u (g j)),
    put bytes (eAdd (c 96) (eMul (c 64) (eIsZero (g j)))),
    advance 32 eMload],
  put a (eXor (g (aux+32)) (times (g gamma) (g (aux+64)))),
  put a (eXor (g aux) (times (g gamma) (g a))),
  put b (times (g u) (eXor (g u) (c 1))),
  put mask (times (g k) (eXor (times (g eta) (g sigma)) (times (g a) (g b)))),
  put sigma (g d)]

private def invoke (addr out err : Nat) := seqList [
  c 64, c out, c 1456, c raw, c addr, eGas, .prim (.coreOp 0xfa),
  c tmp, .prim (.coreOp 0x52),
  must (g tmp) err, must (eEq eReturndataSize (c 64)) (err+1)]

private def direct (regular ordinary : Nat) := seqList [
  invoke regular aux 2, invoke ordinary (aux+64) 4,
  put a (eXor (g aux) (g (aux+64))),
  put b (eXor (g mask) (eXor (g (aux+32)) (g (aux+96))))]

-- Lookup binds both answers to the exact raw coordinates and statement
-- reconstructed here. The mask, final equation and PCS remain per child.
private def fromBook (book : Nat) := seqList [
  calldataCopy (c (raw+1456)) (c 3192) (c 192),
  c 64,c aux,c 1648,c raw,c book,eGas,.prim (.coreOp 0xfa),
  must .skip 8, must (eEq eReturndataSize (c 64)) 9,
  put a (g aux), put b (eXor (g mask) (g (aux+32)))]

private def finish := seqList [
  put tmp (readF (c 3168)),
  must (eEq (eXor (g sigma) (times (g wt) (g a))) (times (g b) (g tmp))) 6]

-- The PCS consumes the selector first, then variables 21 down to 0.
private def reading := seqList [
  calldataCopy (c aux) (c 352) (c 32),
  loop 23 [
    mcopy (eAdd (c (aux+32)) (eMul (g j) (c 24)))
      (eSub (c (raw+1056)) (eMul (g j) (c 24))) (c 24)],
  calldataCopy (c (aux+584)) (c 3168) (c 24),
  c 608, c aux, .halt .returnOp]

def profile (salted : Bool) (program regular ordinary book : Nat) : EvmProg :=
  { fns := P3Wide.fns
    main := seqList [
      must (eAnd (eIsZero eCallvalue)
        (if book == 0 then eEq eCalldataSize (c 3192) else
          eOr (eEq eCalldataSize (c 3192)) (eEq eCalldataSize (c 3384)))) 7,
      P3Wide.init table,
      put state (c program),
      if salted then pre 4 else .skip, absorb salted (c 0) (c 384),
      if salted then pre 5 else .skip,
      outer salted, inner salted, maskWeight,
      if book == 0 then direct regular ordinary else
        ifThenElse (eEq eCalldataSize (c 3384)) (fromBook book) (direct regular ordinary),
      finish, reading] }

def linked := profile false

def prog (program regular ordinary : Nat) := linked program regular ordinary 0

theorem prog_refines (program regular ordinary : Nat) (code : ByteArray)
    (hc : (prog program regular ordinary).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog program regular ordinary).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines

theorem linked_refines (p r o b : Nat) (code : ByteArray)
    (hc : (linked p r o b).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,s⟩) ((linked p r o b).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty
#assert_std_axioms linked_refines


theorem profile_refines (s : Bool) (p r o b : Nat) (code : ByteArray)
    (hc : (profile s p r o b).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,frame⟩) ((profile s p r o b).eval ctx frame) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode frame hEmpty
#assert_std_axioms profile_refines
end Dreggference.Evm.P3NativeAir
