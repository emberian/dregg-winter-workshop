-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3Wide
import Dreggference.Evm.P3ExitTranscript
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Exit2 gate and affine wiring transcript replay.

The fixed input contains the 168-byte Exit2 or 352-byte ExitP request and 2,600 bytes of
outer proof. The output supplies the root, 21-coordinate point and value to
the bit opening. The two linked wiring evaluators both receive 20 gate
coordinates, 20 witness coordinates, gamma and the projected public words. Their outputs
are the affine constant and weight in P3Wide representation.
-/
namespace Dreggference.Evm.P3ExitAir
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
private def digest (n : EvmStmt) := eKeccakMem (c (state-9)) (eAdd n (c 9))

private def absorb (src len : EvmStmt) := seqList [
  calldataCopy (c (state+32)) src len,
  put state (digest (eAdd (c 32) len))]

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

private def outer (extra : Nat) : EvmStmt := seqList [
  loop 20 [
    put state (digest (c 32)),
    mstore (slot r (g j)) (P3Wide.readMem table (c state))],
  put wt (c 1), put sigma (c 0), put pos (c (200+extra)),
  loop 20 [
    put bytes (eAdd (c 72) (eMul (c 48) (eIsZero (g j)))),
    absorb (g pos) (g bytes), save 0, squeeze t,
    whenDo (eIsZero (g j)) (must (eGt (g t) (c 1)) 1),
    mstore (slot u (g j)) (g t),
    put wt (times (g wt) (eXor (c 1) (eXor (entry r (g j)) (g t)))),
    advance 24 readF],
  absorb (c (1688+extra)) (c 72), mcopy (c (raw+960)) (c state) (c 24), squeeze gamma,
  put state (digest (c 32)), squeeze eta,
  put a (readF (c (1688+extra))), put b (readF (c (1712+extra))), put d (readF (c (1736+extra))),
  put tmp (eXor (times (g a) (g b)) (g d)),
  put tmp (eXor (g sigma) (times (g wt) (g tmp))),
  put tmp (times (g eta) (g tmp)),
  put b (eXor (g b) (times (g gamma) (g d))),
  put sigma (eXor (g tmp) (eXor (g a) (times (g gamma) (g b))))]

-- Both shares have the same wiring weights. Fold their selector first
-- using a linear packet, then perform 20 quadratic reductions. Delay
-- the public constant until the final comparison via wt = product(v).
private def inner (extra : Nat) : EvmStmt := seqList [
  absorb (c (1760+extra)) (c 24), mcopy (c (raw+1152)) (c state) (c 24), squeeze t,
  put wt (g t),
  put sigma (eXor (readF (c (1760+extra))) (times (g t) (g sigma))),
  put pos (c (1784+extra)), put bytes (c 48),
  loop 20 [
    absorb (g pos) (g bytes), save 480, squeeze t,
    mstore (slot v (g j)) (g t),
    advance 24 readF, put wt (times (g wt) (g t))],
  if extra = 0 then calldataCopy (c (raw+984)) (c 0) (c 168)
  else
    -- Twenty projected LE64 words. The amount starts at byte 39 of
    -- the real note. The scope starts at byte 79 of DRGNF5.
    let p := raw+984
    seqList [
      put p (eShl (eCalldataLoad (c 256)) (c 72)),
      put (p+24) (c 0), calldataCopy (c (p+31)) (c 0) (c 32),
      put (p+63) (c (31 <<< 248)),
      calldataCopy (c (p+64)) (c 32) (c 96)]]

-- Mask j occupies the first three words of logical slot 15872 + 4j.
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
    seqList ((List.range 5).map fun i => put k (times (g k) (g (v+32*(15+i)))))]

-- Expand only prefixes with a descendant in [0,64]. The final split
-- also writes an unused sibling at slot 65. A descending pass keeps
-- each unread parent intact as the next level replaces this one.
private def expandMasks := seqList [
  put aux (c 1),
  seqList ((List.range 7).reverse.map fun i => seqList [
    put j (c (1 + (64 >>> (i+1)))),
    whileDo (g j) (seqList [
      dec j 1, put a (entry aux (g j)),
      put b (times (g (v + 32*(i+8))) (g a)),
      put ptr (eAdd (c aux) (eShl (g j) (c 6))),
      mstore (g ptr) (eXor (g a) (g b)), mstore (eAdd (g ptr) (c 32)) (g b)])])]

private def maskWeight := seqList [
  maskBasis, expandMasks,
  put d (g sigma), put sigma (c 0), put pos (c (aux+96)),
  loop 20 [
    put t (entry u (g j)),
    put bytes (eAdd (c 96) (eMul (c 64) (eIsZero (g j)))),
    advance 32 eMload],
  put a (eXor (g (aux+32)) (times (g gamma) (g (aux+64)))),
  put a (eXor (g aux) (times (g gamma) (g a))),
  put b (times (g u) (eXor (g u) (c 1))),
  put mask (times (g k) (eXor (times (g eta) (g sigma)) (times (g a) (g b)))),
  put sigma (g d)]

private def invoke (addr out err size : Nat) := seqList [
  c 64, c out, c size, c raw, c addr, eGas, .prim (.coreOp 0xfa),
  c tmp, .prim (.coreOp 0x52),
  must (g tmp) err, must (eEq eReturndataSize (c 64)) (err+1)]

private def direct (regular ordinary extra : Nat) := seqList [
  invoke regular aux 2 1152, invoke ordinary (aux+64) 4 (if extra = 0 then 1152 else 1144),
  put a (eXor (g aux) (g (aux+64))),
  put b (eXor (g mask) (eXor (g (aux+32)) (g (aux+96))))]

private def finish (extra : Nat) : EvmStmt := seqList [
  put tmp (readF (c (2744+extra))),
  must (eEq (eXor (g sigma) (times (g wt) (g a))) (times (g b) (g tmp))) 6]

-- Profile || round constants (LE) || rho must agree with p3_exit.rs.
-- Hash tag 4 with that prefix, the complete request, and the cap digest.
private def initTranscript (wallet : Bool) :=
  let tag := if wallet then P3ExitTranscript.privateContextTag else P3ExitTranscript.contextTag
  seqList [
  pre 4,
  seqList (tag.zipIdx.map fun (word,i) =>
    put (state+32*i) (c word)),
  calldataCopy (c (state + if wallet then 266 else 268)) (c 0) (c (if wallet then 384 else 200)),
  put state (digest (c (if wallet then 650 else 468))),
  pre 5]

-- The PCS consumes the selector first, then the committed word variable
-- the wiring does not read (zero: the logical words are the first half of
-- each committed share), then variables 19 down to 0.
private def reading (extra : Nat) : EvmStmt := seqList [
  calldataCopy (c aux) (c (168+extra)) (c 32),
  mcopy (c (aux+32)) (c (raw+1152)) (c 24),
  put (aux+56) (c 0),
  loop 20 [
    mcopy (eAdd (c (aux+80)) (eMul (g j) (c 24)))
      (eSub (c (raw+936)) (eMul (g j) (c 24))) (c 24)],
  calldataCopy (c (aux+560)) (c (2744+extra)) (c 24),
  c 584, c aux, .halt .returnOp]

def profile (regular ordinary : Nat) (wallet : Bool) : EvmProg :=
  let extra := if wallet then 184 else 0
  { fns := P3Wide.fns
    main := seqList [
      must (eAnd (eIsZero eCallvalue) (eEq eCalldataSize (c (2768+extra)))) 7,
      -- For ExitP, the atomic router checks the shape, including asset,
      -- amount, destination, empty memo and canonical zero outputs.
      if wallet then .skip else seqList [
        must (eCalldataLoad (c 64)) 10,
        must (eShr (eCalldataLoad (c 128)) (c 128)) 11,
        must (eShr (eCalldataLoad (c 144)) (c 96)) 12,
        must (eIsZero (eShr (eCalldataLoad (c 164)) (c 224))) 13],
      P3Wide.init table, initTranscript wallet,
      outer extra, inner extra, maskWeight, direct regular ordinary extra,
      finish extra, reading extra] }

def prog (regular ordinary : Nat) := profile regular ordinary false

theorem profile_refines (regular ordinary : Nat) (wallet : Bool) (code : ByteArray)
    (hc : (profile regular ordinary wallet).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((profile regular ordinary wallet).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms profile_refines

theorem prog_refines (regular ordinary : Nat) (code : ByteArray)
    (hc : (prog regular ordinary).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog regular ordinary).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.P3ExitAir
