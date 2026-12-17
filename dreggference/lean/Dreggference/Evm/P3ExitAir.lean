-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirCommon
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
open Dreggference.Evm EvmDsl P3AirCommon

private def digest (n : EvmStmt) := eKeccakMem (c (state-9)) (eAdd n (c 9))

private def absorb (src len : EvmStmt) := seqList [
  calldataCopy (c (state+32)) src len,
  put state (digest (eAdd (c 32) len))]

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
      -- Mask j occupies the first three words of logical slot 15872 + 4j.
      outer extra, inner extra, maskWeight 20 65,
      direct regular ordinary 1152 (if extra = 0 then 1152 else 1144),
      finish (2744+extra), reading extra] }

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
