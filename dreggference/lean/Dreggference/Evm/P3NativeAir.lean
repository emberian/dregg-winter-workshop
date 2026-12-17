-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3AirCommon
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
open Dreggference.Evm EvmDsl P3AirCommon

private def digest (salted : Bool) (n : EvmStmt) :=
  if salted then eKeccakMem (c (state-9)) (eAdd n (c 9))
  else eKeccakMem (c state) n

private def absorb (salted : Bool) (src len : EvmStmt) := seqList [
  calldataCopy (c (state+32)) src len,
  put state (digest salted (eAdd (c 32) len))]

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

-- Lookup binds both answers to the exact raw coordinates and statement
-- reconstructed here. The mask, final equation and PCS remain per child.
private def fromBook (book : Nat) := seqList [
  calldataCopy (c (raw+1456)) (c 3192) (c 192),
  c 64,c aux,c 1648,c raw,c book,eGas,.prim (.coreOp 0xfa),
  must .skip 8, must (eEq eReturndataSize (c 64)) 9,
  put a (g aux), put b (eXor (g mask) (g (aux+32)))]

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
      -- Mask j occupies the first three words of logical slot 65024 + 4j.
      outer salted, inner salted, maskWeight 22 71,
      if book == 0 then direct regular ordinary 1456 1456 else
        ifThenElse (eEq eCalldataSize (c 3384)) (fromBook book) (direct regular ordinary 1456 1456),
      finish 3168, reading] }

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
