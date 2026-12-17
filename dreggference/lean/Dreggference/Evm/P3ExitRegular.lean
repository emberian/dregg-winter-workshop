-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3WideEqs

/-!
Exit2 round-major wiring. State indices 16r+p cover 16 paths.
384+4r+p covers the three remaining permutations. Final outputs
are at 480+p and 508+p. All states use a stride of 32 words.

Input [[u;20], [v;20], gamma, request] uses LE192 field words.
The last bytes are unused here. ExitP activates the fourth auxiliary port,
uses two short-call halves and adds two permutations in the spare lanes.
Returns the packed affine offset and weight over the hash gates.
-/
namespace Dreggference.Evm.P3ExitRegular
set_option autoImplicit false
open Dreggference.Evm EvmDsl
open Dreggference.Evm.P3EqTable (eqs)
open Dreggference.Evm.P3WideLine (Fx Ln)

private def c := pushNat
private def ld (a : Nat) : Fx := .ld a
private def put (a : Nat) (x : Fx) : Ln := .put a x
private def plus : Fx → Fx → Fx := .xor
private def flip (x : Fx) : Fx := plus .one x
private def mul : Fx → Fx → Fx := .mul
private def cell (p i : Nat) := p + 32*i
private def get (p i : Nat) := ld (cell p i)
private def total (xs : List Fx) : Fx := Fx.total xs

private def u := 0x400
private def v := cell u 20
private def gamma := cell v 20
private def g2 := gamma + 32
private def sameRound := 0xa00
private def nextRound := 0xa20
private def sameLane := 0xa40
private def linear := 0xa60
private def off := 0xa80
private def tmp (i : Nat) := cell 0xc00 i
private def set (i : Nat) := put (tmp i)
private def t (i : Nat) := ld (tmp i)
private def ul := 0x1000
private def vl := 0x1400
private def bitW := 0x1800
private def scratch := 0x1a00
private def corr := 0x2200
private def cols := 0x2a00
private def roundU := 0x2c00
private def roundV := 0x3000
private def weights := 0x3400
private def ports := 0x3800
private def activeU := 0x3820
private def table := 0x4000

-- The points, the equality weights (eqs_spec), the shift correlations and the lanes' stencil:
-- P3WideEqs, shared with P3NativeRegular.
private def readPoints := P3EqTable.readPoints table 41 u gamma
private def shifts := P3EqTable.shifts u v scratch corr
private def lanes := P3EqTable.lanes ul vl cols corr gamma linear sameLane

private def rc : List Nat :=
  [0x1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,
   0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a] ++
   Zku1.rcList

-- Sum the equality weights over matching ports first. In the
-- three-port block the high two coordinates must both be one and
-- the low two cannot both be one. The missing fourth has weight
-- u₀u₁v₀v₁. For Iota we only need the gate side of this marginal.
private def portWeights (wide wallet : Bool) : Ln :=
  let bit := fun src i => get src (11+i)
  let matchBit := fun i => flip (plus (bit u i) (bit v i))
  let low := mul (matchBit 0) (matchBit 1)
  if wide then .seq [
    put ports (mul low (mul (matchBit 2) (matchBit 3))),
    put activeU .one]
  else if wallet then .seq [
    set 5 (mul (bit u 7) (bit u 8)), set 6 (mul (bit v 7) (bit v 8)),
    put ports (mul low (mul (t 5) (t 6))), put activeU (t 5)]
  else .seq [
    set 3 (mul (bit u 0) (bit u 1)), set 4 (mul (bit v 0) (bit v 1)),
    set 5 (mul (bit u 7) (bit u 8)), set 6 (mul (bit v 7) (bit v 8)),
    put ports (mul (plus low (mul (t 3) (t 4))) (mul (t 5) (t 6))),
    put activeU (mul (flip (t 3)) (t 5))]

-- Only the last transition leaves the rectangular block. Its target
-- has round coordinate 30 in the path block and 31 in the other.
private def bank := 0x4000
private def saveReg (i : Nat) := put (cell bank i)
private def reg (i : Nat) := get bank i

-- After the loop: the terminal successor, the sparse permutations' extra
-- successor, then both sums weighted by the ports.
private def blockClose (wide wallet : Bool) : Ln :=
  let terminal := if wide then 30 else 31
  .seq [
    set 4 (plus (t 4) (mul (get roundU 23) (plus (get roundV 24) (get roundV terminal)))),
    -- In the four-port block only bits 11 and 12 select the port.
    -- For ports 2 and 3, round 11 leads to terminal row 30. Keep
    -- the full-round successors for the two sparse permutations.
    if !wide && wallet then .seq [
      saveReg 117 (t 3), saveReg 118 (t 4),
      set 5 (mul (ld activeU) (get u 12)),
      set 6 (mul (mul (get v 18) (get v 19)) (get v 12)),
      set 5 (mul (mul (t 5) (t 6)) (flip (plus (get u 11) (get v 11)))),
      set 6 (mul (get roundU 11) (plus (get roundV 12) (get roundV 30))),
      put nextRound (plus (ld nextRound) (mul (t 5) (t 6)))]
    else .seq [],
    put sameRound (plus (ld sameRound) (mul (t 3) (ld ports))),
    put nextRound (plus (ld nextRound) (mul (t 4) (ld ports)))]

private def blockRounds (wide wallet : Bool) : EvmStmt :=
  let start := if wide then 15 else 13
  let tE := fun i => eMload (c (tmp i))
  let uRow := eMload (tE 0)
  seqList [
    (portWeights wide wallet).stmt,
    eqs (cell u start) roundU 5, eqs (cell v start) roundV 5,
    mstore (c (tmp 0)) (c roundU), mstore (c (tmp 1)) (c roundV), mstore (c (tmp 2)) (c weights),
    (set 3 .zero).stmt, (set 4 .zero).stmt,
    whileDo (eLt (tE 0) (c (cell roundU 24))) (seqList [
      mstore (c (tmp 3)) (eXor (tE 3) (P3Wide.times uRow (eMload (tE 1)))),
      mstore (c (tmp 4)) (eXor (tE 4) (P3Wide.times uRow (eMload (eAdd (tE 1) (c 32))))),
      mstore (tE 2) (if wide then uRow else eXor (eMload (tE 2)) (P3Wide.times uRow (ld activeU).stmt)),
      mstore (c (tmp 0)) (eAdd (tE 0) (c 32)), mstore (c (tmp 1)) (eAdd (tE 1) (c 32)),
      mstore (c (tmp 2)) (eAdd (tE 2) (c 32))]),
    (blockClose wide wallet).stmt]

private def iota (p : Nat) : Ln :=
  .seq (set 6 .zero :: (List.range 7).map fun i =>
    let rows := (List.range 24).filterMap fun k =>
      if rc[k]!.testBit (2^i-1) then some (get p k) else none
    set 6 (plus (t 6) (mul (get bitW i) (total rows))))

-- After both blocks: the lanes against the round weights, the bit weights,
-- the sparse permutations' share and the round constants.
private def constantTail (wallet : Bool) : Ln :=
  let x := get u
  let w := get weights
  let lanes := total ((List.range 25).map (get ul))
  .seq [
    put off (mul lanes (total ((List.range 24).map w))),
    put bitW .one,
    .seq ((List.range 6).map fun i => put (cell bitW (i+1)) (mul (get bitW i) (x i))),
    set 0 .one,
    .seq ([5,4,3,2,1,0].flatMap fun i =>
      [set 0 (mul (t 0) (flip (x i))), put (cell bitW i) (mul (get bitW i) (t 0))]),
    if wallet then .seq [
      saveReg 119 (total ((List.range 24).map (get roundU))),
      iota roundU, saveReg 120 (t 6),
      -- In the first twelve rows ports 2 and 3 use Keccak-p[1600,12].
      -- Shift their share of each gate weight to the final 12 constants.
      set 4 (mul (ld activeU) (get u 12)),
      .seq ((List.range 12).map fun k => .seq [
        set 5 (mul (t 4) (get roundU k)),
        put (cell weights k) (plus (w k) (t 5)),
        put (cell weights (k+12)) (plus (w (k+12)) (t 5))])]
    else .seq [],
    iota weights,
    put off (plus (ld off) (mul (mul (ld g2) (ld ul)) (t 6)))]

private def constantPart (wallet : Bool) : EvmStmt :=
  seqList [blockRounds true wallet, blockRounds false wallet, (constantTail wallet).stmt]

private def close : Ln := .seq [
  set 0 (mul (ld linear) (ld sameRound)),
  set 1 (mul (ld g2) (mul (ld sameLane) (ld corr))),
  set 2 (plus (t 0) (mul (ld nextRound) (t 1)))]

private def evaluatePoint (wallet : Bool) := seqList [
  eqs (cell u 6) ul 5, eqs (cell v 6) vl 5,
  constantPart wallet, shifts, lanes.stmt, close.stmt]

def prog : EvmProg := {
  fns := P3Wide.fns
  main := seqList [
    require (eAnd (eIsZero eCallvalue) (eEq eCalldataSize (c 1152))) "InvalidExitRegularWiring()",
    readPoints, evaluatePoint false, returnWords [(ld off).stmt, (t 2).stmt]]
}

-- Static program generated from the two additional 24-round dummy
-- permutations. Inputs 117 through 120 were saved before correcting
-- the short calls. Reuse the field decoder's table after the last read.
structure Sparse where
  ops : List (Nat × Nat × Nat)
  offset : Nat
  linearAt : Nat

-- Compile eight fixed DAG edges per word. The high bit distinguishes
-- multiplication from addition. The remaining bits are byte addresses
-- in the packed register bank, always below 0x8000 in this profile.
def extra (plan : Sparse) :=
  let copy := fun i p n => mcopy (c (cell bank i)) (c p) (c (32*n))
  let stream := 0x8000
  let tE := fun i => eMload (c (tmp i))
  let pair := eMload (tE 0)
  let x := eMload (eAnd (eShr pair (c 240)) (c 32767))
  let y := eMload (eAnd (eShr pair (c 224)) (c 65535))
  let words := (List.range ((plan.ops.length+7)/8)).map fun k =>
    let word := (List.range 8).foldl (fun z i =>
      match plan.ops[8*k+i]? with
      | none => z <<< 32
      | some (op,l,r) =>
        (z <<< 32) + (op <<< 31) + ((cell bank l) <<< 16) + cell bank r) (0 : Nat)
    mstore (c (cell stream k)) (c word)
  seqList [
    (saveReg 0 .zero).stmt, (saveReg 1 .one).stmt,
    copy 2 u 41, copy 43 (cell ul 25) 5, copy 48 (cell vl 25) 5,
    copy 53 corr 64, seqList words,
    mstore (c (tmp 0)) (c stream), mstore (c (tmp 1)) (c (cell bank 121)),
    whileDo (eLt (tE 0) (c (stream+4*plan.ops.length))) (seqList [
      ifThenElse (eShr pair (c 255))
        (mstore (tE 1) (P3Wide.times x y))
        (mstore (tE 1) (eXor x y)),
      mstore (c (tmp 0)) (eAdd (tE 0) (c 4)), mstore (c (tmp 1)) (eAdd (tE 1) (c 32))]),
    returnWords [(plus (ld off) (reg plan.offset)).stmt, (plus (t 2) (reg plan.linearAt)).stmt]]

def privateProfile (plan : Sparse) : EvmProg := {
  fns := P3Wide.fns
  main := seqList [
    require (eAnd (eIsZero eCallvalue) (eEq eCalldataSize (c 1152))) "InvalidExitRegularWiring()",
    readPoints, evaluatePoint true, extra plan]
}

theorem privateProfile_refines (plan : Sparse) (code : ByteArray)
    (hc : (privateProfile plan).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((privateProfile plan).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms privateProfile_refines

theorem prog_refines (code : ByteArray) (hc : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines

end Dreggference.Evm.P3ExitRegular
