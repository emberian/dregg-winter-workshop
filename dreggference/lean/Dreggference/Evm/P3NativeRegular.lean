-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Zku1SemVmVerifier
import Dreggference.Evm.P3Wide

/-!
Public wiring for the direct payment's 42 full and six short Keccak ports.

Input: low-bit-first gate point u[22], witness point v[23], gamma
(24 bytes per field element, three little-endian Poly64s), and the
352-byte public statement. Output: packed WIDE offset and matrix weight
for A + gamma B + gamma² C over the hash rows alone.

Bit / lane / round / port have widths 6 / 5 / 5 / 6. Each logical trace
word is the XOR of its shares. Both share branches have the same matrix
coefficient, so (1 + v[22]) + v[22] = 1 eliminates the share coordinate.
The separate ordinary-row evaluator must bind the public statement.

`prog_refines` relates compiled bytecode to the DSL execution. The
matrix identity is tested separately against the dense gate evaluator.
-/
namespace Dreggference.Evm.P3NativeRegular
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def c := pushNat
private def ld (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def inc (a d : Nat) := put a (eAdd (ld a) (c d))
private def plus := eXor
private def flip (x : EvmStmt) := plus (c 1) x
private def mul := P3Wide.times
private def cell (p i : Nat) := p + 32*i
private def get (p i : Nat) := ld (cell p i)
private def total (xs : List EvmStmt) := xs.foldl plus (c 0)

-- Work area above P3Wide's arithmetic scratch.
private def u := 0x400
private def v := cell u 22
private def gamma := cell v 23
private def g2 := gamma + 32
private def fullPorts := 0xa00
private def allPorts := 0xa20
private def sameRound := 0xa40
private def nextRound := 0xa60
private def sameLane := 0xa80
private def linear := 0xaa0
private def off := 0xac0
private def tmp (i : Nat) := cell 0xc00 i
private def set (i : Nat) := put (tmp i)
private def t (i : Nat) := ld (tmp i)
private def ul := 0x1000
private def vl := 0x1400
private def ut := 0x1800
private def vt := 0x1c00
private def bitW := 0x2000
private def scratch := 0x2400
private def corr := 0x2c00
private def cols := 0x3400
private def table := 0x3800

private def readPoints := seqList [
  P3Wide.init table, set 0 (c 0), set 1 (c u),
  whileDo (eLt (t 0) (c (46*24))) (seqList [
    mstore (t 1) (P3Wide.readF table (t 0)), inc (tmp 0) 24, inc (tmp 1) 32]),
  put g2 (mul (ld gamma) (ld gamma))]

-- Build multilinear equality weights using one product per internal node.
private def eqs (src dst n : Nat) := seqList [
  put dst (c 1),
  seqList ((List.range n).map fun i =>
    let step := 32*2^i
    seqList [
      set 0 (c dst),
      whileDo (eLt (t 0) (c (dst+step))) (seqList [
        set 1 (eMload (t 0)), set 2 (mul (t 1) (get src i)),
        mstore (t 0) (plus (t 1) (t 2)),
        mstore (eAdd (t 0) (c step)) (t 2), inc (tmp 0) 32])])]

-- C(s) = sum_z eq(u,z+s mod 64) eq(v,z) over the six bit coordinates.
-- For shift 2s+1 the low bit can carry into the next old position.
private def shifts :=
  let first := plus (get u 5) (get v 5)
  seqList [
    put scratch (flip first), put (scratch+32) first,
    seqList ((List.range 5).map fun k =>
      let i := 4-k
      let step := 64*2^k
      let src := if k%2 = 0 then scratch else corr
      let dst := if k%2 = 0 then corr else scratch
      seqList [
        set 0 (c 0), set 1 (c dst),
        set 2 (mul (get v i) (flip (get u i))),
        set 3 (plus (get u i) (get v i)),
        whileDo (eLt (t 0) (c step)) (seqList [
          set 4 (eMload (eAdd (c src) (t 0))),
          set 5 (eMload (eAdd (c src) (eAnd (eAdd (t 0) (c 32)) (c (step-1))))),
          set 6 (mul (t 4) (t 3)),
          mstore (t 1) (plus (t 4) (t 6)),
          mstore (eAdd (t 1) (c 32)) (plus (t 6) (mul (t 2) (plus (t 4) (t 5)))),
          inc (tmp 0) 32, inc (tmp 1) 64])])]

-- Inner products of port weights on [0,42) and [0,48). The first 32
-- align directly. In the following 16, split the first ten as 8 + 2.
private def ports :=
  let x := fun i => get u (16+i)
  let y := fun i => get v (16+i)
  let eqBit := fun i => flip (plus (x i) (y i))
  let zero := fun i => mul (flip (x i)) (flip (y i))
  let one := fun i => mul (x i) (y i)
  seqList [
    set 0 (mul (mul (eqBit 0) (eqBit 1)) (eqBit 2)),
    set 1 (mul (t 0) (eqBit 3)),
    set 2 (mul (mul (t 1) (eqBit 4)) (zero 5)),
    set 3 (mul (one 5) (zero 4)),
    put allPorts (plus (t 2) (mul (t 1) (t 3))),
    set 4 (mul (mul (one 3) (eqBit 0)) (mul (zero 1) (zero 2))),
    put fullPorts (plus (t 2) (mul (t 3) (plus (t 4) (mul (t 0) (zero 3)))))]

private def rc : List Nat :=
  [0x1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,
   0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a] ++
   Zku1.rcList

-- Iota is sparse: only bits at 2^k-1, k=0,...,6, can be nonzero.
-- Compute these seven equality entries with shared prefixes and suffixes.
private def iotas (start : Nat) :=
  total ((List.range 7).map fun k =>
    let rows := (List.range 12).filterMap fun i =>
      if rc[start+i]!.testBit (2^k-1) then some (get ut (start+i)) else none
    mul (get bitW k) (total rows))

private def constantPart :=
  let x := get u
  let lanes := total ((List.range 25).map (get ul))
  seqList [
    put bitW (c 1),
    seqList ((List.range 6).map fun i => put (cell bitW (i+1)) (mul (get bitW i) (x i))),
    set 0 (c 1),
    seqList ([5,4,3,2,1,0].flatMap fun i =>
      [set 0 (mul (t 0) (flip (x i))), put (cell bitW i) (mul (get bitW i) (t 0))]),
    set 0 (flip (mul (x 21) (x 20))),
    set 1 (mul (mul (x 21) (flip (x 20)))
      (mul (x 19) (flip (mul (flip (x 18)) (flip (x 17)))))),
    set 2 (plus (t 0) (t 1)),
    set 3 (mul (flip (x 15)) (flip (mul (x 13) (x 14)))),
    set 4 (plus (t 3) (flip (mul (x 14) (x 15)))),
    set 5 (mul (ld g2) (ld ul)), set 6 lanes,
    set 7 (plus (mul (t 6) (t 3)) (mul (t 5) (iotas 0))),
    set 8 (plus (mul (t 6) (t 4)) (mul (t 5) (iotas 12))),
    put off (plus (mul (t 2) (t 7)) (mul (t 0) (t 8)))]

-- Group the round number as six blocks of four. The first three
-- blocks include only full-round ports. Increment of the low pair
-- either stays within its block or advances the high three bits.
private def rounds :=
  let a := get u 11
  let b := get v 11
  let d := get u 12
  let e := get v 12
  let eq1 := flip (plus d e)
  seqList [
    eqs (cell u 13) ut 3, eqs (cell v 13) vt 3,
    set 0 (c 0), set 1 (c 0),
    seqList ((List.range 6).flatMap fun i =>
      [set 2 (mul (ld (if i < 3 then fullPorts else allPorts)) (get ut i)),
       set 0 (plus (t 0) (mul (t 2) (get vt i))),
       set 1 (plus (t 1) (mul (t 2) (get vt (i+1))))]),
    set 2 (mul a (flip b)),
    set 3 (mul eq1 (flip (plus a b))),
    set 4 (plus (mul eq1 (mul (flip a) b)) (mul (t 2) (mul (flip d) e))),
    set 5 (mul (t 2) (mul d (flip e))),
    put sameRound (mul (t 0) (t 3)),
    put nextRound (plus (mul (t 1) (t 5)) (mul (t 0) (t 4)))]

-- Pull each term B[dst] back through pi, rho and theta. In chi it
-- contributes to A at dst-1, to B at dst-2 and to C at dst.
private def lanes :=
  let lane := fun i => get ul i
  let witness := fun i => get vl i
  seqList [
    seqList ((List.range 5).map fun j =>
      put (cell cols j) (total ((List.range 5).map fun y => witness (5*y+j)))),
    put linear (c 0), put sameLane (c 0),
    seqList (Zku1.piTable.flatMap fun (dst,i,s) =>
      let prev := fun n => 5*(dst/5) + (dst+5-n)%5
      [set 0 (plus (lane (prev 1)) (mul (ld gamma)
        (plus (lane (prev 2)) (mul (ld gamma) (lane dst))))),
       set 1 (mul (plus (witness i) (get cols ((i+4)%5))) (get corr s)),
       set 2 (mul (get cols ((i+1)%5)) (get corr ((s+1)%64))),
       put linear (plus (ld linear) (mul (t 0) (plus (t 1) (t 2)))),
       put sameLane (plus (ld sameLane) (mul (lane i) (witness i)))])]

private def evaluatePoint := seqList [
    eqs (cell u 6) ul 5, eqs (cell v 6) vl 5,
    eqs (cell u 11) ut 5, constantPart, ports, rounds, shifts, lanes,
    set 0 (mul (ld linear) (ld sameRound)),
    set 1 (mul (ld g2) (mul (ld sameLane) (ld corr))),
    set 2 (plus (t 0) (mul (ld nextRound) (t 1)))]

-- At the folded point the first 46 field elements feed both maps.
-- Only the ordinary evaluator consumes the remaining 44 projections.
def joint (ordinary : Nat) : EvmProg := {
  fns := P3Wide.fns
  main := seqList [
    require (eAnd (eIsZero eCallvalue) (eEq eCalldataSize (c 2880))) "InvalidPoint()",
    calldataCopy (c u) (c 0) (c (46*32)),
    put g2 (mul (ld gamma) (ld gamma)),evaluatePoint,
    calldataCopy (c table) (c 0) (c 2880),
    c 64,c table,c 2880,c table,c ordinary,eGas,.prim (.coreOp 0xfa),
    require .skip "OrdinaryFailed()",
    require (eEq eReturndataSize (c 64)) "OrdinaryFailed()",
    returnWords [plus (ld off) (ld table),plus (t 2) (ld (table+32))]] }

def prog : EvmProg := {
  fns := P3Wide.fns
  main := seqList [
    require (eAnd (eIsZero eCallvalue) (eEq eCalldataSize (c 1456))) "InvalidRegularWiring()",
    readPoints,evaluatePoint,returnWords [ld off,t 2]]
}

theorem prog_refines (code : ByteArray) (hc : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines

theorem joint_refines (addr : Nat) (code : ByteArray)
    (hc : (joint addr).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,s⟩) ((joint addr).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty
#assert_std_axioms joint_refines

end Dreggference.Evm.P3NativeRegular
