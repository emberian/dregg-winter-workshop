-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Zku1SemVmVerifier
import Dreggference.Evm.P3Wide

/-!
Public Keccak wiring for Exit1. Each port occupies 25 successive states
with stride 32. For a state index k = 25*p + r, active gates occupy
the first 25 lanes when p < 19 and r < 24.

Input [[u;20], [v;20], gamma, request] uses LE192 field words.
The 168-byte request participates in the ordinary evaluator.
Returns the packed affine offset and weight over the hash gates.
-/
namespace Dreggference.Evm.P3ExitRegular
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
private def lowU := 0x2c00
private def lowV := 0x2e00
private def highU := 0x3000
private def highV := 0x3400
private def subsets := 0x3800
private def maskWords := 0x4000
private def lowProducts := 0x4400
private def table := 0x4800

private def readPoints := seqList [
  P3Wide.init table, set 0 (c 0), set 1 (c u),
  whileDo (eLt (t 0) (c (41*24))) (seqList [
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

private def rc : List Nat :=
  [0x1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,
   0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a] ++
   Zku1.rcList

private def active (k : Nat) := k < 475 && k%25 < 24

-- Store one 16-bit mask for each high bucket, in ascending order.
-- The zero padding above k=474 means both k and k+1 fit nine bits.
private def maskWord (base : Nat) (take : Nat → Bool) : Nat :=
  (List.range 256).foldl (fun acc i =>
    if active (base+i) && take (base+i) then acc ||| 2^(255-i/16*16-15+i%16)
    else acc) 0

private def masks (dst : Nat) (take : Nat → Bool) :=
  seqList [put dst (c (maskWord 0 take)), put (dst+32) (c (maskWord 256 take))]

-- Each table stores all subsets of four adjacent weights. A mask
-- of sixteen weights then reads four words and XORs their values.
private def subset (input dst : Nat) := seqList ((List.range 4).map fun j =>
  let block := dst + 512*j
  seqList [put block (c 0),
    seqList ((List.range 4).flatMap fun i =>
      (List.range (2^i)).map fun a =>
        put (cell block (a+2^i)) (plus (get block a) (get input (4*j+i))))])

private def bucket (src : Nat) : EvmStmt :=
  eAnd (eShr (eMload (eAdd (c src) (t 0))) (c 240)) (c 65535)

private def selected (src : Nat) (m : EvmStmt) := seqList [
  set 3 m,
  total ((List.range 4).map fun j =>
    let nibble := eAnd (eShr (t 3) (c (4*j))) (c 15)
    eMload (eAdd (c (src + 512*j)) (eShl nibble (c 5))))]

private def productRounds := seqList [
  eqs (cell u 11) lowU 4, eqs (cell v 11) lowV 4,
  eqs (cell u 15) highU 5, eqs (cell v 15) highV 5,
  masks maskWords (fun _ => true),
  -- Keep the lowest four bits in each bucket. The fifth carry occurs
  -- exactly when those bits are all ones.
  seqList ((List.range 16).map fun i =>
    put (cell lowProducts i) (mul (get lowU i) (get lowV i))),
  subset lowProducts subsets,
  put sameRound (c 0), set 0 (c 0),set 1 (c highU),set 2 (c highV),
  whileDo (eLt (t 0) (c 60)) (seqList [
    put sameRound (plus (ld sameRound)
      (mul (mul (eMload (t 1)) (eMload (t 2))) (selected subsets (bucket maskWords)))),
    inc (tmp 0) 2, inc (tmp 1) 32,inc (tmp 2) 32]),
  seqList ((List.range 15).map fun i =>
    put (cell lowProducts i) (mul (get lowU i) (get lowV (i+1)))),
  put (cell lowProducts 15) (c 0),
  subset lowProducts subsets,
  set 4 (mul (get lowU 15) (get lowV 0)),
  put nextRound (c 0),set 0 (c 0),set 1 (c highU),set 2 (c highV),
  whileDo (eLt (t 0) (c 60)) (seqList [
    set 5 (mul (eMload (t 2)) (selected subsets (bucket maskWords))),
    whenDo (eAnd (bucket maskWords) (c 32768)) (set 5
      (plus (t 5) (mul (t 4) (eMload (eAdd (t 2) (c 32)))))),
    put nextRound (plus (ld nextRound) (mul (eMload (t 1)) (t 5))),
    inc (tmp 0) 2,inc (tmp 1) 32,inc (tmp 2) 32])]

-- Collect gate-point weights by round number. The coefficient of X^r
-- in the product below modulo X^25 - 1 sums all k congruent to r.
-- Remove the 37 excess states, then use residues 0 through 23 only.
private def residues :=
  let left := subsets
  let right := subsets+1024
  seqList [put left (c 1), seqList ((List.range 9).map fun i =>
    let src := if i%2 = 0 then left else right
    let dst := if i%2 = 0 then right else left
    let stride := 2^i%25
    seqList [
      calldataCopy (c dst) eCalldataSize (c 800),
      set 0 (c 0),set 1 (c stride),
      whileDo (eLt (t 0) (c (min 25 (2^i)))) (seqList [
        set 2 (eAdd (c dst) (eShl (t 0) (c 5))),
        set 3 (eAdd (c dst) (eShl (t 1) (c 5))),
        set 4 (eMload (eAdd (c src) (eShl (t 0) (c 5)))),
        set 5 (mul (t 4) (get u (11+i))),
        mstore (t 2) (plus (eMload (t 2)) (plus (t 4) (t 5))),
        mstore (t 3) (plus (eMload (t 3)) (t 5)),
        inc (tmp 0) 1,inc (tmp 1) 1,whenDo (eEq (t 1) (c 25)) (set 1 (c 0))])]),
    seqList ((List.range 37).map fun i =>
      let k := 475+i
      let r := cell right (k%25)
      put r (plus (ld r) (mul (get lowU (k%16)) (get highU (k/16)))))]

private def constantPart :=
  let x := get u
  let w := get (subsets+1024)
  let lanes := total ((List.range 25).map (get ul))
  seqList [
    residues,
    put off (mul lanes (total ((List.range 24).map w))),
    put bitW (c 1),
    seqList ((List.range 6).map fun i => put (cell bitW (i+1)) (mul (get bitW i) (x i))),
    set 0 (c 1),
    seqList ([5,4,3,2,1,0].flatMap fun i =>
      [set 0 (mul (t 0) (flip (x i))), put (cell bitW i) (mul (get bitW i) (t 0))]),
    set 6 (c 0),
    seqList ((List.range 7).map fun i =>
      let rows := (List.range 24).filterMap fun k =>
        if rc[k]!.testBit (2^i-1) then some (w k) else none
      set 6 (plus (t 6) (mul (get bitW i) (total rows)))),
    put off (plus (ld off) (mul (mul (ld g2) (ld ul)) (t 6)))]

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
  productRounds, constantPart, shifts, lanes,
  set 0 (mul (ld linear) (ld sameRound)),
  set 1 (mul (ld g2) (mul (ld sameLane) (ld corr))),
  set 2 (plus (t 0) (mul (ld nextRound) (t 1)))]

def prog : EvmProg := {
  fns := P3Wide.fns
  main := seqList [
    require (eAnd (eIsZero eCallvalue) (eEq eCalldataSize (c 1152))) "InvalidExitRegularWiring()",
    readPoints, evaluatePoint, returnWords [ld off, t 2]]
}

theorem prog_refines (code : ByteArray) (hc : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines

end Dreggference.Evm.P3ExitRegular
