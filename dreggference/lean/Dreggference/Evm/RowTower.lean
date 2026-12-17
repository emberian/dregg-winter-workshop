-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.RowPage
import Dreggference.Evm.RowRadix

/-!
GF320 arithmetic on a public verifier page. Only the internal representation
changes. Each 64-bit coefficient is two binary polynomials in the two low
bits of each byte. The quintic and all serialized bits stay unchanged.
-/
namespace Dreggference.Evm.RowTower
set_option autoImplicit false
open Dreggference.Evm EvmDsl Zku1

private def op (n : Nat) : EvmStmt := .prim (.coreOp (UInt8.ofNat n))
private def c := pushNat
private def ld (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def inc (a i : Nat) := put a (eAdd (ld a) (c i))
private def mask := (2^256-1)/255
private def modulus := 2^256-2^56-2^24-2^16-1
private def coeff := 2^200

-- Compute the three quintic products low, high, and low+high.
-- Each plane keeps its ten inputs on the stack for all 15 products.
private def component (a side : Nat) :=
  let x := ld a
  eAnd (if side = 0 then x else if side = 1 then eShr x (c 1)
    else eXor x (eShr x (c 1))) (c mask)

private def term (j above : Nat) := op (0x7f+10-j+above)
private def buf (i : Nat) := 0x2000+32*i
private def planeOut (side i : Nat) := 0x2200+160*side+32*i
private def plane (side : Nat) : EvmStmt :=
  let diag (i : Nat) := eMulMod (term i 2) (term (5+i) 1) (c modulus)
  let cross (i j : Nat) := eMulMod
    (eXor (term i 3) (term j 2)) (eXor (term (5+i) 2) (term (5+j) 1)) (c modulus)
  let r (i : Nat) := ld (buf i)
  let save (i : Nat) := put (buf i)
  let result (i : Nat) := put (planeOut side i)
  let inputs := [mEA,mEB].flatMap fun src =>
    (List.range 5).map fun i => component (src+32*i) side
  seqList (inputs ++ ((List.range 5).map fun i => save i (diag i)) ++ [
    save 5 (eXor (r 0) (r 1)), save 6 (eXor (r 5) (r 2)), save 7 (eXor (r 6) (r 3)),
    save 8 (cross 1 4), save 8 (eXor (r 8) (cross 2 3)),
    save 9 (cross 2 4), save 10 (cross 3 4),
    result 0 (eXor (r 7) (r 8)),
    result 1 (eXor (eXor (r 7) (r 4)) (eXor (r 9) (cross 0 1))),
    result 2 (eXor (eXor (r 0) (r 4)) (eXor (eXor (r 8) (r 10)) (cross 0 2))),
    save 11 (cross 0 3), save 12 (cross 0 4),
    result 3 (eXor (eXor (r 5) (r 9)) (eXor (r 11) (cross 1 2))),
    result 4 (eXor (eXor (r 6) (r 10)) (eXor (r 12) (cross 1 3)))] ++
    List.replicate 10 (op 0x50))

private def times : EvmFn := {
  name := "_quintic"
  body := seqList ([plane 0, plane 1, plane 2] ++ ((List.range 5).map fun i =>
    let p (j : Nat) := ld (planeOut j i)
    let lo := eXor (p 0) (eMulMod (eAnd (p 1) (c mask)) (c coeff) (c modulus))
    let hi := eXor (p 0) (p 2)
    put (mER+32*i) (eOr (eAnd lo (c mask)) (eShl (eAnd hi (c mask)) (c 1)))))
}

-- A 64 KiB byte table has room between the output and registers. The
-- generators occupy slots 128..135 only until the final doubling.
private def table := 0x10000
private def tab := 0x3100
private def src := 0x3120
private def delta := 0x3140
private def loc := 0x3160
private def val := 0x3180
def word := 0x31a0
private def next := 0x3040
private def instruction := 0x3060

def populate (basis : List Nat) : EvmStmt := seqList [
  seqList (basis.zipIdx.map fun (x,i) =>
    put (table+8192*(i/8)+4096+32*(i%8)) (c x)),
  put tab (c table),
  whileDo (eLt (ld tab) (c (table+65536))) (seqList [
    put loc (eAdd (ld tab) (c 4096)), put delta (c 32), mstore (ld tab) (c 0),
    whileDo (eLt (ld delta) (c 8192)) (seqList [
      put val (eMload (ld loc)), inc loc 32, put src (ld tab),
      whileDo (eLt (ld src) (eAdd (ld tab) (ld delta))) (seqList [
        seqList ((List.range 8).map fun i =>
          let p := eAdd (ld src) (c (32*i))
          mstore (eAdd p (ld delta)) (eXor (eMload p) (ld val))),
        inc src 256]),
      put delta (eShl (ld delta) (c 1))]),
    inc tab 8192])]

def lookup (start step : Nat) :=
  let get (i : Nat) :=
    let shift := start+step*i
    let address := if shift < 5 then eShl (ld word) (c (5-shift))
      else eShr (ld word) (c (shift-5))
    eMload (eAdd (c (table+8192*i)) (eAnd address (c 8160)))
  (List.range 7).foldl (fun s j => eXor s (get (j+1))) (get 0)

private def load := seqList ((List.range 5).flatMap fun i => [
  put word (eCalldataLoad (ld vLDOFF)), inc vLDOFF 8,
  put (mEA+32*i) (lookup 192 8)])

-- Four base-4 digits at 0,8,16,24 gather into bits 18..25 under
-- multiplication by 1+2^6+2^12+2^18. No neighboring term enters.
private def store := seqList [
  put src (eAdd (c 0x20000) (eMul (ld instruction) (c 160))),
  seqList ((List.range 5).flatMap fun i => [
    put word (eMul (eMload (eAdd (ld src) (c (32*i)))) (c 0x41041)),
    mstore (eAdd (ld next) (c (8*i))) (eShl (lookup 18 32) (c 192))])]

def prog (forward back : List Nat) : EvmProg := {
  fns := #[times]
  main := selectorDispatch [("rowPage()", RowPage.runPageWith
    (seqList [require (eLe (eShr (eCalldataLoad (c 8)) (c 240)) (c 1228)) "InvalidPage()",
      populate forward]) load (populate back) store 0)]
    (revertErr "InvalidPage()")
}

theorem prog_refines (forward back : List Nat) (code : ByteArray)
    (hc : (prog forward back).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog forward back).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines

/-- Forward basis table: wire power `i ^^^ 56` in the page's two-plane byte layout,
    low GF32 limb in bit 0 and high limb in bit 1 of each byte. -/
def forward : List Nat := (List.range 64).map fun i =>
  let u := RowRadix.wirePow (i ^^^ 56)
  u.1 ||| (u.2 <<< 1)

private def swap64 (x : Nat) : Nat :=
  (List.range 8).foldl (fun a j => a ||| (((x >>> (8*j)) &&& 255) <<< (8*(7-j)))) 0

/-- Back table: the columns of `RowRadix.inverse`, interleaving the low and high
    halves, each as a big-endian 64-bit word. -/
def back : List Nat := (List.range 64).map fun i =>
  swap64 (RowRadix.inverse.getD (i/2 + 32*(i%2)) 0)

/-- The tower page with its tables fixed. -/
def program : EvmProg := prog forward back
end Dreggference.Evm.RowTower
