-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineBook

/-! # Five-word registers for the verifier machine

SVD5 uses four cells per register. Gate words still name registers by
19-bit indices. The product is SemVM's native extension operation. The
descriptor name, like each Merkle digest, occupies three cells. -/

namespace PanZk.Zkvm.Transparent320

open TransparentMachine SemVmRegionsEmit SemVmQueryPhase
open Dsig.BinField

set_option autoImplicit false

def magic320 : Nat := 0x5356443500000000

def read5 (en p : Nat) : SP (List Nat) := do
  return (← readCells en p 3).take 5

/-- A load with bit 62 set embeds one word in the base field. -/
def loads320 : SemSrc :=
  SP.regionC loadsId "verifier320_loads" 1 2 do
    let one ← SP.const 1#64
    let self ← SP.const (BitVec.ofNat 64 loadsId)
    let p ← SP.arg0; let n ← SP.arg1
    let main ← SP.carryIn 0; let pr ← SP.carryIn 1
    let lo ← SP.const 0xFFFFFFFFFFFF#64
    let (x, y) ← SP.consRead one p
    let mut r := pr
    let mut bads : List Nat := []
    for w in [x, y] do
      let more ← SP.not (← SP.bit0 (← SP.shr w 62))
      let ws ← arenaWordsDyn one (← SP.add main (← SP.and w lo)) 5
      let tail ← (ws.drop 1).mapM (SP.and more)
      bads := bads ++ [← neqWords (ws.getD 0 0 :: tail) (← read5 one r)]
      r ← SP.addK r 4#64
    SP.trapIf (← orAll bads)
    let p1 ← SP.addK p 1#64
    let more ← SP.ltu p1 n
    let ret ← SP.callNext more self p1 n [main, r]
    SP.mux more ret r

/-- The two operands of the product use all five words. A check gate
compares with register zero and leaves the destination cursor unchanged. -/
def gates320 : SemSrc :=
  SP.regionC gatesId "verifier320_gates" 1 2 do
    let one ← SP.const 1#64; let four ← SP.const 4#64
    let self ← SP.const (BitVec.ofNat 64 gatesId)
    let p ← SP.arg0; let n ← SP.arg1
    let file ← SP.carryIn 0; let pr ← SP.carryIn 1
    let field ← SP.const 0x1FFFFC#64
    let (u, v) ← SP.consRead one p
    let mut r := pr
    let mut bads : List Nat := []
    for g in [u, v] do
      let opnd := fun (sh : WordCompile.ShiftOp) => do
        read5 one (← SP.add file (← SP.and (← SP.shift g sh) field))
      let flag := fun (i : UInt8) => do SP.bit0 (← SP.shr g i)
      let x ← opnd (.sll 2)
      let y ← opnd (.srl 17)
      let w ← opnd (.srl 36)
      let s ← flag 58; let t ← flag 59; let z ← flag 60
      let k ← SP.and (← SP.shr g 57) one
      let ns ← SP.not s; let nt ← SP.not t
      let y1 ← y.mapM (SP.and ns)
      let w1 ← w.mapM (SP.and nt)
      let f ← (x.zip y1).mapM fun (a, b) => SP.xor a b
      let f0 ← SP.xor (f.getD 0 0) k
      let h0 ← SP.xor (w1.getD 0 0) (← SP.and t one)
      let prod ← SP.extToWords (← SP.extMul (← SP.extFromWords (f0 :: f.tail))
        (← SP.extFromWords (h0 :: w1.tail)))
      let yw ← (y.zip w).mapM fun (a, b) => do SP.xor (← SP.and s a) (← SP.and t b)
      let val ← (prod.zip yw).mapM fun (a, b) => SP.xor a b
      bads := bads ++ [← neqWords val (← read5 one (← SP.mux z file r))]
      r ← SP.add r (← SP.and (← SP.not z) four)
    SP.trapIf (← orAll bads)
    let p1 ← SP.addK p 1#64
    let more ← SP.ltu p1 n
    let ret ← SP.callNext more self p1 n [file, r]
    SP.mux more ret r

def book : SemBook :=
  { name := "verifier320", hashKind := .turboShake12, rootMode := .retWord,
    srcs := [entrySrcOf magic320, digestSrcOf 3, replaySrc, treesSrc, segsSrc,
             loads320, gates320, wordsSrc, columnsSrcOf 5] }

end PanZk.Zkvm.Transparent320
