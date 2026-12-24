-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSound
import Dreggference.Evm.RowPorts
import Dsig.Tactics.StdAxioms

/-!
Replay the 264 KECCAK256 pairs before Quarter row binding. Input after
rowPrefix() is the reconstructed 528-byte JSP2 statement and first 23392
proof bytes. Output is the 984-byte prefix for RowBind through eval.1,
followed by all 264 output pairs for the hidden claim reduction.
This derives challenges only. No hidden circuit equations are checked.
The wire is the one with 99 slots for the word rows. Since the linear rows are checked at a point of
their own the prover sends 93 and draws other challenges, so this program and those that read its
output (`RowBind`, `RowSlots`, `RowScalar`) refuse a proof made today; `Jsp2Statement` has its layout.
-/
namespace Dreggference.Evm.RowPrefix
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def c := pushNat
private def g (a : Nat) := eMload (c a)
private def put (a : Nat) := mstore (c a)
private def inc (a n : Nat) := put a (eAdd (g a) (c n))
private def F := 0x3000
private def P := F + 72
private def dst := 0x11000
private def tracePtr := 0x1100
private def runs := 0x2000
private def size := 0x1000
private def tmp := 0x1020
private def cursor := 0x1040
private def stop := 0x1060
private def ptr := 0x1080
private def val := 0x10a0
private def step := 0x10c0
private def n := 0x10e0
private def wire := 4 + 528

private def le (v : Nat) := (List.range 8).map fun i => v / 256^i % 256
private def words (vs : List Nat) := vs.flatMap le
private def ascii (s : String) := s.toUTF8.data.toList.map UInt8.toNat
private def header (s : String) :=
  let b := ascii s
  le b.length ++ b ++ List.replicate ((8 - b.length % 8) % 8) 0

-- Stores clear up to 31 trailing bytes. Write adjacent components in order.
private def literal (addr : Nat) (bytes : List Nat) := seqList (
  (List.range ((bytes.length+31)/32)).map fun i =>
    let bs := (bytes.drop (32*i)).take 32
    put (addr+32*i) (c ((bs.foldl (fun v b => 256*v+b) 0) * 256^(32-bs.length))))

private def copyProof (off src len : Nat) :=
  calldataCopy (c (P+off)) (c (wire+src)) (c len)

private def closeFrame : EvmFn := {
  name := "_closeFrame"
  body := seqList [
    mstore8 (c F) (c 4), put tmp (eKeccakMem (c F) (g size)),
    mstore8 (c F) (c 5), put (F+40) (eKeccakMem (c F) (g size)),
    put (F+8) (g tmp), mcopy (g tracePtr) (c (F+8)) (c 64), inc tracePtr 64]
}

private def draw (used len : Nat) := seqList [
  mstore8 (c (F+2)) (c used), put size (c (72+len)), .callFn 0]

private def batch (src len count : Nat) (used : Nat := 5) (save : Bool := false) := seqList [
  put cursor (c (wire+src)), put stop (c (wire+src+len*count)),
  whileDo (eLt (g cursor) (g stop)) (seqList [
    calldataCopy (c P) (g cursor) (c len), draw used len,
    if save then seqList [mcopy (g ptr) (c (F+8)) (c 40), inc ptr 40] else seqList [],
    inc cursor len])]

private def squeeze (count : Nat) := seqList [
  put n (c count),
  whileDo (g n) (seqList [draw 8 0, put n (eSub (g n) (c 1))])]

private def start (everyday : Bool) :=
  let q := if everyday then "42" else "56"
  let tier := if everyday then 0 else 1
  let pre := ascii "dsig/w1" ++ [0] ++
    header ("DRGPOOL5/EVM/PORTS/d16/quarter/row-lab/novel-456/q" ++ q) ++
    header ("dsig-spine/zk/pcs/quarter-row-lab/novel-456/q" ++ q) ++
    header "dsig-spine/zk/pcs/uniform/v1" ++ ascii "binpcs/4" ++
    words [20,9,if everyday then 40 else 58,tier,18,8,0,8388608,1,6,
      16,6,578,3,1,1,98,1,1,39,1,1,398,19,1] ++
    header "words" ++ words [19,0,1,1,13,6176,0,528]
  seqList [
    put F (c (0x0400004452474631 * 2^192)), literal P pre,
    calldataCopy (c (P+456)) (c 4) (c 528),
    put (P+984) (c (tier * 2^248)), copyProof 992 21688 48,
    put (P+1040) (c 0), draw 0 1056]

-- Expand fixed input, output and checkpoint port addresses into LE u64s.
private def ports := seqList [
  seqList (portRuns.zipIdx.map fun (w,i) => put (runs+32*i) (c w)),
  put cursor (c runs), put ptr (c (P+96)),
  whileDo (eLt (g cursor) (c (runs+portBytes))) (seqList [
    put tmp (eMload (g cursor)), inc cursor 3,
    put n (eAnd (eShr (g tmp) (c 248)) (c 127)),
    put step (eIsZero (eShr (g tmp) (c 255))),
    put val (eAnd (eShr (g tmp) (c 232)) (c 65535)),
    whileDo (g n) (seqList [
      mstore (g ptr) (eOr (eShl (eAnd (g val) (c 255)) (c 248))
        (eShl (eShr (g val) (c 8)) (c 240))),
      inc ptr 8, put val (eAdd (g val) (g step)), put n (eSub (g n) (c 1))])]),
  literal (P+46080) (words [5,6] ++ header "dsig-spine/keccak-in-place")]

private def runPrefix (everyday : Bool) : EvmStmt :=
  let tag := if everyday then 0x4a53504552343200 else 0x4a53505152353600
  let q := if everyday then "42" else "56"
  seqList [
    require (eIsZero eCallvalue) "InvalidPrefix()",
    require (eEq eCalldataSize (c (wire+23392))) "InvalidPrefix()",
    require (eEq (eShr (eCalldataLoad (c wire)) (c 192)) (c tag)) "InvalidPrefix()",
    put tracePtr (c (dst+984)), start everyday, squeeze 11,
    -- Hidden word AND and wiring messages, including the public I/O.
    batch 32 120 1 2, batch 152 120 18, batch 2320 80 19,
    copyProof 0 3840 40, copyProof 40 3888 80, draw 5 120,
    copyProof 0 3968 40,
    literal (P+40) (words [1,448,0,0,0,0,0,0,0,0,1,0,1,44]),
    calldataCopy (c (P+152)) (c (4+104)) (c 352), draw 5 504,
    squeeze 7, batch 4032 120 1 4, batch 4152 80 18,
    -- In-place Keccak, six alternating groups, then shared pointer batch.
    copyProof 0 5592 40, literal (P+40) (words [2,3,1,0,0,19,48]),
    ports, draw 5 46136, squeeze 11, batch 5672 240 1 7, batch 5912 80 7,
    seqList ((List.range 6).flatMap fun i =>
      [batch (6472+2080*i) 120 12, batch (7912+2080*i) 80 (if i == 5 then 11 else 8)]),
    batch 19192 160 1, batch 19384 80 19,
    copyProof 0 20904 40, copyProof 40 20952 480, draw 5 520,
    -- Three padded finals, gamma, 20 rounds, value and bank challenge.
    copyProof 0 21432 240, literal (P+240) (le 3),
    copyProof 248 3840 40, copyProof 288 5592 40, copyProof 328 20904 40,
    draw 5 368, put ptr (c (dst+144)), batch 21744 80 20 5 true,
    batch 23344 40 1, mstore8 (c F) (c 4), mcopy (c dst) (c F) (c 72),
    literal runs (header ("Quarter/row/32x456/novel/" ++ q ++ "/18/eta/72/keccak-pair-384/addr10")),
    calldataCopy (c (dst+944)) (c (wire+23344)) (c 40),
    mcopy (c (dst+72)) (c runs) (c 72),
    require (eEq (g tracePtr) (c (dst+984+264*64))) "InvalidPrefix()",
    c (984+264*64), c dst, .halt .returnOp]

def prog (everyday : Bool) : EvmProg := {
  fns := #[closeFrame]
  main := selectorDispatch [("rowPrefix()", runPrefix everyday)] (revertErr "InvalidPrefix()")
}

#guard match (prog false).compile with | .ok code => code.size ≤ maxCodeSize | .error _ => false
#guard match (prog true).compile with | .ok code => code.size ≤ maxCodeSize | .error _ => false

theorem prog_refines (everyday : Bool) (code : ByteArray) (hComp : (prog everyday).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog everyday).eval ctx s) :=
  evmCompile_sound_jaune_exit (prog everyday) code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.RowPrefix
