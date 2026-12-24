-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachine
import PanZk.Zkvm.TransparentReplay
import PanZk.Zkvm.TransparentOpening

/-! # One book that verifies a child of any shape

The regions here hold no word of a child's shape. They read it from the heap, as a **descriptor**: the child's duplex
calls and its verifier's rows (`TransparentMachine.lower`), whose hash the run states. A child's part of the heap is a
*main block* from cell `base` and the opening's arena. The main block starts with the descriptor and goes on with the
child's streams and the register files; every position in it is a word of the descriptor, relative to `base`.

* region `0` (`entrySrc`), on the descriptor's cell in the main block and `base`: reads the descriptor's head, and calls the regions below;
* region `1` (`digestSrc`), a chain: the duplex of the descriptor's blocks, whose last state starts with the four words
  that the main block's *out record* has;
* regions `2`, `3` (`replaySrc`, `finishSrc`): the child's duplex over its absorbed words, one call a lane, the calls read
  from the descriptor;
* region `4` (`segsSrc`), a chain over the segments of the program, each a call of
* region `5` (`loadsSrc`), two loads a lane; region `6` (`gatesSrc`), two gates a lane; region `7` (`wordsSrc`), one word
  check a lane;
* from region `8` on the child's opening, whose program is a function of the row of the plan table alone.

A segment's registers are four cells each, from a cell that is a multiple of four: a value's five words and three that
nothing reads. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmQueryPhase
open Dsig.BinField

set_option autoImplicit false

def digestId : Nat := 1
def replayId : Nat := 2
def segsId : Nat := 4
def loadsId : Nat := 5
def gatesId : Nat := 6
def wordsId : Nat := 7
def openingId : Nat := 8

/-! ## The chains -/

/-- `st` with the block `blk` of `16` words absorbed, as `TransparentReplay.padBlock st blk 16`: the call's input. -/
def absorb16 (st blk : List Nat) : SP (List Nat) := do
  let z ← SP.const 0#64
  let pad ← SP.const 0x8000000000000030#64
  (List.range 25).mapM fun i =>
    if i < 16 then SP.xor (st.getD i z) (blk.getD i z)
    else if i = 16 then SP.xor (st.getD 16 z) pad
    else pure (st.getD i z)

/-- `arg0` the next block's cell, `arg1` how many are left; carried the state and the cell of the digest. -/
def digestSrc : SemSrc :=
  SP.regionC digestId "verifier_digest" 1 26 do
    let one ← SP.const 1#64
    let self ← SP.const (BitVec.ofNat 64 digestId)
    let p ← SP.arg0; let left ← SP.arg1
    let st ← (List.range 25).mapM SP.carryIn
    let pD ← SP.carryIn 25
    let out ← SP.perm (← absorb16 st (← readCells one p 8))
    let left' ← SP.subK left 1#64
    let more ← SP.neZero left'
    let last ← SP.not more
    let want ← readCells last pD 2
    SP.trapIf (← SP.and last (← neqWords want (out.take 4)))
    let _ ← SP.callNext more self (← SP.addK p 8#64) left' (out ++ [pD])
    pure one

/-- A lane is a duplex call. `arg0` the word address of its descriptor, `arg1` that of the last call's end; carried the
state, the word address of the next absorbed word, and that of the next drawn block. A descriptor is the block's length,
and `256` when the call's output is drawn from. -/
def replaySrc : SemSrc :=
  SP.regionC replayId "verifier_replay" 1 27 do
    let one ← SP.const 1#64; let z ← SP.const 0#64
    let dom30 ← SP.const 0x30#64; let hi80 ← SP.const 0x8000000000000000#64
    let self ← SP.const (BitVec.ofNat 64 replayId)
    let k ← SP.arg0; let n ← SP.arg1
    let st ← (List.range 25).mapM SP.carryIn
    let aCur ← SP.carryIn 25; let sCur ← SP.carryIn 26
    let desc := (← arenaWordsDyn one k 1).getD 0 z
    let blkLen ← SP.and desc (← SP.const 0xFF#64)
    let sq ← SP.bit0 (← SP.shr desc 8)
    let msg ← arenaWordsDyn one aCur 16
    let mut permIn : List Nat := []
    for i in List.range 25 do
      if i < 16 then
        let ic ← SP.const (BitVec.ofNat 64 i)
        let mw ← SP.and (← SP.ltu ic blkLen) (msg.getD i z)
        let pw ← SP.and (← SP.eq ic blkLen) dom30
        permIn := permIn ++ [← SP.xor (st.getD i z) (← SP.xor mw pw)]
      else if i = 16 then
        let pw16 ← SP.and (← SP.eq (← SP.const 16#64) blkLen) dom30
        permIn := permIn ++ [← SP.xor (st.getD 16 z) (← SP.xor pw16 hi80)]
      else
        permIn := permIn ++ [st.getD i z]
    let out ← SP.perm permIn
    let drawn ← arenaWordsDyn sq sCur 17
    SP.trapIf (← SP.and sq (← neqWords drawn (out.take 17)))
    let aNext ← SP.add aCur blkLen
    let sNext ← SP.add sCur (← SP.and sq (← SP.const 17#64))
    let k1 ← SP.addK k 1#64
    let more ← SP.ltu k1 n
    let last ← SP.not more
    let fin ← SP.addK self 1#64
    let _ ← SP.callC last fin sNext one out
    let _ ← SP.callNext more self k1 n (out ++ [aNext, sNext])
    pure one

/-- The state after the last call is the 25 words after the drawn ones, where the opening's transcript starts: word
address `arg0`. -/
def finishSrc : SemSrc :=
  SP.regionC (replayId + 1) "verifier_replay_finish" 1 25 do
    let one ← SP.const 1#64
    let at_ ← SP.arg0
    let st ← (List.range 25).mapM SP.carryIn
    SP.trapIf (← neqWords (← arenaWordsDyn one at_ 25) st)
    pure one

/-- The five words of the register whose cell is `p`, a multiple of four. -/
def readReg (en p : Nat) : SP (List Nat) := do
  let c1 ← SP.const 1#64; let c2 ← SP.const 2#64
  let (w0, w1) ← SP.consRead en p
  let (w2, w3) ← SP.consRead en (← SP.xor p c1)
  let (w4, _) ← SP.consRead en (← SP.xor p c2)
  pure [w0, w1, w2, w3, w4]

/-- Two loads a lane. `arg0` the cell of their words, `arg1` the last's end; carried the word address of the main block and
of the opening's arena, and the cell of the next register. A load's word is a word address in the block, or with bit `62`
one in the arena. The chain returns the cell after its last register. -/
def loadsSrc : SemSrc :=
  SP.regionC loadsId "verifier_loads" 1 3 do
    let one ← SP.const 1#64; let four ← SP.const 4#64
    let self ← SP.const (BitVec.ofNat 64 loadsId)
    let p ← SP.arg0; let n ← SP.arg1
    let main ← SP.carryIn 0; let arena ← SP.carryIn 1; let pr ← SP.carryIn 2
    let lo ← SP.const 0xFFFFFFFFFFFF#64
    let (x, y) ← SP.consRead one p
    let mut r := pr
    let mut bads : List Nat := []
    for w in [x, y] do
      let from_ ← SP.mux (← SP.shr w 62) arena main
      let ws ← arenaWordsDyn one (← SP.add from_ (← SP.and w lo)) 5
      bads := bads ++ [← neqWords ws (← readReg one r)]
      r ← SP.add r four
    SP.trapIf (← orAll bads)
    let p1 ← SP.addK p 1#64
    let more ← SP.ltu p1 n
    let ret ← SP.callNext more self p1 n [main, arena, r]
    SP.mux more ret r

/-- Two gates a lane. `arg0` the cell of their words, `arg1` the last's end; carried the cell of register `0` and of the
next register. A gate's word has `x`, `y`, `w` in nineteen bits each, then `κ`, `s`, `t`, `z`. The chain returns the cell
after its last register. -/
def gatesSrc : SemSrc :=
  SP.regionC gatesId "verifier_gates" 1 2 do
    let one ← SP.const 1#64; let four ← SP.const 4#64
    let self ← SP.const (BitVec.ofNat 64 gatesId)
    let p ← SP.arg0; let n ← SP.arg1
    let file ← SP.carryIn 0; let pr ← SP.carryIn 1
    let field ← SP.const 0x1FFFFC#64
    let (u, v) ← SP.consRead one p
    let mut r := pr
    let mut bads : List Nat := []
    for g in [u, v] do
      let opnd := fun (sh : PanZk.Zkvm.WordCompile.ShiftOp) => do
        readReg one (← SP.add file (← SP.and (← SP.shift g sh) field))
      let flag := fun (i : UInt8) => do SP.bit0 (← SP.shr g i)
      let x ← opnd (.sll 2)
      let y ← opnd (.srl 17)
      let w ← opnd (.srl 36)
      let s ← flag 58; let t ← flag 59; let z ← flag 60
      let k ← SP.and (← SP.shr g 57) one
      -- What of `y` and of `w` is in the product, and what is added to it.
      let ns ← SP.not s; let nt ← SP.not t
      let y1 ← y.mapM fun a => SP.and ns a
      let w1 ← w.mapM fun a => SP.and nt a
      let one' ← SP.and t one
      let f ← (x.zip y1).mapM fun (a, b) => SP.xor a b
      let f0 ← SP.xor (f.getD 0 0) k
      let h0 ← SP.xor (w1.getD 0 0) one'
      let prod ← SP.extToWords (← SP.extMul (← SP.extFromWords (f.set 0 f0)) (← SP.extFromWords (w1.set 0 h0)))
      let yw ← ((y.zip y1).zip (w.zip w1)).mapM fun ((a, a1), (b, b1)) => do SP.xor (← SP.xor a a1) (← SP.xor b b1)
      let val ← (prod.zip yw).mapM fun (a, b) => SP.xor a b
      let at_ ← SP.mux z file r
      bads := bads ++ [← neqWords val (← readReg one at_)]
      r ← SP.add r (← SP.and (← SP.not z) four)
    SP.trapIf (← orAll bads)
    let p1 ← SP.addK p 1#64
    let more ← SP.ltu p1 n
    let ret ← SP.callNext more self p1 n [file, r]
    SP.mux more ret r

/-- One word check a lane: `arg0` the cell of a word address in the main block and the word there, `arg1` the last's end;
carried the word address of the block. -/
def wordsSrc : SemSrc :=
  SP.regionC wordsId "verifier_words" 1 1 do
    let one ← SP.const 1#64
    let self ← SP.const (BitVec.ofNat 64 wordsId)
    let p ← SP.arg0; let n ← SP.arg1
    let main ← SP.carryIn 0
    let (t, w) ← SP.consRead one p
    let v ← arenaWordsDyn one (← SP.add main t) 1
    SP.trapIf (← neqWords v [w])
    let p1 ← SP.addK p 1#64
    let more ← SP.ltu p1 n
    let _ ← SP.callNext more self p1 n [main]
    pure one

/-- A lane is a segment. `arg0` its record's cell, `arg1` the last's end; carried the main block's cell, the arena's, and
the cell of its register `0`. The record is three pairs of cells in the block, first and end: of the loads, of the gates
and of the word checks. -/
def segsSrc : SemSrc :=
  SP.regionC segsId "verifier_segments" 1 3 do
    let one ← SP.const 1#64
    let self ← SP.const (BitVec.ofNat 64 segsId)
    let p ← SP.arg0; let n ← SP.arg1
    let main ← SP.carryIn 0; let arena ← SP.carryIn 1; let file ← SP.carryIn 2
    let rec_ ← readCells one p 3
    let at_ := fun i => SP.add main (rec_.getD i 0)
    let w ← SP.shl main 1; let aw ← SP.shl arena 1
    let r1 ← SP.callC one (← SP.const (BitVec.ofNat 64 loadsId)) (← at_ 0) (← at_ 1) [w, aw, file]
    let g ← SP.ltu (rec_.getD 2 0) (rec_.getD 3 0)
    let r2 ← SP.callC g (← SP.const (BitVec.ofNat 64 gatesId)) (← at_ 2) (← at_ 3) [file, r1]
    let r ← SP.mux g r2 r1
    let c ← SP.ltu (rec_.getD 4 0) (rec_.getD 5 0)
    let _ ← SP.callC c (← SP.const (BitVec.ofNat 64 wordsId)) (← at_ 4) (← at_ 5) [w]
    let p1 ← SP.addK p 4#64
    let more ← SP.ltu p1 n
    let _ ← SP.callNext more self p1 n [main, arena, r]
    pure one

/-! ## The entry -/

/-- The descriptor's first word, less its number of blocks. -/
def magic : Nat := 0x5356443100000000

/-- The words of a descriptor's head. Cells are in the main block. -/
structure Head where
  blocks : Nat
  /-- The descriptor's own cell. -/
  self : Nat
  /-- Word addresses: the calls, first and end; the absorbed words; the drawn ones. -/
  calls : Nat × Nat
  absorbed : Nat
  drawn : Nat
  /-- Cells: the segments' records, first and end; the first register; the out record. -/
  segs : Nat × Nat
  file : Nat
  out : Nat
  /-- For whoever lays a block out: the word address of the exports, and the block's end, a cell. -/
  exports : Nat
  stop : Nat
  deriving Repr

def Head.words (h : Head) : List Nat :=
  [magic + h.blocks, h.self, h.calls.1, h.calls.2, h.absorbed, h.drawn, h.segs.1, h.segs.2, h.file, h.out, h.exports, h.stop, 0, 0, 0, 0]

/-- `arg0` the descriptor's cell in the main block, `arg1` the block's cell. Returns the out record's cell in the block. -/
def entrySrc : SemSrc :=
  SP.region 0 "verifier" 1 do
    let one ← SP.const 1#64; let z ← SP.const 0#64
    let at_ ← SP.add 1 0
    let h ← readCells one at_ 5
    let mask ← SP.const 0xFFFFFFFF#64
    let blocks ← SP.and (h.getD 0 0) mask
    let high ← SP.xor (h.getD 0 0) blocks
    let mg ← SP.const (BitVec.ofNat 64 magic)
    -- The chain counts the blocks down to none: there is one.
    let none_ ← SP.isZero blocks
    let bad ← neqWords [high, h.getD 1 0] [mg, 0]
    SP.trapIf (← SP.or bad none_)
    let main2 ← SP.shl 1 1
    let out ← SP.add 1 (h.getD 9 0)
    let kd ← SP.const (BitVec.ofNat 64 digestId)
    let _ ← SP.callC one kd at_ blocks (List.replicate 25 z ++ [out])
    let c0 ← SP.add main2 (h.getD 2 0); let c1 ← SP.add main2 (h.getD 3 0)
    let a ← SP.add main2 (h.getD 4 0); let q ← SP.add main2 (h.getD 5 0)
    let kr ← SP.const (BitVec.ofNat 64 replayId)
    let _ ← SP.callC one kr c0 c1 (List.replicate 25 z ++ [a, q])
    let s0 ← SP.add 1 (h.getD 6 0); let s1 ← SP.add 1 (h.getD 7 0); let f ← SP.add 1 (h.getD 8 0)
    let ks ← SP.const (BitVec.ofNat 64 segsId)
    let _ ← SP.callC one ks s0 s1 [1, z, f]
    let ko ← SP.const (BitVec.ofNat 64 openingId)
    let _ ← SP.callC one ko z z []
    pure (h.getD 9 0)

/-- The verifier's regions before the opening's. -/
def machineSrcs : List SemSrc :=
  [entrySrc, digestSrc, replaySrc, finishSrc, segsSrc, loadsSrc, gatesSrc, wordsSrc]

/-- **The verifier** of children whose table is opened by the row `r` with the descriptor words `desc`. -/
def machineBook (r : Dsig.ConcreteSecurity.BinPcsPlan.Row) (desc : List Nat) : SemBook :=
  { name := "verifier", hashKind := .turboShake12, rootMode := .retWord,
    srcs := machineSrcs ++ (TransparentOpening.openingBook r desc openingId).srcs }

/-! ## The descriptor -/

def upTo (k n : Nat) : Nat := (n + k - 1) / k * k

/-- A gate's word. -/
def Gate.word (g : Gate) : Nat :=
  g.x + g.y * 2 ^ 19 + g.w * 2 ^ 38 + g.k.toNat * 2 ^ 57 + g.s.toNat * 2 ^ 58 + g.t.toNat * 2 ^ 59 + g.z.toNat * 2 ^ 60

/-- Whether a gate's registers fit its word. -/
def Gate.fits (g : Gate) : Bool := g.x < 2 ^ 19 && g.y < 2 ^ 19 && g.w < 2 ^ 19

/-- The registers a segment takes. -/
def Seg.registers {F : ChallengeField} (s : Seg F) : Nat := s.loads.length + (s.gates.filter (!·.z)).length

/-- Streams a child's program reads: the absorbed words, the drawn ones and the state after them, the exports, and the
opening's arena (stream `3`). The first three have these many words. -/
structure Streams3 where
  absorbed : Nat
  drawn : Nat
  exports : Nat

/-- **The descriptor** of a child: its duplex calls up to the opening and its verifier's segments, as the words of the
main block's start. `none` when a gate's register does not fit, or a constant is not found. -/
def descriptor (calls : List (Nat × Bool)) (segs : List (Seg bin320)) (n : Streams3) : Option (List Nat) := do
  guard (segs.all fun s => s.gates.all (·.fits) && s.loads.length % 2 == 0 && s.gates.length % 2 == 0)
  -- Segments with the same gates have one copy of them.
  let shared := segs.foldl (init := (#[] : Array (List Gate))) fun acc s => if acc.contains s.gates then acc else acc.push s.gates
  let consts := segs.foldl (init := (#[] : Array bin320.E)) fun acc s => s.loads.foldl (init := acc) fun acc l => match l with
    | .const c => if acc.contains c then acc else acc.push c
    | .word .. => acc
  let sum (l : List Nat) := l.foldl (· + ·) 0
  -- Cells of the parts.
  let callsAt := 8
  let segsAt := callsAt + upTo 2 calls.length / 2
  let loadsAt := segsAt + 4 * segs.length
  let gatesAt := loadsAt + sum (segs.map (·.loads.length / 2))
  let wordsAt := gatesAt + sum (shared.toList.map (·.length / 2))
  let constsAt := wordsAt + sum (segs.map (·.words.length))
  let len := upTo 16 (2 * constsAt + 5 * consts.size)
  -- What follows the descriptor.
  let absorbedAt := len
  let drawnAt := absorbedAt + upTo 2 n.absorbed
  let exportsAt := drawnAt + upTo 2 n.drawn
  let out := upTo 2 ((exportsAt + upTo 2 n.exports) / 2)
  let file := upTo 4 (out + 2)
  let stop := file + 4 * sum (segs.map (·.registers))
  let origin (s off : Nat) : Option Nat := match s with
    | 0 => if off < n.absorbed then some (absorbedAt + off) else none
    | 1 => if off < n.drawn then some (drawnAt + off) else none
    | 2 => if off < n.exports then some (exportsAt + off) else none
    | _ => none
  let load : Load bin320 → Option Nat
    | .const c => (consts.findIdx? (· == c)).map fun i => 2 * constsAt + 5 * i
    | .word 3 off => some (2 ^ 62 + off)
    | .word s off => origin s off
  let head : Head :=
    { blocks := len / 16, self := 0, calls := (2 * callsAt, 2 * callsAt + calls.length), absorbed := absorbedAt, drawn := drawnAt,
      segs := (segsAt, loadsAt), file, out, exports := exportsAt, stop }
  let mut out : Array Nat := (head.words ++ calls.map fun (c : Nat × Bool) => c.1 + if c.2 then 256 else 0).toArray
  let pad (a : Array Nat) (cell : Nat) : Array Nat := a ++ Array.replicate (2 * cell - a.size) 0
  out := pad out segsAt
  let mut l := loadsAt
  let mut w := wordsAt
  let starts := shared.toList.foldl (init := (#[], gatesAt)) fun (acc, c) g => (acc.push c, c + g.length / 2)
  for s in segs do
    let g ← (shared.findIdx? (· == s.gates)).bind (starts.1[·]?)
    out := out ++ #[l, l + s.loads.length / 2, g, g + s.gates.length / 2, w, w + s.words.length, 0, 0]
    l := l + s.loads.length / 2
    w := w + s.words.length
  for s in segs do out := out ++ (← s.loads.mapM load).toArray
  for g in shared do out := out ++ (g.map Gate.word).toArray
  for s in segs do
    for (st, off, x) in s.words do out := out ++ #[← origin st off, x.toNat]
  for c in consts do out := out ++ (c.val.map (·.val)).toArray
  out := pad out (len / 2)
  guard (out.size == len)
  return out.toList

end PanZk.Zkvm.TransparentMachine
