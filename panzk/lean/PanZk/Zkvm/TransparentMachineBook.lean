-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachine
import PanZk.Zkvm.TransparentReplay
import PanZk.Zkvm.TransparentOpening

/-! # One book that verifies a transparent proof of any shape

The regions here hold no word of a child's shape. They read it from the heap, as a **descriptor**: the child's duplex
calls, its verifier's rows (`TransparentMachine.lower`), and the sponges of its opening's trees; its hash is what the run
states. The child is a proof over `GF(2^192)`, its opening by canopies and paths (`TransparentOpeningNative`), and its
verifier the programs that also the last proof checks (`LastProofHashing.opening` and `TransparentEmit.Steps`).

A child's part of the heap is a *main block* from cell `base`: the descriptor, the child's streams, the out record and the
register files. Every position in it is a word of the descriptor, relative to `base`.

* region `0` (`entrySrc`), on the descriptor's cell in the main block and `base`: reads the descriptor's head, and calls the
  regions below;
* region `1` (`digestSrc`), a chain: the duplex of the descriptor's blocks, whose last state starts with the four words
  that the main block's *out record* has;
* region `2` (`replaySrc`): the child's duplex over its absorbed words, one call a lane;
* region `3` (`treesSrc`): the sponges of the opening's trees, one block a lane;
* region `4` (`segsSrc`), a chain over the segments of the program, each a call of
* region `5` (`loadsSrc`), two loads a lane; region `6` (`gatesSrc`), two gates a lane; region `7` (`wordsSrc`), one word
  check a lane;
* region `8` (`columnsSrc`): the columns of the 64 values the opening absorbs first, 64 bits of them a lane.

A segment's registers are two cells each, from an even cell: a value's three words and one that nothing reads.

**Products.** A value of `GF(2^192)` is a polynomial of degree below three over `GF(2^64)`. The product of two has degree
below five, so in `GF(2^320)`, whose modulus has degree five, it is their product as polynomials, and its remainder modulo
`Y^3 + Y + 1` is a sum of its words (`reduce3`). -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmQueryPhase
open Dsig.BinField

set_option autoImplicit false

def digestId : Nat := 1
def replayId : Nat := 2
def treesId : Nat := 3
def segsId : Nat := 4
def loadsId : Nat := 5
def gatesId : Nat := 6
def wordsId : Nat := 7
def columnsId : Nat := 8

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
def digestSrcOf (cells : Nat) : SemSrc :=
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
    let want ← readCells last pD cells
    SP.trapIf (← SP.and last (← neqWords want (out.take (2 * cells))))
    let _ ← SP.callNext more self (← SP.addK p 8#64) left' (out ++ [pD])
    pure one

def digestSrc : SemSrc := digestSrcOf 2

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
    let _ ← SP.callNext more self k1 n (out ++ [aNext, sNext])
    pure one

/-- A lane is a block of a sponge. `arg0` the word address of the sponge's descriptor, `arg1` that of the last one's end;
carried the state, the word address of the sponge's message and how many words of it are absorbed. A descriptor is the
message's words, and its domain byte from bit `32` on. After a message are the `17` words the sponge gives, and then the next
sponge's message. -/
def treesSrc : SemSrc :=
  SP.regionC treesId "verifier_trees" 1 27 do
    let one ← SP.const 1#64; let z ← SP.const 0#64
    let hi80 ← SP.const 0x8000000000000000#64
    let c17 ← SP.const 17#64
    let self ← SP.const (BitVec.ofNat 64 treesId)
    let k ← SP.arg0; let n ← SP.arg1
    let st ← (List.range 25).mapM SP.carryIn
    let a ← SP.carryIn 25; let c ← SP.carryIn 26
    let desc := (← arenaWordsDyn one k 1).getD 0 z
    let len ← SP.and desc (← SP.const 0xFFFFFFFF#64)
    let dom ← SP.shr desc 32
    let left ← SP.sub len c
    let last ← SP.ltu left c17
    let msg ← arenaWordsDyn one (← SP.add a c) 17
    let mut permIn : List Nat := []
    for i in List.range 25 do
      if i < 17 then
        let ic ← SP.const (BitVec.ofNat 64 i)
        let mw ← SP.and (← SP.ltu ic left) (msg.getD i z)
        let pw ← SP.and (← SP.eq ic left) dom
        let x ← SP.xor (st.getD i z) (← SP.xor mw pw)
        permIn := permIn ++ [← if i = 16 then do SP.xor x (← SP.and last hi80) else pure x]
      else
        permIn := permIn ++ [st.getD i z]
    let out ← SP.perm permIn
    let at_ ← SP.add a len
    let gives ← arenaWordsDyn last at_ 17
    SP.trapIf (← SP.and last (← neqWords gives (out.take 17)))
    let on ← SP.not last
    let st' ← out.mapM fun x => SP.and on x
    let a' ← SP.mux last (← SP.add at_ c17) a
    let c' ← SP.and on (← SP.add c c17)
    let k' ← SP.add k (← SP.and last one)
    let more ← SP.ltu k' n
    let _ ← SP.callNext more self k' n (st' ++ [a', c'])
    pure one

/-- A lane has the 64 columns of word `arg0` of the 64 values from word address `lanes`: bit `u` of column `b` is bit `b` of
value `u`'s word. They are the words from address `cols + 64 arg0` on, `cols` even. -/
def columnsSrcOf (words : Nat) : SemSrc :=
  SP.regionC columnsId "verifier_columns" 1 2 do
    let one ← SP.const 1#64; let width ← SP.const (BitVec.ofNat 64 words)
    let self ← SP.const (BitVec.ofNat 64 columnsId)
    let l ← SP.arg0
    let lanes ← SP.carryIn 0; let cols ← SP.carryIn 1
    let a ← SP.add lanes l
    let xs ← (List.range 64).mapM fun u => do
      return (← arenaWordsDyn one (← SP.addK a (BitVec.ofNat 64 (words * u))) 1).getD 0 0
    let ys ← transpose64 xs
    let c ← SP.add cols (← SP.shl l 6)
    SP.trapIf (← neqWords ys (← readCells one (← SP.shr c 1) 32))
    let l1 ← SP.addK l 1#64
    let more ← SP.ltu l1 width
    let _ ← SP.callNext more self l1 one [lanes, cols]
    pure one

def columnsSrc : SemSrc := columnsSrcOf 3

/-- The three words of the register whose cell is `p`, an even one. -/
def readReg (en p : Nat) : SP (List Nat) := do
  let c1 ← SP.const 1#64
  let (w0, w1) ← SP.consRead en p
  let (w2, _) ← SP.consRead en (← SP.xor p c1)
  pure [w0, w1, w2]

/-- Two loads a lane. `arg0` the cell of their words, `arg1` the last's end; carried the word address of the main block and the
cell of the next register. A load's word is a word address in the block, of a value's three words, or with bit `62` of its
first, the others zero. The chain returns the cell after its last register. -/
def loadsSrc : SemSrc :=
  SP.regionC loadsId "verifier_loads" 1 2 do
    let one ← SP.const 1#64; let two ← SP.const 2#64
    let self ← SP.const (BitVec.ofNat 64 loadsId)
    let p ← SP.arg0; let n ← SP.arg1
    let main ← SP.carryIn 0; let pr ← SP.carryIn 1
    let lo ← SP.const 0xFFFFFFFFFFFF#64
    let (x, y) ← SP.consRead one p
    let mut r := pr
    let mut bads : List Nat := []
    for w in [x, y] do
      let more ← SP.not (← SP.bit0 (← SP.shr w 62))
      let ws ← arenaWordsDyn one (← SP.add main (← SP.and w lo)) 3
      let w1 ← SP.and more (ws.getD 1 0)
      let w2 ← SP.and more (ws.getD 2 0)
      bads := bads ++ [← neqWords [ws.getD 0 0, w1, w2] (← readReg one r)]
      r ← SP.add r two
    SP.trapIf (← orAll bads)
    let p1 ← SP.addK p 1#64
    let more ← SP.ltu p1 n
    let ret ← SP.callNext more self p1 n [main, r]
    SP.mux more ret r

/-- The words of the remainder modulo `Y^3 + Y + 1` of a polynomial of degree below five. -/
def reduce3 (p : List Nat) : SP (List Nat) := do
  let r0 ← SP.xor (p.getD 0 0) (p.getD 3 0)
  let r1 ← SP.xor (← SP.xor (p.getD 1 0) (p.getD 3 0)) (p.getD 4 0)
  let r2 ← SP.xor (p.getD 2 0) (p.getD 4 0)
  pure [r0, r1, r2]

/-- Two gates a lane. `arg0` the cell of their words, `arg1` the last's end; carried the cell of register `0` and of the
next register. A gate's word has `x`, `y`, `w` in nineteen bits each, then `κ`, `s`, `t`, `z`. The chain returns the cell
after its last register. -/
def gatesSrc : SemSrc :=
  SP.regionC gatesId "verifier_gates" 1 2 do
    let one ← SP.const 1#64; let two ← SP.const 2#64; let zr ← SP.const 0#64
    let self ← SP.const (BitVec.ofNat 64 gatesId)
    let p ← SP.arg0; let n ← SP.arg1
    let file ← SP.carryIn 0; let pr ← SP.carryIn 1
    let field ← SP.const 0xFFFFE#64
    let (u, v) ← SP.consRead one p
    let mut r := pr
    let mut bads : List Nat := []
    for g in [u, v] do
      let opnd := fun (sh : PanZk.Zkvm.WordCompile.ShiftOp) => do
        readReg one (← SP.add file (← SP.and (← SP.shift g sh) field))
      let flag := fun (i : UInt8) => do SP.bit0 (← SP.shr g i)
      let x ← opnd (.sll 1)
      let y ← opnd (.srl 18)
      let w ← opnd (.srl 37)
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
      let prod ← SP.extToWords (← SP.extMul (← SP.extFromWords [f0, f.getD 1 0, f.getD 2 0, zr, zr])
        (← SP.extFromWords [h0, w1.getD 1 0, w1.getD 2 0, zr, zr]))
      let yw ← ((y.zip y1).zip (w.zip w1)).mapM fun ((a, a1), (b, b1)) => do SP.xor (← SP.xor a a1) (← SP.xor b b1)
      let val ← ((← reduce3 prod).zip yw).mapM fun (a, b) => SP.xor a b
      let at_ ← SP.mux z file r
      bads := bads ++ [← neqWords val (← readReg one at_)]
      r ← SP.add r (← SP.and (← SP.not z) two)
    SP.trapIf (← orAll bads)
    let p1 ← SP.addK p 1#64
    let more ← SP.ltu p1 n
    let ret ← SP.callNext more self p1 n [file, r]
    SP.mux more ret r

/-- One word check a lane: `arg0` the cell of a word address in the main block and a word, `arg1` the last's end; carried the
word address of the block. The block's word at the address is the word, or, with bit `62` of the address, the block's word
at the word. -/
def wordsSrc : SemSrc :=
  SP.regionC wordsId "verifier_words" 1 1 do
    let one ← SP.const 1#64
    let self ← SP.const (BitVec.ofNat 64 wordsId)
    let p ← SP.arg0; let n ← SP.arg1
    let main ← SP.carryIn 0
    let lo ← SP.const 0xFFFFFFFFFFFF#64
    let (t, w) ← SP.consRead one p
    let v ← arenaWordsDyn one (← SP.add main (← SP.and t lo)) 1
    let same ← SP.bit0 (← SP.shr t 62)
    let u ← arenaWordsDyn same (← SP.add main (← SP.and w lo)) 1
    let want ← SP.mux same (u.getD 0 0) w
    SP.trapIf (← neqWords v [want])
    let p1 ← SP.addK p 1#64
    let more ← SP.ltu p1 n
    let _ ← SP.callNext more self p1 n [main]
    pure one

/-- A lane is a segment. `arg0` its record's cell, `arg1` the last's end; carried the main block's cell and the cell of its
register `0`. The record is three pairs of cells in the block, first and end: of the loads, of the gates and of the word
checks. -/
def segsSrc : SemSrc :=
  SP.regionC segsId "verifier_segments" 1 2 do
    let one ← SP.const 1#64
    let self ← SP.const (BitVec.ofNat 64 segsId)
    let rec_ ← readCells one 0 3
    let w ← SP.shl 2 1
    let kl ← SP.const (BitVec.ofNat 64 loadsId)
    let a0 ← SP.add 2 (rec_.getD 0 0)
    let a1 ← SP.add 2 (rec_.getD 1 0)
    let r1 ← SP.callC one kl a0 a1 [w, 3]
    let g ← SP.ltu (rec_.getD 2 0) (rec_.getD 3 0)
    let kg ← SP.const (BitVec.ofNat 64 gatesId)
    let a2 ← SP.add 2 (rec_.getD 2 0)
    let a3 ← SP.add 2 (rec_.getD 3 0)
    let r2 ← SP.callC g kg a2 a3 [3, r1]
    let r ← SP.mux g r2 r1
    let c ← SP.ltu (rec_.getD 4 0) (rec_.getD 5 0)
    let kw ← SP.const (BitVec.ofNat 64 wordsId)
    let a4 ← SP.add 2 (rec_.getD 4 0)
    let a5 ← SP.add 2 (rec_.getD 5 0)
    let _ ← SP.callC c kw a4 a5 [w]
    let p1 ← SP.addK 0 4#64
    let more ← SP.ltu p1 1
    let _ ← SP.callNext more self p1 1 [2, r]
    pure one

/-! ## The entry -/

/-- The descriptor's first word, less its number of blocks. -/
def magic : Nat := 0x5356443100000000

/-- `arg0` the descriptor's cell in the main block, `arg1` the block's cell. Returns the out record's cell in the block. -/
def entrySrcOf (tag : Nat) : SemSrc :=
  SP.region 0 "verifier" 1 do
    let one ← SP.const 1#64; let z ← SP.const 0#64
    let at_ ← SP.add 1 0
    let h ← readCells one at_ 8
    let mask ← SP.const 0xFFFFFFFF#64
    let blocks ← SP.and (h.getD 0 0) mask
    let high ← SP.xor (h.getD 0 0) blocks
    let mg ← SP.const (BitVec.ofNat 64 tag)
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
    let _ ← SP.callC one ks s0 s1 [1, f]
    let t0 ← SP.add main2 (h.getD 11 0); let t1 ← SP.add main2 (h.getD 12 0); let t ← SP.add main2 (h.getD 13 0)
    let kt ← SP.const (BitVec.ofNat 64 treesId)
    let _ ← SP.callC one kt t0 t1 (List.replicate 25 z ++ [t, z])
    let l ← SP.add main2 (h.getD 14 0); let c ← SP.add main2 (h.getD 15 0)
    let kc ← SP.const (BitVec.ofNat 64 columnsId)
    let _ ← SP.callC one kc z one [l, c]
    pure (h.getD 9 0)

def entrySrc : SemSrc := entrySrcOf magic

/-- **The verifier** of transparent proofs over `GF(2^192)`. -/
def machineBook : SemBook :=
  { name := "verifier", hashKind := .turboShake12, rootMode := .retWord,
    srcs := [entrySrc, digestSrc, replaySrc, treesSrc, segsSrc, loadsSrc, gatesSrc, wordsSrc, columnsSrc] }

/-! ## A gate's word -/

/-- A gate's word. -/
def Gate.word (g : Gate) : Nat :=
  g.x + g.y * 2 ^ 19 + g.w * 2 ^ 38 + g.k.toNat * 2 ^ 57 + g.s.toNat * 2 ^ 58 + g.t.toNat * 2 ^ 59 + g.z.toNat * 2 ^ 60

/-- Whether a gate's registers fit its word. -/
def Gate.fits (g : Gate) : Bool := g.x < 2 ^ 19 && g.y < 2 ^ 19 && g.w < 2 ^ 19

end PanZk.Zkvm.TransparentMachine
