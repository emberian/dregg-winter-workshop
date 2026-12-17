import PanZk.Zkvm.SemVmQueryPhase

/-! # Replaying a child's duplex from its two streams

The run regions of `TransparentRun` read a child's absorbed words and drawn
words from two heap streams. This region ties the streams to one run of
`dsig_field::Duplex` from the zero state: row `k` of the chain is duplex call
`k`. It reads the call's block length and whether it is drawn from in the
receiver's public call table (a static table read at its own row, so the
schedule is the book's and not the prover's), absorbs that many words of
stream 0 at the running word offset, permutes, and for a drawn-from call
requires the next 17 words of stream 1 to be the call's rate words.

`arg0` is the call index, `arg1` the number of calls. The carried inputs are
the 25 state words, the absorbed word offset, the drawn-from call count, and
the two stream cell pointers. The chain returns the number of words absorbed.
Its head must be called at row 0 (`SP.callRow0`) with the zero state and zero
counters.

The last row hands the state after the last call to region `regionId + 1`
(`finishSrc`), which requires the 25 words of stream 1 that follow the drawn
words to be that state: a later verifier that resumes the duplex (the child's
opening) reads its start state there. The hand-off is one call per row that
only the last row enables. -/

namespace PanZk.Zkvm.TransparentReplay

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmQueryPhase

set_option autoImplicit false

/-- The table row of a duplex call: block length in the low byte, bit 8 set
when the call's output is drawn from. -/
def callRow (c : Nat × Bool) : List (BitVec 64) := [BitVec.ofNat 64 (c.1 + if c.2 then 256 else 0)]

def replaySrc (regionId : Nat) (calls : List (Nat × Bool)) : SemSrc :=
  SP.regionC regionId "transparent_replay" 1 29 do
    let one ← SP.const 1#64; let z ← SP.const 0#64
    let dom30 ← SP.const 0x30#64; let hi80 ← SP.const 0x8000000000000000#64
    let selfId ← SP.const (BitVec.ofNat 64 regionId)
    let k ← SP.arg0; let n ← SP.arg1
    let st ← (List.range 25).mapM SP.carryIn
    let aCur ← SP.carryIn 25; let sCur ← SP.carryIn 26
    let pAbs ← SP.carryIn 27; let pSq ← SP.carryIn 28
    let row ← SP.tread one k (calls.map callRow) (.shift 0) 1
    let desc := row.getD 0 z
    let blkLen ← SP.and desc (← SP.const 0xFF#64)
    let isSq ← SP.shr desc 8
    let sqMask ← SP.bit0 isSq
    let msg ← arenaWordsDyn one (← SP.add (← SP.shl pAbs 1) aCur) 16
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
    let sOff ← SP.add (← SP.shl sCur 4) sCur
    let drawn ← arenaWordsDyn sqMask (← SP.add (← SP.shl pSq 1) sOff) 17
    SP.trapIf (← SP.and sqMask (← neqWords drawn (out.take 17)))
    let aNext ← SP.add aCur blkLen
    let k1 ← SP.addK k 1#64
    let more ← SP.ltu k1 n
    let sNext ← SP.add sCur (← SP.and isSq one)
    let last ← SP.not more
    let _ ← SP.callC last (← SP.add selfId one) k1 n (out ++ [pSq])
    let r ← SP.callNext more selfId k1 n (out ++ [aNext, sNext, pAbs, pSq])
    SP.mux more r aNext

/-- Value ids of `finishSrc`'s word `m` of the 13 cells it reads: cell `i`'s
two words are values `31 + 4 i` and `32 + 4 i`. -/
def finWord (m : Nat) : Nat := 31 + 4 * (m / 2) + m % 2

/-- `finishSrc`'s operations. Values `2 .. 26` are the carried state, `27` the
drawn stream's cell pointer, `28` the constant one; cell `i` of the stream from
cell `off / 2` is read at values `29 + 4 i ..` (13 cells); state word `j` is
compared with stream word `off + j`, the or of the 25 differences is value
`131`, and the region traps unless it is zero. -/
def finishOps (off : Nat) : List SOp :=
  [.const 1#64] ++
    (List.range 13).flatMap (fun i =>
      [.const (BitVec.ofNat 64 (off / 2 + i)), .add 27 (29 + 4 * i), .consRead 28 (30 + 4 * i)]) ++
    (List.range 25).flatMap (fun j => [.xor (finWord (off % 2 + j)) (2 + j)]) ++ [.const 0#64] ++
    (List.range 25).flatMap (fun j => [.or (106 + j) (81 + j)]) ++ [.neZero 131, .trap 132]

/-- The replay chain's last step: the carried state (25 words, then the drawn
stream's cell pointer) is the 25 words of the drawn stream from word `off`.
The book places it at the region id after the chain's, with
`off = 17 * (drawn-from calls)`, the first word past the drawn words. -/
def finishSrc (regionId off : Nat) : SemSrc :=
  SP.regionC regionId "transparent_replay_finish" 1 26 do
    modify fun st => { st with nvals := st.nvals + 105, ops := (finishOps off).reverse ++ st.ops }
    pure 28

end PanZk.Zkvm.TransparentReplay
