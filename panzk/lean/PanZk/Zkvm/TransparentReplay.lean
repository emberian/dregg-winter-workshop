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
counters. -/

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
    let r ← SP.callNext more selfId k1 n (out ++ [aNext, ← SP.add sCur (← SP.and isSq one), pAbs, pSq])
    SP.mux more r aNext

end PanZk.Zkvm.TransparentReplay
