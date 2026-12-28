-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLayout
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceExecution

/-! Two-instruction evidence book for the separate paid-pair rehearsal. The external unit is still a message.
The extra path is for a single chain program, no calls, unchanged owners and
lengths, and live final accounts. The original book and its key are separate. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.Book
set_option autoImplicit false

def countAt (n : Wire) : SemM Wire := do atCell (← shlW n 5) 44

/-- Region 32 reads the current instruction's indices. For a pair, invoke
checks the offset at p+1 against the cursor returned by the preceding call.
Singletons use their original advice, including the CU field at p+1. -/
def positionForMessage : SemM Wire := do
  let i ← arg0W
  let p ← arg1W
  let start ← carryInW 0
  let seg ← carryInW 1
  let (msg, _) ← consReadW (← atCell p 2).toConsPtr
  let (keys, _) ← consReadW (← atCell p 3).toConsPtr
  let (_, head) ← consReadW msg.toConsPtr
  let n ← andW (← shrW head 24) (← k 255)
  let (_, cursor) ← consReadW (← atCell p 1).toConsPtr
  let pair ← (← byteAt msg (← countAt n)) === (← k 2)
  let at_ ← muxW pair cursor (← indicesAt n)
  let nacc ← byteAt msg (← atCell at_ (2^64-1))
  let a ← byteAt msg (← at_ +w i)
  requireLtW a n
  let (cells, first) ← consReadW (← keys +w (← shlW a 2)).toConsPtr
  requireLeW first i
  requireEqW (← byteAt msg (← at_ +w first)) a
  let again ← first <w i
  let (len, len') ← consReadW (← atCell cells 10).toConsPtr
  requireLtW len (← k (2^23))
  let words := fun x => do shrW (← atCell x 7) 3
  let z ← k 0
  let most ← words (← muxW (← len <w len') len' len)
  let last ← muxW again (← atCell start 1) (← (← start +w (← words len)) +w (← k (11+1280+1)))
  sameL (← cellsM seg 2) [start, last, ← muxW again z (← atCell most 11), ← muxW again first cells]
  let i' ← atCell i 1
  sem_if (← i' <w nacc) then
    callNextW (← k 32) i' p [last, ← atCell seg 2]
  else
    pure last

/-- Region 46. Each call has its own base, CU, directory row, indices,
input tail, accounts and segments. Both use the same authenticated bytes.
Return the next program cursor and this machine's changed-cell count. -/
def invoke : SemM Wire := do
  let p ← arg0W
  let cursor ← arg1W
  let msg ← carryInW 0
  let program ← carryInW 1
  let a ← cellsM p 4
  let z ← k 0
  let one ← k 1
  requireEqW (idx a 4) msg
  requireEqW (← byteAt msg cursor) program
  let at_ ← atCell cursor 2
  requireEqW (idx a 3) at_
  let nacc ← byteAt msg (← atCell cursor 1)
  requireLtW nacc (← k 128)
  let lenAt ← at_ +w nacc
  let len0 ← byteAt msg lenAt
  let len1 ← byteAt msg (← atCell lenAt 1)
  let long ← (← k 128) <=w len0
  impliesM long (← (← neZeroW len1) &&w (← len1 <w (← k 128)))
  let len ← muxW long (← (← andW len0 (← k 127)) ^w (← shlW len1 7)) len0
  let dataAt ← muxW long (← atCell lenAt 2) (← atCell lenAt 1)
  let (_, image, inputLen) ← Run.layoutM p msg (idx a 7) (idx a 5) (idx a 2) z program nacc len dataAt z one
  requireLtW (idx a 1) (← k 200001)
  let (changes, cells) ← Run.executeM (idx a 0) one z (idx a 7) inputLen (idx a 1) z image
  requireEqW cells one
  return (← consAllocW (← dataAt +w len) changes).fromConsPtr

/-- Read the same logical cell of (initial, intermediate), (intermediate,
final) and (initial, final). The three tables need not be adjacent. -/
def triple (a b net j : Wire) : SemM (Wire × Wire × Wire) := do
  let (x, y) ← consReadW (← a +w j).toConsPtr
  let (m, u) ← consReadW (← b +w j).toConsPtr
  let (old, final) ← consReadW (← net +w j).toConsPtr
  sameL [x, y, u] [old, m, final]
  return (x, y, u)

def countChange (count x y : Wire) : SemM Wire := do
  count -w ⟨(← neZeroW (← xorW x y)).id⟩

/-- Region 48. Changes which cancel across calls count once in each call,
never in the net column. The next serialization zeroes its padding. -/
def dataWords : SemM Wire := do
  let j ← arg0W
  let len ← arg1W
  let a ← carryInW 0
  let b ← carryInW 1
  let net ← carryInW 2
  let own ← carryInW 3 .mask
  let (x, y, u) ← triple a b net (← atCell j 11)
  impliesM (← notW own) (← (← x === y) &&w (← y === u))
  let ca ← countChange (← carryInW 4) x y
  let cb ← countChange (← carryInW 5) y u
  let cn ← countChange (← carryInW 6) x u
  let next ← atCell j 1
  let bytes ← shlW next 3
  impliesM (← len <w bytes) (← y <w (← byteShl (← k 1) len))
  sem_if (← bytes <w len) then
    callNextW (← k 48) next len [a,b,net,⟨own.id⟩,ca,cb,cn]
  else do
    return (← allocD ⟨ca,cb,cn,← k 0⟩).fromHashPtr

/-- Region 47. Region 31 checks the net table's keys, flags, owner
permissions, wallet, rent and balanced total. Here each invocation must
also balance independently and can change only its permitted cells. -/
def joinAccounts : SemM Wire := do
  let i ← arg0W
  let n ← arg1W
  let ta ← carryInW 0
  let tb ← carryInW 1
  let tn ← carryInW 2
  let invoked ← carryInW 3
  let recAt_ := fun (t : Wire) => do t +w (← shlW i 2)
  let (a, _) ← consReadW (← recAt_ ta).toConsPtr
  let (b, _) ← consReadW (← recAt_ tb).toConsPtr
  let (net, _) ← consReadW (← recAt_ tn).toConsPtr
  let mark := fun t => do cellsM (← atCell (← recAt_ t) 1) 1
  sameL (← mark ta) (← mark tn)
  sameL (← mark tb) (← mark tn)
  let z ← k 0
  -- Word zero is rebuilt at each serialization. The loader supplies the
  -- flags. The entrypoint may store the original byte length in bits 32..63.
  let (flags, aEnd) ← consReadW a.toConsPtr
  let (bStart, bEnd) ← consReadW b.toConsPtr
  let (before, after) ← consReadW net.toConsPtr
  sameL [flags, flags, flags] [bStart, before, after]
  let mut header : Words := [flags]
  for j in [1,2,3,4,5,6,7,8,10] do
    let (x, y, u) ← triple a b net (← k j)
    sameL [x,x] [y,u]
    header := header ++ [x]
  let key := headD (header.drop 1)
  -- Sysvar1nstructions is synthesized by the runtime, never a ledger image.
  apartM key (← constD ⟨0x66d17b1817d5a706#64, 0xc0c2fd5504d4da35#64, 0xa57556218fc624c1#64, 0x000000085fcbbadb#64⟩)
  let program ← readD invoked
  let executable ← bit0W (← shrW (idx header 0) 24)
  requireEqW executable (← sameDW key program)
  let (_, came) ← consReadW (← atCell (← recAt_ tn) 1).toConsPtr
  impliesM (← (← isZeroW i) ||w executable) (← isZeroW came)
  let owner := headD (header.drop 5)
  let len := idx header 9
  requireLtW len (← k (2^23))
  requireLtW flags (← k (2^32))
  let stamped ← flags ^w (← shlW len 32)
  requireW (← (← aEnd === flags) ||w (← aEnd === stamped))
  requireW (← (← bEnd === flags) ||w (← bEnd === stamped))
  let writable ← bit0W (← shrW (idx header 0) 16)
  let own ← writable &&w (← sameDW owner program)
  let (x, y, u) ← triple a b net (← k 9)
  requireLtW y (← k (2^57))
  requireLtW z u
  impliesM (← notW writable) (← (← x === y) &&w (← y === u))
  impliesM (← notW own) (← (← x <=w y) &&w (← y <=w u))
  let lost ← (← (← carryInW 4) +w x) -w y
  -- Count both physical writes. Only the canonical flags reach region 31.
  let ca ← countChange (← countChange (← carryInW 5) flags aEnd) x y
  let cb ← countChange (← countChange (← carryInW 6) flags bEnd) y u
  let cn ← countChange (← carryInW 7) x u
  let some_ ← neZeroW len
  let data ← withGuard some_ (do
    readD (← callW (← k 48) z len [a,b,net,⟨own.id⟩,ca,cb,cn]))
  let counts ← muxD some_ data ⟨ca,cb,cn,z⟩
  let next ← atCell i 1
  sem_if (← next <w n) then
    callNextW (← k 47) next n [ta,tb,tn,invoked,lost,counts.a,counts.b,counts.c]
  else do
    sameL [lost,counts.a,counts.b] [z,z,z]
    pure counts.c

/-- Region 45. One envelope, two mandatory calls, then exactly one
ordinary account pass from the post-fee initial state to the final state.
The payer's old leaf adds the fee back once. -/
def runPair : SemM Wire := do
  let p ← arg0W
  let remaining ← arg1W
  let a ← cellsM p 7
  let first := idx a 0
  let second := idx a 3
  let msg := idx a 4
  let bytes := idx a 5
  let tx := headD (a.drop 8)
  let z ← k 0
  let zero := zeroD z
  let one ← k 1
  requireLeW bytes (← k 3584)
  let (domain, head) ← consReadW msg.toConsPtr
  requireEqW domain (idx (← literal "SSQPLD01").2 0)
  requireEqW (← andW head (← k 0xffff)) one
  let ro ← andW (← shrW head 16) (← k 255)
  let n ← andW (← shrW head 24) (← k 255)
  requireLtW one n
  requireLtW n (← k 128)
  requireLtW ro n
  let life ← keyAt msg n
  sameL [life.a, life.b, life.c] ((← cellsM (← k 4) 2).drop 1)
  let count ← countAt n
  requireEqW (← byteAt msg count) (← k 2)
  let cursor ← atCell count 1
  let program ← byteAt msg cursor
  requireLtW program n
  requireLeW n (← program +w ro)
  let key ← keyAt msg program
  apartM key (← tokenId)
  apartM key (← token2022Id)
  -- Compute budget and signature precompiles, as in partial_zk.rs.
  apartM key (← constD ⟨0x321721e56f460603#64, 0xe79bc372baadecff#64, 0x6b12f7c5bbe58cbc#64, 0x000000403a9b432c#64⟩)
  apartM key (← constD ⟨0xbefb937cd6467d03#64, 0xff408d838f42f912#64, 0x648af42749747005#64, 0x000000804470cafc#64⟩)
  apartM key (← constD ⟨0xf0cc50f020fcc604#64, 0xf58c9f1c21d78455#64, 0x1e6a16bb8547c19e#64, 0x0000002012e83028#64⟩)
  apartM key (← constD ⟨0xb571ea2fec0d9206#64, 0x03a92d744d8123b7#64, 0x565d79db5fe7831c#64, 0x000000208047758e#64⟩)
  let invokeAt := fun r at_ => do consReadW (← callW (← k 46) r at_ [msg,program]).toConsPtr
  let (mid, ca) ← invokeAt first cursor
  let stop ← atCell bytes 8
  requireLtW mid stop
  let (last, cb) ← invokeAt second mid
  requireEqW last stop
  let (ta, _) ← consReadW (← atCell first 3).toConsPtr
  let (tb, _) ← consReadW (← atCell second 3).toConsPtr
  let invoked := (← allocD key).fromHashPtr
  -- A change subtracts an all-ones mask, adding one. Start each call
  -- at minus its observed count, and the net count at zero.
  let changes ← callW (← k 47) z n [ta,tb,idx a 6,invoked,z,(← z -w ca),(← z -w cb),z]
  let _ ← callW (← k 33) z (idx a 7) ([msg,n] ++ zero.wires)
  let (salt, _) ← digestOf (← isZeroW z) msg stop
  let tx0 ← chainM zero [← hashD salt zero]
  let claim0 ← chainM zero [tx, ⟨← k 10,z,z,z⟩]
  let (did, sums) ← consReadW (← callW (← k 31) z p
    (tx0.wires ++ claim0.wires ++ [z,z,invoked,z])).toConsPtr
  let (tx', claim') ← consReadW did.toConsPtr
  let (lost, differ) ← consReadW sums.toConsPtr
  requireEqW lost z
  requireEqW differ changes
  let claim ← successfulClaim tx tx' claim' (idx a 2)
  let after ← hashD (dwAt 2) claim
  let left ← remaining -w one
  sem_if (← neZeroW left) then do
    messageM (idx a 12) (idx a 1) left after
  else do
    requireEqW (idx a 1) z
    return (← allocD after).fromHashPtr

def dispatch : SemM Wire := do
  let p ← arg0W
  let (msg, _) ← consReadW (← atCell p 2).toConsPtr
  let (_, head) ← consReadW msg.toConsPtr
  let n ← andW (← shrW head 24) (← k 255)
  sem_if (← (← byteAt msg (← countAt n)) === (← k 2)) then
    callW (← k 45) p (← arg1W) (dwAt 2).wires
  else
    runOne

def book : SemBook :=
  { sbpfEvidenceBook with
    name := "solana_squared_sbpf_evidence_pair"
    srcs := ((sbpfEvidenceBook.srcs.set 25 (SemM.regionC 25 "dispatch" 1 4 dispatch)).set 32
      (SemM.regionC 32 "position" 1 2 positionForMessage)) ++
      [SemM.regionC 45 "run_pair" 1 4 runPair, SemM.regionC 46 "invoke" 1 2 invoke,
       SemM.regionC 47 "join_accounts" 1 8 joinAccounts, SemM.regionC 48 "join_data" 1 7 dataWords] }

def emit (dir : String) : IO Unit := do
  IO.FS.createDirAll dir
  Fold.writeBook dir book.name book ⟨4,5⟩

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook
