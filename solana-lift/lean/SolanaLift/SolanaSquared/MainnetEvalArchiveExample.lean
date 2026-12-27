-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalCustodyLayouts
import SolanaLift.Vault.CleanLedgerRuns

/-!
# Two enqueues, a partial settlement and two claims

Exercise the emitted handler source via `Clean.main.eval`. As in
`CleanLedgerRuns` this is a layout test with a model runtime. We give
distinct answers for the two record links, derive test addresses from the
sequence and service only prefunded creations. It does not construct an
SVM history, a real Keccak implementation or a proof for the receipt.
-/

namespace SolanaLift.Vault.Clean.ArchiveExample
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit
open SolanaLift.Vault.Clean.Runs (b32 z memory vaultData wallet flatRuntime pidB)

set_option autoImplicit false

private def runtime : Runtime := fun name args g => do
  match args with
  | [p, 3, _, out, bump] =>
    if name == sysFindPda then
      let a ← g.load .b8 (p + 32)
      let i ← g.load .b8 a
      let m ← write (b32 (70 + i.toUInt8)) out g
      return (0, ← write [255] bump m)
    else flatRuntime name args g
  | [p, 3, out] =>
    if name == sysKeccak && g.load .b8 (p + 40) == some 160 then
      let a ← g.load .b8 (p + 32)
      let i ← g.load .b8 a
      return (0, ← write (b32 (40 + i.toUInt8)) out g)
    else flatRuntime name args g
  | [ix, _, 1, _, _] =>
    if name == sysInvoke then
      let data ← g.load .b8 (ix + 24)
      guard (g.load .b4 data == some 13 && g.load .b8 (data + 4) == some 0)
      let space ← g.load .b8 (data + 12)
      guard (space == 200 || space == 344)
      let metas ← g.load .b8 (ix + 8)
      let key ← g.load .b8 metas
      let a := key - .ofNat aKey
      guard (g.load .b8 (a + .ofNat aLen) == some 0)
      let lam ← g.load .b8 (a + .ofNat aLamports)
      let owner := Vault.bytesAt g (data + 20) 32
      return (0, ← write (owner ++ leB 8 lam ++ leB 8 space ++ z space.toNat) (a + .ofNat aOwner) g)
    else flatRuntime name args g
  | _ => flatRuntime name args g

private def run (as : List Runs.Given) (ix : List UInt8) : Option GuestMem :=
  match main.eval runtime statements 200 0 (memory as ix) with
  | .ok m => some m
  | _ => none

/-- Read back the returned account, including the length and lamports,
for the next invocation at a different position. -/
private def takeBack (g : GuestMem) (as : List Runs.Given) (i : Nat) : Option Runs.Given := do
  let a := Runs.at_ as i
  let lam ← wd g (a + aLamports)
  let len ← wd g (a + aLen)
  guard (len.toNat ≤ vaultV3Len)
  return .acc false true (Vault.bytesAt g (.ofNat (a + aKey)) 32)
    (Vault.bytesAt g (.ofNat (a + aOwner)) 32) lam (Vault.bytesAt g (.ofNat (a + aData)) len.toNat)

private def systemAccount : Runs.Given := .acc false false (z 32) (z 32) 1 []
private def vacant (k : UInt8) : Runs.Given := .acc false true (b32 k) (z 32) 10000000 []
private def start : Runs.Given :=
  let data := vaultData 3000 0
  .acc false true (b32 21) pidB 9000000 (data.take v3InboxSeq ++ leB 8 4 ++ data.drop v3InboxChain)

private def post (v : Runs.Given) (i : UInt8) : Option (Runs.Given × Runs.Given) := do
  let as := [wallet 40, v, vacant (70 + i), systemAccount]
  let m ← run as ([2] ++ z 40 ++ b32 40 ++ b32 41 ++ z 8)
  return (← takeBack m as 1, ← takeBack m as 2)

private def settleTwo (link : UInt8) : Option (Runs.Given × Runs.Given) := do
  let (v, first) ← post start 4
  let (v, second) ← post v 5
  let receipt := Runs.Given.acc false false (b32 22) (b32 13) 1000
    (leB 8 2 ++ z 96 ++ b32 40 ++ b32 21 ++ b32 1 ++ b32 2 ++ z 32 ++ b32 7 ++
      leB 8 2 ++ leB 8 2000 ++ b32 14 ++ b32 link ++ leB 8 5 ++ leB 8 4000 ++ z 56)
  let as := [wallet 40, v, receipt, vacant 79, systemAccount, first, second]
  let m ← run as [3]
  return (← takeBack m as 1, ← takeBack m as 3)

private def exit (v box payee : Runs.Given) (i : UInt64) : Option (Runs.Given × Runs.Given × Runs.Given × List UInt64) := do
  let as := [v, box, payee, .again 2]
  let m ← run as ([4] ++ leB 8 9 ++ leB 8 i ++ z 32 ++ leB 8 1000 ++ z 8 ++ b32 40 ++ z 384)
  let a := Runs.at_ as 0
  let b := Runs.at_ as 1
  let reads := [a + (aData + v3InboxSeq), a + (aData + v3ConsumedSeq), a + aLamports,
    b + aLen, b + (aData + obExitsCount), b + (aData + obClaimedCount), b + (aData + obBitmap),
    Runs.at_ as 2 + aLamports]
  return (← takeBack m as 0, ← takeBack m as 1, ← takeBack m as 2, ← reads.mapM (wd m))

private def exampleRun : Option (List UInt64 × Bool × List UInt64) := do
  let (v, box) ← settleTwo 44
  let (v, box, payee, first) ← exit v box (wallet 40) 0
  let refused := (exit v box payee 0).isNone
  let (_, _, _, last) ← exit v box payee 1
  return (first, refused, last)

-- The tip's link (45) is wrong for the partial settlement at cursor 5.
#guard (settleTwo 45).isNone
-- The first claim leaves its bit and count. A repeated claim is refused.
-- The second index still pays and closes the box.
#guard exampleRun == some ([6, 5, 8999000, 344, 2, 1, 1, 2000], true, [6, 5, 8998000, 0, 0, 0, 0, 10003000])

end SolanaLift.Vault.Clean.ArchiveExample
