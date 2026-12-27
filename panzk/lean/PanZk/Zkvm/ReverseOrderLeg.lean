-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CanonicalBaseLeg
import PanZk.Zkvm.SolanaSquaredBook.ReverseOrder

/-!
# The three moves of a reverse order

The public argument is the order's opening commitment. The closing
commitment binds the selected (chain, height, block hash, state root).
The standalone receiver recomputes that commitment from its own followed
block and checks the address under the descriptor's bound key. A generic
program call alone cannot authenticate a block. Refunds additionally
require the companion notes proof. Both exits require an existing
delivery contract account. The trie walker accepts hashed children only.

The executable checks below are compared with ReverseLeg on fixtures.
A refinement proof to ReverseOrder.Moves remains open.
-/
namespace PanZk.Zkvm.ReverseOrderLeg

open SemVmRegionsEmit SemVmState SemDsl SolanaSquared.Book
open SolanaSquared.MosaicLeg (Wire readWordsGo packOuts)
open CanonicalBaseLeg
open MlDsaBook (sameL xorL)

set_option autoImplicit false

private def dg (xs : List Wire) (z : Wire) : DW :=
  ⟨xs.getD 0 z, xs.getD 1 z, xs.getD 2 z, xs.getD 3 z⟩

private def perm12 (l : List Wire) : SemM (List Wire) := fun _ => do
  let a ← CertSP.emitOp (.hashAl (l.map (·.id)) 25) rfl
  return (List.range 25).map fun i => ⟨a + i⟩

/-- Framed TurboSHAKE256 of the 37-byte state tag, the exact 236-byte
Terms encoding and a single stage byte. Terms start at byte 53. -/
def state (raw : List Wire) (stage z : Wire) : SemM DW := do
  let head ← [37,0x732d616e616c6f73,0x722e646572617571,0x6f2d657372657665,
               0x6174732f72656472,0x31762f6574 + 236*2^40].mapM lit
  let mut body := #[]
  let mut prev := z
  for w in raw do
    body := body.push (← orW prev (← shlW w 40))
    prev ← shrW w 24
  let last ← orW (← shlW stage 8) (← lit (31*2^16))
  let words := head ++ body.toList ++ [← orW prev (← lit 256), last] ++
    List.replicate 12 z ++ [← lit (2^63)]
  let mut st := List.replicate 25 z
  for i in List.range 3 do
    st ← perm12 (← xorL ((words.drop (17*i)).take 17) st)
  return dg st z

private def shieldSalt (note : DW) (nonce z : Wire) : SemM DW := do
  let head ← [24,0x732d616e616c6f73,0x732e646572617571,0x31762f646c656968,32].mapM lit
  let input := head ++ note.wires ++ [← lit 8,nonce,← lit 31] ++
    List.replicate 4 z ++ [← lit (2^63)] ++ List.replicate 8 z
  return dg (← perm12 input) z

private def nonempty (xs : List Wire) (z : Wire) : SemM Unit := do
  let mut v := z
  for x in xs do v ← orW v x
  requireLtW z v

private def reverse64 (x : Wire) : SemM Wire := do
  let mut w ← lit 0
  for i in List.range 8 do
    w ← orW (← shlW w 8) (← byteAt (fun _ => x) i)
  return w

/-- Read a 20-byte address out of the very same bytes used by the
account commitment. The upper four bytes of the last word are zero. -/
private def address (p : Wire) : SemM (List Wire) := do
  return [← word p, ← word p 8, ← andW (← word p 16) (← lit (2^32-1))]

private def abiAddress (addr : List Wire) (z : Wire) : SemM (List Wire) := do
  let a := addr.getD 0 z
  let b := addr.getD 1 z
  let c := addr.getD 2 z
  return [z, ← shlW a 32, ← orW (← shrW a 32) (← shlW b 32), ← orW (← shrW b 32) (← shlW c 32)]

/-- Keccak-256 of abi.encode(order, asset, recipient, amount, expiry).
The secure trie hashes this word once more. -/
private def receiptKey (raw : List Wire) (inst : DW) (recipient : List Wire)
    (lo hi expiry z : Wire) : SemM (List Wire) := do
  let prefixWords ← [0x45522f4358475244,0x31762f4553524556].mapM lit
  let order ← digest (prefixWords ++ inst.wires ++ raw) 284
  let asset ← abiAddress (← address (← lit 48)) z
  let to ← abiAddress recipient z
  let slot ← digest (order ++ asset ++ to ++
    [z,z,← reverse64 hi,← reverse64 lo,z,z,z,← reverse64 expiry]) 160
  digest slot 32

/-- Tape: 30 words of terms, the 14 words of Place, salt, claimant,
action (0 fund, 1 paid, 2 refund), block number, hash and state root.
Only refunds have a header. Both exits then have two trie paths. -/
def entry : SemM Wire := do
  let z ← lit 0
  let zero : DW := ⟨z,z,z,z⟩
  let a ← readWordsGo #[] (List.range 31)
  let w := fun i => a[i]?.getD z
  let raw := a.toList.take 30
  requireLtW (w 29) (← lit (2^32))
  let delivery ← address (← lit 8)
  let recipient ← address (← lit 28)
  nonempty delivery z
  nonempty recipient z
  nonempty (← xorL delivery recipient) z
  let lo ← word z 68
  let hi ← word z 76
  nonempty [lo,hi] z
  let expiry ← word z 84
  requireLtW z expiry
  requireLtW expiry (← lit (2^40))
  let lamports ← word z 92
  let fee ← word z 100
  requireLtW fee lamports
  requireLtW lamports (← lit (2^62))
  let value ← subW lamports fee
  let notes := dg (← rootAt z 108) z
  let note := dg (← rootAt z 140) z
  let place := (a.toList.drop 30).take 14
  let tx := dg place z
  let key := dg (place.drop 6) z
  let inst := dg (place.drop 10) z
  let salt := dg (a.toList.drop 44) z
  let who := dg (a.toList.drop 48) z
  let act := w 52
  requireLtW act (← lit 3)
  let fund ← act === z
  let paid ← act === (← lit 1)
  let refund ← act === (← lit 2)
  let preStage ← muxW fund z (← lit 1)
  requireEqW (w 34) preStage
  let initial ← state raw z z
  let funded ← state raw (← lit 1) z
  sameD (dwAt 6) initial
  sameD (dwAt 2) (← muxD fund initial funded)
  let blockHash := dg (a.toList.drop 54) z
  let root := dg (a.toList.drop 58) z
  let atBlock ← hashD ⟨w 0,w 53,z,z⟩ (← hashD blockHash root)
  let closed ← hashD (← state raw (← lit 2) z) atBlock
  let post ← muxD fund funded closed
  let _ ← withGuard fund do
    sameD tx (← chainM zero [← hashD salt zero,notes,key])
  let _ ← withGuard (← notW fund) do
    let start ← lit 62
    let afterHeader ← withGuard refund do
      let (next,number,st,stamp) ← blockHeader start blockHash.wires
      requireEqW number (w 53)
      sameL st root.wires
      requireLtW expiry stamp
      let back ← shieldSalt note (w 34) z
      sameD tx (← chainM zero [← hashD back zero,key,notes])
      sameD who zero
      return next
    let pathStart ← muxW refund afterHeader start
    let (p,slots,_) ← account pathStart root.wires (← digest delivery 20)
    let slot ← receiptKey raw inst recipient lo hi expiry z
    let (_,v) ← storage p slots slot
    sameL (← packedRoot v) who.wires
    let _ ← withGuard paid do
      nonempty who.wires z
      let due ← hashD who (← hashD zero (← hashD ⟨← lit 8,value,z,z⟩ zero))
      sameD tx (← chainM zero [← hashD salt due,key])
  let gain ← muxW fund lamports (← subW z lamports)
  packOuts post ([act,gain,z] ++ place) z

def program : SemBook where
  name := "reverse_order_leg"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [SemM.regionCF 0 "reverse_order" 1 8 entry,
    SemM.regionCF 1 "permutation" 1 25 perm,
    SemM.regionCF 2 "absorb" 1 25 sponge,
    SemM.regionCF 3 "fields" 1 4 headerFields,
    SemM.regionCF 4 "branch" 1 2 branch,
    SemM.regionCF 5 "segment" 1 7 segment,
    SemM.regionCF 6 "walk" 1 9 walk]

def emit (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "reverse_order_leg.semstate") (encodeStateBook program ⟨4,17⟩)

end PanZk.Zkvm.ReverseOrderLeg
