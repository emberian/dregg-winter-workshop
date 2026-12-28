-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5Leg

/-!
# Receiving two notes in the depth-12 v5 account

The faucet transaction has two legs. This state program opens the receiver's
raw verifier key and view. It uses the payer's nonce for the salt and the
receiver's nonce for the closing frame. The payer's signature and the ledger
port checks belong to the paired caller. This book has no registration effect.

Private cells 0..35 hold the shared transaction and account fields. The two
compact frontiers start at 40 and 166, followed by the old anchors and one
new anchor at 292. Cells 806..821 are two 128-byte DrgPool5Note bodies.
Cells 822..840 open ShieldedKey.parts with a 65-byte way out.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5Shield

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Pool5Leg hiding book entryProg emit

set_option autoImplicit false

/-- Four consecutive words starting at an even cell. -/
def dgM (i : Nat) : SemM DW := do readD (← k i)

/-- Hash all 128 body bytes with the seven-byte DRGPN5 tag and version 1.
The amount is the first word of the second block. The dispatch tag straddles
the last two blocks. -/
def noteM (base : Nat) (asset zero : Wire) : SemM DW := do
  let a ← dgM base
  let b ← dgM (base + 2)
  let c ← dgM (base + 4)
  let d ← dgM (base + 6)
  sameD a ⟨asset, zero, zero, zero⟩
  sameD ⟨c.b, c.c, c.d, d.a⟩ ⟨zero, zero, zero, zero⟩
  requireLtW zero b.a
  requireLtW b.a (← k amountLimit)
  let tag ← k 0x01354e50475244
  return (← rawM [(7, [tag]), (32, a.wires), (32, b.wires), (32, c.wires), (32, d.wires)]).lo

/-- Recompute the legacy key itself. In particular an unconstrained asset
selector cannot be paired with a genuine verifier key. -/
def termsM (asset zero : Wire) : SemM Unit := do
  let spend ← readNode (← k 822)
  let clear ← readNode (← k 826)
  let pool ← readNode (← k 830)
  let (slack0, slack1) ← consReadW (← k 834).toConsPtr
  let (floor, epoch) ← consReadW (← k 835).toConsPtr
  let verifier ← dgM 836
  let exitKey ← dgM 838
  let (tier, way) ← consReadW (← k 840).toConsPtr
  requireLtW zero asset
  requireLtW zero floor
  requireLtW floor (← k amountLimit)
  requireEqW way (← k 1)
  requireLtW tier (← k 256)
  let lo ← k startDepth
  let hi ← k maxDepth
  let near ← k 4096
  let spread ← k 300
  let vk ← hash32FramedM "solana-squared.vk.shielded/v5"
    [(50, limbs spend), (50, limbs clear), (50, limbs pool),
     (72, [asset, slack0, slack1, floor, epoch, lo, hi, near, spread]),
     (65, verifier.wires ++ exitKey.wires ++ [tier])]
  sameD vk (dwAt 6)
  sameD (← dgM 8) (dwAt 6)

/-- One 64-byte part for the two commitments, then the LE payer nonce.
There are no exits or writes. -/
def openingM (cm0 cm1 z : DW) (payerNonce : Wire) : SemM Unit := do
  let payer ← dgM 10
  let account ← dgM 2
  let salt ← hash32FramedM "solana-squared.shield/v1"
    [(64, cm0.wires ++ cm1.wires), (8, [payerNonce])]
  let tx ← chainM z [← hashD salt z, payer, account]
  sameD tx (← dgM 0)

/-- Append exactly twice, then close once. The nullifier state, reserves
and pending table are the very same wires in both view commitments. -/
def receiveM (cm0 cm1 z : DW) : SemM Unit := do
  let (next, n) ← consReadW (← k 18).toConsPtr
  let (depth, nfNext) ← consReadW (← k 19).toConsPtr
  let root ← readNode (← k 20)
  let (reserve0, reserve1) ← consReadW (← k 24).toConsPtr
  let (present, _) ← consReadW (← k 25).toConsPtr
  let pending ← readNode (← k 26)
  requireLeW present (← k 1)
  requireLeW n (← k 256)
  requireLtW next (← k (4 ^ initialDepth - 2))
  let t : Tree := ⟨depth, root, nfNext⟩
  let (left, preTree) ← frontierM (← k 40) next z
  let base ← k 292
  let pre ← viewM preTree t base n reserve0 reserve1 present pending
  sameD pre (dwAt 2)
  sameD (← dgM 34) (dwAt 2)
  let (next1, left1) ← frontierPushM next left cm0 z
  let (next2, left2) ← frontierPushM next1 left1 cm1 z
  let (claimed, postTree) ← frontierM (← k 166) next2 z
  sameGridM (left2.toList.zip claimed.toList)
  let newRoot ← frontierRootM next2 left2 z
  sameD newRoot (← readD (← base +w (← shlW n 1)))
  let full ← eqW n (← k 256)
  let newBase ← muxW full (← addKW base 2#64) base
  let count ← muxW full n (← addKW n 1#64)
  let post ← viewM postTree t newBase count reserve0 reserve1 present pending
  sameD post (← dgM 16)

/-- Only the ordinary 17 closing words leave the receiver. -/
def publishFrameM : SemM Wire := do
  let zero ← k 0
  let kind ← k 3
  let tx ← dgM 0
  let account ← dgM 2
  let inst ← dgM 4
  let (nonce, slot) ← consReadW (← k 6).toConsPtr
  let (cash, _) ← consReadW (← k 808).toConsPtr
  let (tokens, _) ← consReadW (← k 816).toConsPtr
  let post ← dgM 16
  let rootPtr ← allocD post
  let tail ← publishM zero ([kind, cash, tokens] ++ tx.wires ++ [nonce, slot] ++ account.wires ++ inst.wires)
  let ret ← consAllocW rootPtr.fromHashPtr tail
  return ret.fromConsPtr

def entryProg : SemM Wire := do
  let zero ← k 0
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (payerNonce, asset) ← consReadW (← k 7).toConsPtr
  termsM asset zero
  let cm0 ← noteM 806 zero zero
  let cm1 ← noteM 814 asset zero
  openingM cm0 cm1 z payerNonce
  receiveM cm0 cm1 z
  publishFrameM

def book : SemBook where
  name := "pool5_shield_leg"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [SemM.regionC 0 "pool5_shield" 1 8 entryProg]

def emit (dest : String) : IO Unit := do
  unless checkBookCosts book && checkUniqueRegionIds book && (chainedRegions book).isEmpty &&
      book.regions.all (fun r => decide (SemVmLinks.RegionWF book r)) do
    throw (IO.userError "invalid pool5_shield_leg state book")
  IO.FS.writeBinFile dest (encodeStateBook book Pool5Leg.abi)

#assert_std_axioms noteM termsM openingM receiveM publishFrameM entryProg book

end PanZk.Zkvm.SolanaSquared.Pool5Shield
