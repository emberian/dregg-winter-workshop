-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5Leg

/-! Executable order verifier for the clearing parent. The arena uses
two-word cells. Every digest pointer denotes two consecutive cells. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Pool5Leg

set_option autoImplicit false

def spendId : Nat := 9

def bindingM (sc venue : DW) (expiry : Wire) (ct : DW) : SemM DW :=
  hash32FramedM "solana-squared.flow-order/v2" [(32, sc.wires), (32, venue.wires), (8, [expiry]), (32, ct.wires)]

def spendProg : SemM Wire := do
  let base : Wire := ⟨2⟩
  let expiry : Wire := ⟨3⟩
  let slot : Wire := ⟨4⟩
  let idx : Wire := ⟨5⟩
  let count : Wire := ⟨6⟩
  let anchors : Wire := ⟨7⟩
  let sc := dwAt 8
  let venue := dwAt 12
  let ct := dwAt 16
  let desc := dwAt 20
  let prev := dwAt 24
  let zero ← k 0
  let z : DW := ⟨zero, zero, zero, zero⟩
  requireLtW zero base
  requireLeW slot expiry
  requireLtW idx count
  requireLeW count (← k 256)
  neZeroD desc z
  let ctx ← bindingM sc venue expiry ct
  let out ← childM base
  sameD desc (← fourM (fun i => wordM out (0 + i)) 0)
  let anchor ← fourM (fun i => wordM out (nameWords + i)) 0
  sameD anchor (← readD (← anchors +w (← shlW idx 1)))
  sameD sc (← fourM (fun i => wordM out (nameWords + i)) 4)
  let escrow ← fourM (fun i => wordM out (nameWords + i)) 16
  let fee ← fourM (fun i => wordM out (nameWords + i)) 24
  neZeroD escrow z
  sameD z (← fourM (fun i => wordM out (nameWords + i)) 28)
  requireEqW zero (← wordM out (nameWords + 32))
  sameD ctx (← fourM (fun i => wordM out (nameWords + i)) 33)
  sameD ctx (← fourM (fun i => wordM out (nameWords + i)) 37)
  let next ← chainM prev [escrow, ct, fee]
  return (← allocD next).fromHashPtr

def spendRegion := SemM.regionC spendId "flow_clear_spend" 1 26 spendProg


def ordersId : Nat := 10
def walkId : Nat := 11

def preFront : Nat := 40
def newFront : Nat := 166
def anchorBase : Nat := 292
def firstOrder : Nat := 806
def orderCells : Nat := 666

/-- One invocation per order. A row is two pairs, ciphertext and running
digest, followed by the two 330-cell openings consumed by the parent. -/
def walkProg : SemM Wire := do
  let p ← arg0W .u64
  let left ← arg1W .u64
  let slot : Wire := ⟨2⟩
  let count : Wire := ⟨3⟩
  let sc := dwAt 4
  let venue := dwAt 8
  let desc := dwAt 12
  let prev := dwAt 16
  let zero ← k 0
  requireLtW zero left
  let (base, expiry) ← consReadW p.toConsPtr
  let (index, reserved) ← consReadW (← addKW p 1#64).toConsPtr
  requireEqW reserved zero
  let ct ← readD (← addKW p 2#64)
  let a ← k anchorBase
  let answer ← callW (← k spendId) zero zero
    ([base, expiry, slot, index, count, a] ++ sc.wires ++ venue.wires ++ ct.wires ++ desc.wires ++ prev.wires)
  let here ← addKW p 4#64
  let digest ← readD here
  sameD (← readD answer) digest
  let rest ← left -w (← k 1)
  let next ← addKW p (BitVec.ofNat 64 orderCells)
  let more ← neZeroW rest
  let rid ← k walkId
  let last ← withGuard more (callW rid next rest
    ([slot, count] ++ sc.wires ++ venue.wires ++ desc.wires ++ digest.wires))
  muxW more last here

/-- Open the exact registered terms and shielded pre-state. Return the
ordered digest to the parent. This is a subproof with zero public outs,
so it cannot be installed as the account's 21-output transition. -/
def ordersProg : SemM Wire := do
  let zero ← k 0
  let z : DW := ⟨zero, zero, zero, zero⟩
  let account ← readD (← k 2)
  let inst ← readD (← k 4)
  let (_, slot) ← consReadW (← k 6).toConsPtr
  let (n, asset) ← consReadW (← k 7).toConsPtr
  let vk ← readD (← k 8)
  let small ← readD (← k 10)
  let wide ← readD (← k 12)
  let venue ← readD (← k 14)
  let owner ← readD (← k 16)
  let (next, count) ← consReadW (← k 18).toConsPtr
  let (depth, nfNext) ← consReadW (← k 19).toConsPtr
  let nfRoot ← readNode (← k 20)
  let (r0, r1) ← consReadW (← k 24).toConsPtr
  let (_, pending) ← consReadW (← k 31).toConsPtr
  let prior ← readNode (← k 32)
  requireLeW (← k 2) n
  requireLeW n (← k 48)
  requireLtW zero asset
  requireLeW count (← k 256)
  requireLtW pending (← k (2^24))
  requireLeW next (← k pool5Cap)
  neZeroD owner z
  let terms ← chainM z [⟨← constW tagPool5Leg, asset, ← k startDepth, ← k maxDepth⟩, vk, small, wide, venue, owner]
  sameD terms (dwAt 6)
  let (_, tree) ← frontierM (← k preFront) next z
  let view ← viewM tree ⟨depth, nfRoot, nfNext⟩ (← k anchorBase) count r0 r1 pending prior
  sameD view (dwAt 2)
  let sc ← hash32FramedM "solana-squared.shielded-scope/v1" [(32, inst.wires), (32, account.wires)]
  let result ← callW (← k walkId) (← k firstOrder) n
    ([slot, count] ++ sc.wires ++ venue.wires ++ small.wires ++ z.wires)
  return (← consAllocW result zero).fromConsPtr

def ordersRegion := SemM.regionC ordersId "flow_orders" 1 8 ordersProg
def walkRegion := SemM.regionC walkId "flow_orders_walk" 1 18 walkProg

def spendBook : SemBook where
  name := "pool5_flow_orders"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++ [spendRegion, ordersRegion, walkRegion]

def ordersAbi : StateAbi := ⟨4, 0⟩

def emitOrders (dest : String) : IO Unit := do
  unless checkBookCosts spendBook && checkUniqueRegionIds spendBook && (chainedRegions spendBook).isEmpty &&
      spendBook.srcs.any (fun src => src.regionId == ordersId) &&
      spendBook.regions.all (fun r => decide (SemVmLinks.RegionWF spendBook r)) do
    throw (IO.userError "invalid pool5_flow_orders state book")
  IO.FS.writeBinFile dest (encodeStateBook spendBook ordersAbi)

#assert_std_axioms bindingM spendProg ordersProg walkProg spendBook

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear
