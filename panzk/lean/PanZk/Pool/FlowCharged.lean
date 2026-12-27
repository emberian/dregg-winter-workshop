-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowReserve

/-! The L1 settlement binds the fee outputs of the very spends that
    produced the escrows. The extra public words are the four third
    commitments and their sum in lamports. Each live slot has the same
    fee opening as FlowOrderAdmission.orderM. Empty slots pay zero. -/

namespace PanZk.Pool.FlowKeeperSettle

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Pool.PoolSpend (poolDomain)
open PanZk.Pool.Pool5Spend (note5Tag)
open PanZk.Pool.CoReceiptFill (selectMaskVec)

private def paidSlot (p : PubWires) (k : Consts) (s : SlotWires) (t : Sums) (rate total : WWord) (cm : WVec 4) : SlabM (Sums × WWord) := do
  let a ← asksM p k
  let amount ← allocPrivWord
  let collateral ← allocPrivWord
  let left ← allocPrivWord
  let owner ← allocPrivVec 4
  let saltIn ← allocPrivVec 3
  let moneyOwner ← allocPrivVec 4
  let goodsOwner ← allocPrivVec 4
  let saltOut ← allocPrivVec 3
  let unitGives ← selectMaskW a.sell p.size p.price
  let unitGets ← selectMaskW a.sell p.price p.size
  let spent ← mulW a.fill unitGives
  let got ← mulW a.fill unitGets
  assertAddNoOverflowW spent left amount
  let money ← selectMaskW a.sell got left
  let goods ← selectMaskW a.sell left got
  let asset ← selectMaskVec a.sell p.goods p.money
  let terms ← turboShake1BlockW termsTagBytes
    (moneyOwner ++w goodsOwner ++w saltOut ++w WVec.ofSingle a.sell ++w WVec.ofSingle a.tick ++w WVec.ofSingle a.qty) poolDomain
  let tag ← turboShake1BlockW flowTagBytes (p.venue ++w terms ++w WVec.ofSingle collateral) poolDomain
  let cmIn ← turboShake1BlockW note5Tag (asset ++w WVec.ofSingle amount ++w owner ++w tag ++w saltIn) poolDomain
  let cmMoney ← turboShake1BlockW note5Tag (p.money ++w WVec.ofSingle money ++w moneyOwner ++w k.none4 ++w saltOut) poolDomain
  let cmGoods ← turboShake1BlockW note5Tag (p.goods ++w WVec.ofSingle goods ++w goodsOwner ++w k.none4 ++w saltOut) poolDomain
  assertGatedEqVec a.live s.escrow cmIn
  assertGatedEqVec a.live s.money cmMoney
  assertGatedEqVec a.live s.goods cmGoods
  assertZeroWhenMaskZeroVec a.live s.escrow
  assertZeroWhenMaskZeroVec a.live s.money
  assertZeroWhenMaskZeroVec a.live s.goods
  let b ← selectMaskW a.sell k.zero a.fill
  let o ← selectMaskW a.sell a.fill k.zero
  let bought ← addNoOverflowW t.bought b
  let sold ← addNoOverflowW t.sold o
  let buy ← selectMaskW a.sell k.zero a.qty
  let lots ← selectMaskW a.live buy k.zero
  let fee ← mulW lots rate
  let feeCm ← turboShake1BlockW note5Tag (asset ++w WVec.ofSingle fee ++w owner ++w s.escrow ++w saltIn) poolDomain
  assertGatedEqVec a.live cm feeCm
  assertZeroWhenMaskZeroVec a.live cm
  let due ← addNoOverflowW total fee
  return (⟨bought, sold⟩, due)

private def paidSlots (p : PubWires) (k : Consts) (rate : WWord) :
    List (SlotWires × WVec 4) → Sums → WWord → SlabM (Sums × WWord)
  | [], t, sum => pure (t, sum)
  | (s, cm) :: l, t, sum => do
    let (t', next) ← paidSlot p k s t rate sum cm
    paidSlots p k rate l t' next

def chargedM : SlabM Unit := do
  let p ← allocPub
  let slots ← allocSlots 4
  let fees ← slots.mapM fun s => do
    let cm ← allocPubVec 4
    pure (s, cm)
  let due ← allocPubWord
  let k ← constsM
  let rate ← allocPrivWord
  assertEqConstW rate (BitVec.ofNat 64 FlowReserve.clearingFee)
  let (t, total) ← paidSlots p k rate fees ⟨k.zero, k.zero⟩ k.zero
  let l ← addNoOverflowW t.bought p.out
  assertAddNoOverflowW t.sold p.into l
  assertEqW total due

def chargedKey : Option (SlabCircuit × Array Nat) :=
  match Dsig.Compiler.SlabLinElim.elimCompact [] ⟨SlabM.build chargedM, []⟩ with
  | some (c, kept) => if c.calls.isEmpty then some (c.base, kept) else none
  | none => none

end PanZk.Pool.FlowKeeperSettle
