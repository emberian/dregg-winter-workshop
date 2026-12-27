-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MarginPlan
import PanZk.Zkvm.PartitionFeed

/-! A complete margin position with two named receipt accounts.
`Escrow::new` binds both `system` (whose augmented Farkas header fixes `posted`)
and `scope` (which fixes `posted`, markets, coefficients and both beneficiaries)
into `terms = H system scope`; a participant verifies both from the position
before accepting the account key.

- Action 0 (`fund`, nonce 0): runs the general Farkas program and moves `pre`
  to funded `[posted, 1, 0, 0]`.
- Action 1 (`release`, nonce 1): checks the shared `MarginPlan` transaction
  (which may carry both beneficiaries or a single signing beneficiary so neither
  party can grief the other by withholding its signature). When both are paid
  or the unpaid share is zero, the escrow closes to `[posted, 2, 0, 0]`;
  otherwise it moves to `H (H terms [posted, 2, tag, left]) other` so the
  unpaid beneficiary can collect `left` unilaterally in Action 2.
- Action 2 (`pickup`, nonce 2): unilateral 2-account collection `[escrow, other]`
  closing `H (H terms [posted, 2, tag, left]) other` to `[posted, 2, 0, 0]`. -/

namespace PanZk.Zkvm.GeneralVenueBook.MarginVault
open SemVmRegionsEmit SemDsl SemVmState SolanaSquared.Book
open ProofFission.Book (mulW)

set_option autoImplicit false

def eqDW (x y : DW) : SemM (W .mask) := do
  let l ← orW (← xorW x.a y.a) (← xorW x.b y.b)
  let r ← orW (← xorW x.c y.c) (← xorW x.d y.d)
  eqW (← orW l r) (← lit 0)

def entry : SemM U := do
  let action ← consReadW (← lit 7).toConsPtr
  requireLeW action.1 (← lit 2)
  let z ← lit 0
  let isRelease ← action.1 === (← lit 1)
  let isPickup ← action.1 === (← lit 2)
  let id ← muxW isRelease (← lit 5) (← muxW isPickup (← lit 11) (← lit 4))
  callW id z action.2 ((dwAt 2).wires ++ (dwAt 6).wires)

/-- Funding uses the ordinary system heap. The pointer in cell 7
addresses the system digest and the position digest beside it. -/
def fund : SemM U := do
  let z ← lit 0
  let zero : DW := ⟨z,z,z,z⟩
  let header ← atD 8
  let t := dwAt 6
  let ptr : U := ⟨1⟩
  let system ← readD ptr
  let position ← readD (← addKW ptr 2#64)
  sameD t (← hashD system position)
  sameD (dwAt 2) (← hashD t zero)
  requireEqW (← atD 2).a z
  let before ← hashD system zero
  let _ ← next 8 z z (before.wires ++ system.wires)
  let post ← hashD t ⟨header.c,← lit 1,z,z⟩
  finish post header.a header.c z

/-- Fixed release prefix after the place. The system is at 8,
(posted, prompt, 0, 0) at 10, the salt, claimant and refund account
at 12, 14 and 16. The common plan occupies 18..64. -/
def release : SemM U := do
  let z ← lit 0
  let one ← lit 1
  let plan ← MarginPlan.check
  let place ← atD 2
  requireEqW place.a one
  requireEqW plan.d place.a
  sameD (← atD 20) (← MarginPlan.home)
  let a ← atD 10
  amountM a.a
  requireLeW a.b one
  sameD (dwAt 2) (← hashD (dwAt 6) ⟨a.a,one,z,z⟩)
  let scope ← chainM ⟨← lit 0x4d5247504f533031,plan.b,a.a,a.b⟩ [← atD 12,← atD 14,← atD 16]
  next 6 z (← lit 64) ((dwAt 6).wires ++ scope.wires ++ [z,z,z,z])

/-- Market i. Payouts and coefficients are counted in the same order.
The carried positive and negative totals never wrap around. -/
def market : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let z ← lit 0
  let pos ← MarginPlan.marketPtr i
  let key ← readD pos
  let prices ← readD (← addKW pos 2#64)
  let k := (← consReadW p.toConsPtr).1
  requireLeW (← lit 2) k
  requireLeW k (← lit 64)
  let scope ← chainM (dwAt 6) [key,⟨k,z,z,z⟩]
  next 7 z (← addKW p 1#64) ((dwAt 2).wires ++ scope.wires ++ [⟨10⟩,⟨11⟩,⟨12⟩,⟨13⟩] ++
    prices.wires ++ [z,z,z,z,i,k])

def item : SemM U := do
  let j : U := ⟨0⟩
  let p : U := ⟨1⟩
  let z ← lit 0
  let x ← consReadW p.toConsPtr
  let neg ← bit0W (← shrW x.1 63)
  let mag ← muxW neg (← z -w x.1) x.1
  let term ← mulW mag x.2
  let pos ← wideAdd (⟨10⟩,⟨11⟩) (← wideMux neg (z,z) term)
  let debt ← wideAdd (⟨12⟩,⟨13⟩) (← wideMux neg term (z,z))
  let scope ← hashD (dwAt 6) ⟨j,x.1,z,z⟩
  let prices ← hashD (dwAt 18) ⟨j,x.2,z,z⟩
  let k ← addKW j 1#64
  let id ← muxW (← ltW k ⟨23⟩) (← lit 7) (← lit 9)
  callW id k (← addKW p 1#64) ((dwAt 2).wires ++ scope.wires ++ [pos.1,pos.2,debt.1,debt.2] ++
    (dwAt 14).wires ++ prices.wires ++ [⟨22⟩,⟨23⟩])

def doneMarket : SemM U := do
  sameD (dwAt 14) (dwAt 18)
  let k ← addKW ⟨22⟩ 1#64
  let id ← muxW (← k <w (← atD 18).b) (← lit 6) (← lit 10)
  callW id k ⟨1⟩ ((dwAt 2).wires ++ (dwAt 6).wires ++ [⟨10⟩,⟨11⟩,⟨12⟩,⟨13⟩])

def pay : SemM U := do
  let z ← lit 0
  sameD (dwAt 2) (← hashD (← atD 8) (dwAt 6))
  let posted := (← atD 10).a
  let assets : Wide := (⟨10⟩,⟨11⟩)
  let debt : Wide := (⟨12⟩,⟨13⟩)
  let deficit ← wideLt assets debt
  let amount ← wideSub (← wideMux deficit debt assets) assets
  requireEqW amount.2 z
  requireLeW amount.1 posted
  let rem ← posted -w amount.1
  let claimant ← atD 14
  let refund ← atD 16
  let plan ← atD 18
  let one ← plan.c === (← lit 1)
  let both ← notW one
  let sameOwner ← eqDW claimant refund
  let coalesced ← andW one sameOwner
  let diffOne ← andW one (← notW sameOwner)
  let takeClaim ← eqDW (← atD 56) claimant
  let claimOnly ← andW diffOne takeClaim
  let refundOnly ← andW diffOne (← notW takeClaim)
  sameD (← atD 56) (← muxD refundOnly refund claimant)
  let pay58 ← muxW (← orW both claimOnly) amount.1 (← muxW coalesced posted rem)
  sameD (← atD 58) ⟨pay58,z,z,z⟩
  sameD (← muxD both (← atD 60) refund) refund
  let expect62 : DW := ⟨rem,z,z,z⟩
  sameD (← muxD both (← atD 62) expect62) expect62
  let outAmt ← muxW (← orW both coalesced) posted (← muxW claimOnly amount.1 rem)
  let leftAmt ← posted -w outAmt
  let done ← leftAmt === z
  let two ← lit 2
  let closed ← hashD (dwAt 2) ⟨posted,two,z,z⟩
  let tagBit ← muxW claimOnly (← lit 1) two
  let other ← muxD claimOnly refund claimant
  let pending ← hashD (← hashD (dwAt 2) ⟨posted,two,tagBit,leftAmt⟩) other
  let post ← muxD done closed pending
  sameD post (← atD 22)
  finish post outAmt (← z -w outAmt) z

/-- Action 2: unilateral pickup of the second beneficiary's remaining share
after a single-signer release. Needs only `[escrow, recipient]` in the tx. -/
def pickup : SemM U := do
  let z ← lit 0
  let one ← lit 1
  let two ← lit 2
  let zero : DW := ⟨z,z,z,z⟩
  let place ← atD 2
  requireEqW place.a two
  let a ← atD 10
  amountM a.a
  requireLeW one a.b
  requireLeW a.b two
  requireLtW z a.c
  amountM a.c
  requireLeW a.c a.a
  let recipient ← atD 12
  PartitionFeed.notRights recipient
  let home ← MarginPlan.home
  PartitionFeed.distinct home recipient
  let expectedPre ← hashD (← hashD (dwAt 6) ⟨a.a,two,a.b,a.c⟩) recipient
  sameD (dwAt 2) expectedPre
  let closed ← hashD (dwAt 6) ⟨a.a,two,z,z⟩
  let salt ← chainM zero [⟨← lit MarginPlan.tag,z,one,two⟩,home,closed,recipient,⟨a.c,z,z,z⟩]
  sameD (← atD 0) (← chainM zero [← hashD salt zero,home,recipient])
  finish closed a.c (← z -w a.c) z

def book := program "general_margin_vault_v1" [
  region 0 8 "entry" entry,
  region 1 13 "facet" Margin.facet, region 2 13 "column" Margin.column, region 3 13 "margin" Margin.close,
  region 4 8 "fund" fund, region 5 8 "release" release,
  region 6 12 "market" market, region 7 22 "item" item, region 8 8 "certificate" Margin.entry,
  region 9 22 "done_market" doneMarket, region 10 12 "pay" pay,
  region 11 8 "pickup" pickup]

end PanZk.Zkvm.GeneralVenueBook.MarginVault
