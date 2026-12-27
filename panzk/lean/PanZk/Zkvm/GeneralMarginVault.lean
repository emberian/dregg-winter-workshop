-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MarginPlan

/-! A complete margin position with two named receipt accounts. The
funding run calls the general Farkas program. The release opens the
same position in the same account. A separate read-only leg of each
partition checks its payout root in the common transaction. -/

namespace PanZk.Zkvm.GeneralVenueBook.MarginVault
open SemVmRegionsEmit SemDsl SemVmState SolanaSquared.Book
open ProofFission.Book (mulW)

set_option autoImplicit false

def entry : SemM U := do
  let action ← consReadW (← lit 7).toConsPtr
  requireLeW action.1 (← lit 1)
  let z ← lit 0
  let id ← muxW (← neZeroW action.1) (← lit 5) (← lit 4)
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
  let closed ← hashD (dwAt 6) ⟨a.a,← lit 2,z,z⟩
  sameD closed (← atD 22)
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
  let claimant ← atD 14
  let refund ← atD 16
  let plan ← atD 18
  let one ← plan.c === (← lit 1)
  -- One recipient only when both positions have the same owner.
  sameD (← muxD one claimant refund) refund
  sameD (← atD 56) claimant
  sameD (← atD 58) ⟨← muxW one posted amount.1,z,z,z⟩
  sameD (← atD 60) refund
  sameD (← atD 62) ⟨← posted -w amount.1,z,z,z⟩
  finish (← atD 22) amount.1 (← z -w posted) z

def book := program "general_margin_vault_v1" [
  region 0 8 "entry" entry,
  region 1 13 "facet" Margin.facet, region 2 13 "column" Margin.column, region 3 13 "margin" Margin.close,
  region 4 8 "fund" fund, region 5 8 "release" release,
  region 6 12 "market" market, region 7 22 "item" item, region 8 8 "certificate" Margin.entry,
  region 9 22 "done_market" doneMarket, region 10 12 "pay" pay]

end PanZk.Zkvm.GeneralVenueBook.MarginVault
