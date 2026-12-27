-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PartitionFeed

/-! Complete sets held as bearer rights. A price vector can come only from
a settled commitment, an authenticated observation or expiry. For bearer changes the issuer opens the transaction of the rights book, with two owners, no exits, the changed cells and the reserved rights account last. -/

namespace PanZk.Zkvm.GeneralVenueBook.Partition

open SemVmRegionsEmit SemDsl SemVmState SolanaSquared.Book
open ProofFission.Book (mulW)

set_option autoImplicit false

/-- After the bound place, cells 8–9 are the parameters (tag, legs, unit,
deadline), 10–11 the market name, 12–13 the action (kind, units, leg,
sets before), 14–15 the transaction number and resolution flag, 16–17 the
holder. Each row from cell 18 has a price and three reserved words. -/
def entry : SemM U := do
  let z ← lit 0
  let one ← lit 1
  let t ← atD 8
  let a ← atD 12
  let r ← atD 14
  requireEqW t.a (← lit 0x50415254495431)
  requireLeW (← lit 2) t.b
  requireLeW t.b (← lit 16)
  requireLtW z t.c
  amountM t.c
  sameD (dwAt 6) (← hashD t (← atD 10))
  requireLeW a.a (← lit 3)
  amountM a.b
  requireLtW z a.b
  amountM a.d
  requireLeW r.b one
  let mint ← a.a === z
  let redeem ← leW (← lit 2) a.a
  let expire ← a.a === (← lit 3)
  let done ← r.b === one
  -- A normal redemption always consumes an existing settlement.
  requireW (← orW (← notW (← a.a === (← lit 2))) done)
  requireW (← notW (← andW done (← orW mint expire)))
  let slot := (← atD 2).b
  requireW (← orW (← notW expire) (← leW t.d slot))
  requireW (← orW (← notW mint) (← slot <w t.d))
  requireLtW a.c (← muxW redeem t.b one)
  let zero : DW := ⟨z,z,z,z⟩
  next 1 z (← lit 18) ((dwAt 2).wires ++ (dwAt 6).wires ++ zero.wires ++
    zero.wires ++ zero.wires ++ [z,z])

/-- Sum the price vector and record the two sides of each issued or
returned right. Modes 0 and 1 always touch the entire partition. An
expired market pays differences of floor(q * i / legs). -/
def row : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let z ← lit 0
  let t ← atD 8
  let a ← atD 12
  let r ← atD 14
  let place ← atD 2
  let middle ← atD 4
  let home : DW := ⟨place.c, place.d, middle.a, middle.b⟩
  let price := (← readD p).a
  let j ← addKW i 1#64
  let expire ← a.a === (← lit 3)
  let paid ← orW expire (← neZeroW r.b)
  let total ← plus ⟨22⟩ price
  requireLeW total (← muxW paid t.c z)
  withGuard expire (do checkDiv (← mulW j t.c) t.b total)
  let prices ← hashD (dwAt 10) ⟨i,price,z,z⟩
  let here ← i === a.c
  let unit ← muxW here price ⟨23⟩
  let touched ← orW (← a.a <w (← lit 2)) here
  let delta ← muxW (← a.a === z) (← z -w a.b) a.b
  let issuer ← chainM (dwAt 14) [home, ⟨i,delta,z,z⟩]
  let holder ← chainM (dwAt 18) [home, ⟨i,← z -w delta,z,z⟩]
  let ours ← muxD touched issuer (dwAt 14)
  let theirs ← muxD touched holder (dwAt 18)
  let go ← muxW (← j <w t.b) (← lit 1) (← lit 2)
  callW go j (← addKW p 2#64) ((dwAt 2).wires ++ (dwAt 6).wires ++ prices.wires ++
    ours.wires ++ theirs.wires ++ [total,unit])

def account : SemM U := do
  let z ← lit 0
  let one ← lit 1
  let zero : DW := ⟨z,z,z,z⟩
  let t ← atD 8
  let a ← atD 12
  let r ← atD 14
  let place ← atD 2
  let middle ← atD 4
  let home : DW := ⟨place.c, place.d, middle.a, middle.b⟩
  let holder ← atD 16
  let mint ← a.a === z
  let redeem ← leW (← lit 2) a.a
  let done ← neZeroW r.b
  let paid ← orW done redeem
  requireEqW ⟨22⟩ (← muxW paid t.c z)
  let terms := dwAt 6
  let old ← hashD terms ⟨a.d,r.b,z,z⟩
  sameD (dwAt 2) (← hashD old (← muxD done (dwAt 10) zero))
  let burn ← muxW (← a.a === one) a.b z
  requireLeW burn a.d
  let sets ← muxW mint (← a.d +w a.b) (← a.d -w burn)
  amountM sets
  let state ← hashD terms ⟨sets,← muxW paid one z,z,z⟩
  let post ← hashD state (← muxD paid (dwAt 10) zero)
  let value ← mulW a.b (← muxW redeem ⟨23⟩ t.c)
  requireEqW value.2 z
  -- Returning a losing claim still retires the cells. Only its cash is zero.
  amountM value.1
  let cash ← muxW mint value.1 (← z -w value.1)
  let salt ← chainM zero [⟨← lit 26,r.a,z,z⟩,home,dwAt 14,holder,dwAt 18]
  let tx ← chainM zero [← hashD salt zero,home,holder]
  next 3 (← muxW redeem one t.b) ⟨1⟩ (post.wires ++ tx.wires ++ [sets,cash])

/-- The rights book separately checks each of these pairs against the
two digests in the salt. Access to its reserved account is mandatory. -/
def cells : SemM U := do
  let count : U := ⟨0⟩
  let p : U := ⟨1⟩
  let tx ← chainM (dwAt 6) [← readD p, ← readD (← addKW p 2#64)]
  let more ← count -w (← lit 1)
  let go ← muxW (← neZeroW more) (← lit 3) (← lit 4)
  callW go more (← addKW p 4#64) ((dwAt 2).wires ++ tx.wires ++ [⟨10⟩,⟨11⟩])

def close : SemM U := do
  let z ← lit 0
  let zero : DW := ⟨z,z,z,z⟩
  let last ← chainM zero [⟨← lit 28,z,z,z⟩,zero,zero,⟨← constW tagPlain,z,z,z⟩]
  sameD (← hashD (dwAt 6) last) (← atD 0)
  finish (dwAt 2) ⟨10⟩ ⟨11⟩ z

/-- Action 6: permissionlessly settle an expired unresolved partition
(including `sets = 0`) to deterministic even failure prices inside a
`MarginPlan` release transaction (non-RIGHTS, zero cash, zero bearer moves). -/
def expireEntry : SemM U := do
  let z ← lit 0
  let zero : DW := ⟨z,z,z,z⟩
  let t ← atD 8
  let a ← atD 12
  requireEqW t.a (← lit 0x50415254495431)
  requireLeW (← lit 2) t.b
  requireLeW t.b (← lit 16)
  requireLtW z t.c
  amountM t.c
  sameD (dwAt 6) (← hashD t (← atD 10))
  requireEqW a.a (← lit 6)
  amountM a.d
  requireLeW t.d (← atD 2).b
  sameD (dwAt 2) (← hashD (← hashD (dwAt 6) ⟨a.d,z,z,z⟩) zero)
  let plan ← MarginPlan.check
  requireLtW a.b plan.b
  let mp ← MarginPlan.marketPtr a.b
  sameD (← MarginPlan.home) (← readD mp)
  next 9 z (← lit 64) ((dwAt 6).wires ++ zero.wires ++ [z])

def expireRow : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let z ← lit 0
  let t ← atD 8
  let price := (← consReadW p.toConsPtr).1
  let j ← addKW i 1#64
  let total ← plus ⟨10⟩ price
  requireLeW total t.c
  checkDiv (← mulW j t.c) t.b total
  let prices ← hashD (dwAt 6) ⟨i,price,z,z⟩
  let go ← muxW (← j <w t.b) (← lit 9) (← lit 10)
  callW go j (← addKW p 1#64) ((dwAt 2).wires ++ prices.wires ++ [total])

def expireClose : SemM U := do
  let z ← lit 0
  let one ← lit 1
  let t ← atD 8
  let a ← atD 12
  requireEqW ⟨10⟩ t.c
  let mp ← MarginPlan.marketPtr a.b
  let expected ← readD (← addKW mp 2#64)
  sameD (dwAt 6) expected
  let post ← hashD (← hashD (dwAt 2) ⟨a.d,one,z,z⟩) (dwAt 6)
  finish post a.d z z

/-- Preserve the complete-set and redemption layouts. Read-only observations,
feed resolutions, and permissionless expired-market settlement touch neither
cash nor bearer cells. -/
def dispatch : SemM U := do
  let z ← lit 0
  let kind := (← atD 12).a
  let readOnly ← eqW kind (← lit 4)
  let publish ← eqW kind (← lit 5)
  let expirePlan ← eqW kind (← lit 6)
  let id ← muxW readOnly (← lit 5) (← muxW publish (← lit 7) (← muxW expirePlan (← lit 8) (← lit 6)))
  callW id z z ((dwAt 2).wires ++ (dwAt 6).wires)

def book := program "partition_rights_v3" [
  region 0 8 "dispatch" dispatch, region 1 22 "row" row, region 2 22 "account" account,
  region 3 10 "cells" cells, region 4 10 "close" close,
  region 5 8 "observe" MarginPlan.observe, region 6 8 "entry" entry,
  region 7 8 "resolve" PartitionFeed.resolve,
  region 8 8 "expire_entry" expireEntry, region 9 9 "expire_row" expireRow,
  region 10 9 "expire_close" expireClose]

end PanZk.Zkvm.GeneralVenueBook.Partition
