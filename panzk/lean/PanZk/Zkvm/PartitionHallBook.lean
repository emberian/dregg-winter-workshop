-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralVenueBook
import PanZk.Zkvm.MarginPlan

/-! A single binary partition batch. Each order covers the first leg,
the second, or both. The hall holds the issuer's bearer rights. An offer
deposits the sold legs and a bid deposits cash at the limit. Clear checks
the single-tier Walrasian conditions with zero venue sets and no disposal.
The seller's allocation is the quantity retained. Take returns the settled
claim, or the original deposit if the batch missed its deadline.

Cells 8,10,12 describe the batch, issuer and lot. Cells 14,16 and 18,20
hold the old and new headers and order-list roots. Action 22 is kind,
index, price 0 and price 1. 24,26,28 are the participant, order and
credit. 30 through 37 hold the changed cells for SignedRights. Rows
start at 38 and contain participant, order, credit and proposed fill.
On append, 38 and 40 open the old row hash and both physical totals. -/

namespace PanZk.Zkvm.GeneralVenueBook.Hall
open SemVmRegionsEmit SemDsl SemVmState SolanaSquared.Book
open ProofFission.Book (mulW)

set_option autoImplicit false
set_option maxRecDepth 12000

def product (x y : U) : SemM U := do
  let v ← mulW x y
  requireEqW v.2 (← lit 0)
  return v.1

def sub (x y : U) : SemM U := do
  requireLeW y x
  x -w y

def entry : SemM U := do
  let z ← lit 0
  let _ ← next 1 z z (dwAt 6).wires
  let old ← atD 14
  let now ← atD 18
  sameD (dwAt 2) (← chainM (dwAt 6) [old, ← atD 16])
  let post ← chainM (dwAt 6) [now, ← atD 20]
  finish post now.b (← now.c -w old.c) z

/-- Headers are cleared flag, number of live orders and cash held.
The last participant of a rights transaction must be the reserved
account. A plain transaction never ends with that address. -/
def dispatch : SemM U := do
  let z ← lit 0
  let one ← lit 1
  let t ← atD 8
  let cfg ← atD 12
  let old ← atD 14
  let now ← atD 18
  let a ← atD 22
  let slot := (← atD 2).b
  requireEqW t.a (← lit 0x48414c4c3031)
  requireLtW z t.b
  requireLtW t.c t.d
  requireLtW z cfg.a
  requireLtW z cfg.b
  requireLeW cfg.b (← lit 64)
  amountM (← product t.b cfg.a)
  let zero : DW := ⟨z,z,z,z⟩
  sameD (dwAt 2) (← chainM zero [t,← atD 10,cfg])
  requireLeW old.a one
  requireEqW old.d z
  requireEqW now.d z
  requireLeW old.b cfg.b
  requireLeW now.b cfg.b
  amountM old.c
  amountM now.c
  requireLeW a.a (← lit 3)
  let adding ← a.a <w (← lit 2)
  let clear ← a.a === (← lit 2)
  let take ← a.a === (← lit 3)
  withGuard adding (do
    requireLtW slot t.c
    requireEqW old.a z
    requireEqW now.b (← plus old.b one))
  withGuard clear (do
    requireLtW z old.b
    requireEqW old.a z
    requireLeW t.c slot
    requireLtW slot t.d
    requireEqW old.b now.b
    requireEqW old.c now.c
    requireEqW (← plus a.c a.d) (← product t.b cfg.a))
  withGuard take (do
    requireLtW a.b old.b
    requireW (← orW (← old.a === one) (← leW t.d slot))
    requireEqW old.b (← plus now.b one))
  requireEqW now.a (← muxW clear one old.a)
  let go ← muxW adding (← lit 2) (← lit 3)
  callW go z (← lit 38) (zero.wires ++ zero.wires ++ [z,z,z,z,z,z])

def deposit : SemM U := do
  let z ← lit 0
  let o ← atD 26
  let a ← atD 22
  let lot := (← atD 12).a
  requireEqW o.a a.a
  requireLtW z o.b
  requireLeW o.b (← lit 3)
  requireLtW z o.c
  amountM o.c
  amountM o.d
  let sell ← neZeroW o.a
  let units ← product o.c lot
  amountM units
  let cash ← product o.c (← muxW sell z o.d)
  requireW (← orW sell (← neZeroW cash))
  let n ← muxW sell units z
  let x ← muxW (← o.b === (← lit 2)) z n
  let y ← muxW (← o.b === (← lit 1)) z n
  let credit ← atD 28
  sameD credit ⟨cash,x,y,z⟩
  requireEqW (← atD 18).c (← plus (← atD 14).c cash)
  let rows ← atD 38
  let totals ← atD 40
  requireEqW totals.c z
  requireEqW totals.d z
  sameD (← atD 16) (← hashD rows totals)
  let u ← plus totals.a x
  let v ← plus totals.b y
  amountM u
  amountM v
  sameD (← atD 20) (← chainM rows [← atD 24,o,credit,⟨u,v,z,z⟩])
  next 4 z z []

/-- Verify each order's demand at the two common prices. The newly
owed cash and both quantities are computed here. Equality of the
three column totals proves that the hall needs no outside assets. -/
def scan : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let z ← lit 0
  let who ← readD p
  let o ← readD (← addKW p 2#64)
  let c ← readD (← addKW p 4#64)
  let a ← atD 22
  let old ← chainM (dwAt 2) [who,o,c]
  let clear ← a.a === (← lit 2)
  let drop ← andW (← notW clear) (← i === a.b)
  withGuard drop (do
    sameD who (← atD 24)
    sameD o (← atD 26)
    sameD c (← atD 28)
    requireEqW (← atD 14).c (← plus (← atD 18).c c.a))
  let left ← notW (← o.b === (← lit 2))
  let right ← notW (← o.b === (← lit 1))
  let price ← plus (← muxW left a.c z) (← muxW right a.d z)
  let fill ← muxW clear (← readD (← addKW p 6#64)).a z
  requireLeW fill o.c
  withGuard clear (do
    requireW (← orW (← leW o.d price) (← fill === o.c))
    requireW (← orW (← leW price o.d) (← fill === z)))
  let sell ← neZeroW o.a
  let traded ← muxW sell (← o.c -w fill) fill
  let value ← product (← muxW clear price z) traded
  let refund ← sub c.a (← muxW sell z value)
  let cash ← plus refund (← muxW sell value z)
  amountM cash
  let units ← product (← atD 12).a fill
  let out ← muxD clear ⟨cash, ← muxW left units z, ← muxW right units z, z⟩ c
  let now ← muxD drop (dwAt 6) (← chainM (dwAt 6) [who,o,out])
  let m ← plus ⟨10⟩ c.a
  let x ← plus ⟨11⟩ c.b
  let y ← plus ⟨12⟩ c.c
  let r ← plus ⟨13⟩ out.a
  let u ← plus ⟨14⟩ out.b
  let v ← plus ⟨15⟩ out.c
  let j ← plus i (← lit 1)
  let more ← j <w (← atD 14).b
  withGuard (← notW more) (do
    amountM x
    amountM y
    sameD (← hashD old ⟨x,y,z,z⟩) (← atD 16)
    let paid ← atD 28
    let xx ← sub x (← muxW clear z paid.b)
    let yy ← sub y (← muxW clear z paid.c)
    sameD (← hashD now ⟨xx,yy,z,z⟩) (← atD 20)
    requireEqW m (← atD 14).c
    requireEqW m r
    requireEqW x u
    requireEqW y v)
  let go ← muxW more (← lit 3) (← lit 5)
  callW go j (← addKW p 8#64) (old.wires ++ now.wires ++ [m,x,y,r,u,v])

def scanned : SemM U := do
  let z ← lit 0
  next 4 z z []

/-- For a rights delivery the two owners' digests name the same
issuer and ordered subset of legs. SignedRights checks the cells.
An offer's limit is the signed number. The quantities are in the
signed digests. A take goes in the opposite direction. -/
def pay : SemM U := do
  let z ← lit 0
  let zero : DW := ⟨z,z,z,z⟩
  let home ← MarginPlan.home
  let who ← atD 24
  let o ← atD 26
  let a ← atD 22
  let c ← atD 28
  let issuer ← atD 10
  let clear ← a.a === (← lit 2)
  let take ← a.a === (← lit 3)
  let rights ← andW (← notW clear) (← neZeroW (← orW c.b c.c))
  let last ← chainM zero [⟨← lit 28,z,z,z⟩,zero,zero,⟨← constW tagPlain,z,z,z⟩]
  withGuard (← notW rights) (do
    let x ← orW (← xorW who.a last.a) (← xorW who.b last.b)
    let y ← orW (← xorW who.c last.c) (← xorW who.d last.d)
    requireW (← neZeroW (← orW x y))
    let salt ← chainM zero [⟨← lit 0x48414c4c504159,a.a,a.b,z⟩,home,who,o,a,← atD 20]
    sameD (← atD 0) (← chainM zero [← hashD salt zero,home,who]))
  withGuard rights (do
    let mut our := zero
    let mut their := zero
    for i in [0:2] do
      let n := if i == 0 then c.b else c.c
      let amount ← muxW take (← z -w n) n
      let leg ← lit i
      let yes ← neZeroW n
      our ← muxD yes (← chainM our [issuer,⟨leg,amount,z,z⟩]) our
      their ← muxD yes (← chainM their [issuer,⟨leg,← z -w amount,z,z⟩]) their
    let number ← muxW take (← (← lit (2^63)) +w a.b) o.d
    let salt ← chainM zero [⟨← lit 26,number,z,z⟩,home,our,who,their]
    let tx ← chainM zero [← hashD salt zero,home,who,← atD 30,← atD 32]
    let both ← andW (← neZeroW c.b) (← neZeroW c.c)
    let tx ← muxD both (← chainM tx [← atD 34,← atD 36]) tx
    sameD (← atD 0) (← hashD tx last))
  return z

def book := program "partition_hall_binary_v1" [
  region 0 8 "entry" entry, region 1 4 "dispatch" dispatch,
  region 2 14 "deposit" deposit, region 3 14 "scan" scan,
  region 4 0 "pay" pay, region 5 14 "scanned" scanned]

#assert_std_axioms book

end PanZk.Zkvm.GeneralVenueBook.Hall
