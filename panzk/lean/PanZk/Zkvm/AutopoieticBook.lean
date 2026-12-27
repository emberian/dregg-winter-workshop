-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralVenueBook

/-! Two-asset ladder venue. A single bound account holds the trading reserves,
the two LP pots, the kernel and keeper budgets, and the endowment. The reward
can be either asset. A dealer sleeve with additional assets needs another key.

After the place: cells 8..17 are terms, 18..27 and 28..37 are the old and new
vaults (reserves, epoch, pots, Q62 indices, depth and last batch). 38 is the
unchanged kernel, principal and feed heads. 40 and 42 commit the ordered lists
of cohorts. 44 is the action, 46..53 the division witnesses and cohort,
54..59 the counterparty and cells (or a plain payment salt). 60 and 62 are the two balance sheets.
The price walk and, on a share change, the cohort walk begin at 64. -/

namespace PanZk.Zkvm.GeneralVenueBook.Autopoietic

open SemVmRegionsEmit SemDsl SemVmState SolanaSquared.Book
open ProofFission.Book (mulW minM)
open Gauge (satSub capped quote accrue)

set_option autoImplicit false
set_option maxRecDepth 12000

def minus (x y : U) : SemM U := do
  requireLeW y x
  x -w y

def product (x y : U) : SemM U := do
  let p ← mulW x y
  requireEqW p.2 (← lit 0)
  return p.1

def balance (at_ : Nat) (totals : DW) : SemM Unit := do
  let t ← atD 8
  let v ← atD at_
  let e ← atD (at_+2)
  let p ← atD (at_+4)
  let z ← lit 0
  let native ← t.c === z
  let rewards ← plus e.c p.b
  let quote ← plus (← plus v.d p.a) (← plus p.c p.d)
  let base ← product v.c t.b
  let cash ← plus quote (← muxW native rewards z)
  let tokens ← plus base (← muxW native z rewards)
  amountM cash
  amountM tokens
  sameD totals ⟨cash,tokens,z,z⟩

def commit (terms : DW) (base cohorts total : Nat) : SemM DW := do
  chainM terms [← atD base, ← atD (base+2), ← atD (base+4), ← atD (base+6),
    ← atD (base+8), ← atD 38, ← atD cohorts, ← atD total]

/-- Only a successful audit can return. Gains are computed from the two
committed balance sheets, including rebates, endowment and rounding dust. -/
def entry : SemM U := do
  let terms := dwAt 6
  let z ← lit 0
  let _ ← next 1 z z terms.wires
  sameD (dwAt 2) (← commit terms 18 40 60)
  let post ← commit terms 28 42 62
  let old ← atD 60
  let now ← atD 62
  finish post (← atD 36).a (← now.a -w old.a) (← now.b -w old.b)

/-- Action 0 ticks, 1 endows, 2 trades, 3 issues, 4 redeems. -/
def audit : SemM U := do
  let z ← lit 0
  let t ← atD 8
  let cfg ← atD 10
  let budget ← atD 12
  let keeper ← atD 14
  let a ← atD 44
  requireLeW a.a (← lit 4)
  requireLtW z t.a
  requireLtW z t.b
  requireW (← orW (← t.c === z) (← t.c === t.a))
  requireLtW z t.d
  requireLeW t.d (← lit 512)
  requireLtW z cfg.a
  requireLtW z cfg.b
  requireLtW z cfg.c
  requireLeW (← plus budget.c budget.d) (← lit 10000)
  requireLeW keeper.d (← lit 10000)
  balance 18 (← atD 60)
  balance 28 (← atD 62)
  let v ← atD 18
  let w ← atD 28
  let d ← atD 26
  let f ← atD 36
  amountM d.a
  amountM f.a
  requireLeW v.a t.d
  requireLeW w.a t.d
  let h ← chainM ⟨← lit 0x4155544f4c5031,z,z,z⟩ [t,cfg,budget,keeper,← atD 16]
  next 2 z (← lit 64) ((dwAt 2).wires ++ h.wires ++ [z,z,z])

/-- Quote the two positions against exactly the same price prefix. -/
def price : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let z ← lit 0
  let t ← atD 8
  let x := (← readD p).a
  requireLtW z x
  requireLeW ⟨10⟩ x
  let h ← hashD (dwAt 6) ⟨i,x,z,z⟩
  let value := fun (k : Nat) (acc : U) => do
    let v ← atD k
    let info ← atD (k+8)
    let n ← muxW (← i <w v.a) info.a (← muxW (← i === v.a) v.b z)
    plus acc (← product n x)
  let old ← value 18 ⟨11⟩
  let now ← value 28 ⟨12⟩
  let j ← addKW i 1#64
  let go ← muxW (← j <w t.d) (← lit 2) (← lit 3)
  callW go j (← addKW p 2#64) ((dwAt 2).wires ++ h.wires ++ [x,old,now])

def owed (v : DW) (depth bins cost : U) : SemM U := do
  let z ← lit 0
  let partialOk ← andW (← v.b <w depth) (← v.a <w bins)
  requireW (← orW (← v.b === z) partialOk)
  let unsold ← minus (← product (← bins -w v.a) depth) v.b
  requireLeW unsold v.c
  requireLeW cost v.d
  return unsold

/-- A sweep preserves both reserve surpluses. For the dispersion vector
[paid,0], gross dispersion and strand span are both |paid|. -/
def reserves : SemM U := do
  sameD (dwAt 2) (dwAt 6)
  let old : U := ⟨11⟩
  let now : U := ⟨12⟩
  let t ← atD 8
  let v ← atD 18
  let w ← atD 28
  let d ← atD 26
  let f ← atD 36
  let a ← atD 44
  let z ← lit 0
  let before ← owed v d.a t.d old
  let after ← owed w f.a t.d now
  let trade ← a.a === (← lit 2)
  let share ← (← lit 2) <w a.a
  let change ← muxW (← old <w now) (← now -w old) (← old -w now)
  let floor := (← atD 46).d
  withGuard trade (do
    requireLtW z d.a
    requireLtW z change
    requireEqW (← v.c -w before) (← w.c -w after)
    requireEqW (← v.d -w old) (← w.d -w now)
    checkDiv (← mulW change (← atD 14).d) (← lit 10000) floor)
  withGuard (← notW (← orW trade share)) (sameD v w)
  withGuard (← notW share) (do
    requireEqW d.a f.a
    sameD (← atD 40) (← atD 42)
    -- A marked program must never be usable as a silent issuer in a
    -- rights transaction. A plain fill always ends in the venue itself.
    let place ← atD 2
    let middle ← atD 4
    let home : DW := ⟨place.c,place.d,middle.a,middle.b⟩
    let zero : DW := ⟨z,z,z,z⟩
    let tx ← chainM zero [← hashD (← atD 56) zero, ← atD 54, home]
    sameD tx (← atD 0))
  let fee ← muxW trade (← plus floor (← lit 1)) z
  let _ ← next 4 fee z []
  let go ← muxW share (← lit 5) (← lit 7)
  callW go ⟨1⟩ z [after,now]

/-- Patronage up to this slot belongs to the *old* shares. A zero depth
cannot consume endowment, and no fee advice can authorize a payout. -/
def update : SemM U := do
  let fee : U := ⟨0⟩
  let z ← lit 0
  let cfg ← atD 10
  let budget ← atD 12
  let keeper ← atD 14
  let e ← atD 20
  let pots ← atD 22
  let cum ← atD 24
  let d ← atD 26
  let g ← atD 30
  let q ← atD 32
  let f ← atD 36
  let a ← atD 44
  let div ← atD 46
  let inc ← atD 48
  let slot := (← atD 2).b
  requireLeW d.b e.d
  requireLeW e.d slot
  requireEqW g.d slot
  checkDiv (← widen slot) cfg.b g.a
  requireLeW e.b budget.b
  let spent ← muxW (← e.a === g.a) e.b z
  let room ← minM (← budget.b -w spent) (← satSub e.c budget.a)
  checkDiv (← mulW cfg.d (← satSub cfg.c d.a)) cfg.c div.a
  let live ← neZeroW d.a
  let depth ← muxW live d.a (← lit 1)
  let lp ← muxW live (← capped div.a (← slot -w e.d) room) z
  let extra ← muxW (← a.a === (← lit 1)) a.c z
  requireEqW g.b (← plus spent lp)
  requireEqW g.c (← plus (← e.c -w lp) extra)
  let den ← lit 10000
  checkDiv (← mulW fee budget.c) den div.b
  checkDiv (← mulW fee budget.d) den div.c
  let cut ← plus div.b div.c
  let shares ← minus fee cut
  let pot ← plus pots.c div.c
  let rebate ← minM (← quote keeper (← slot -w d.b)) (← minM pot cut)
  requireEqW q.c (← pot -w rebate)
  requireEqW q.d (← plus pots.d div.b)
  requireEqW f.b (← muxW (← neZeroW fee) slot d.b)
  requireEqW f.c d.c
  requireEqW f.d d.d
  let fees ← accrue (cum.a,cum.b) shares depth (inc.a,inc.b)
  let income ← accrue (cum.c,cum.d) lp depth (inc.c,inc.d)
  sameD (← atD 34) ⟨fees.1,fees.2,income.1,income.2⟩
  withGuard (← a.a <w (← lit 3)) (do
    requireEqW q.a (← plus pots.a shares)
    requireEqW q.b (← plus pots.b lp))
  withGuard (← leW (← lit 3) a.a) (requireEqW (← atD 52).d lp)
  return z

/-- Product with a Q62 difference, rounding against the party moving
shares. No high bits of the product can disappear. -/
def earned (cum start : Wide) (n : U) (up : W .mask) : SemM U := do
  let delta ← wideSub cum start
  let high ← product delta.2 n
  let p ← wideAdd (← mulW delta.1 n) (← lit 0, high)
  let round ← muxW up (← lit (2^62-1)) (← lit 0)
  shr62 (← wideAdd p (← widen round))

def adjust (up : W .mask) (x n : U) : SemM U := do
  let y ← muxW up (← x +w n) (← x -w n)
  requireW (← muxW up (← leW x y) (← leW n x))
  return y

def ratio (up : W .mask) (old new n depth : U) : SemM Unit := do
  let amt ← muxW up (← new -w old) (← old -w new)
  requireEqW new (← adjust up old amt)
  let round ← muxW up (← depth -w (← lit 1)) (← lit 0)
  checkDiv (← wideAdd (← mulW old n) (← widen round)) depth amt

def rights (a : DW) (up : W .mask) : SemM Unit := do
  let z ← lit 0
  let zero : DW := ⟨z,z,z,z⟩
  let place ← atD 2
  let middle ← atD 4
  let home : DW := ⟨place.c,place.d,middle.a,middle.b⟩
  let holder ← atD 54
  let kind ← plus a.b (← lit (2^62))
  let our ← muxW up (← z -w a.c) a.c
  let theirs ← z -w our
  let issuer ← chainM zero [home,⟨kind,our,z,z⟩]
  let owner ← chainM zero [home,⟨kind,theirs,z,z⟩]
  let salt ← chainM zero [⟨← lit 26,a.d,z,z⟩,home,issuer,holder,owner]
  let last ← chainM zero [⟨← lit 28,z,z,z⟩,zero,zero,⟨← constW tagPlain,z,z,z⟩]
  let tx ← chainM zero [← hashD salt zero,home,holder,← atD 56,← atD 58,last]
  sameD tx (← atD 0)

def shares : SemM U := do
  let p : U := ⟨0⟩
  let z ← lit 0
  let a ← atD 44
  let up ← a.a === (← lit 3)
  let v ← atD 18
  let w ← atD 28
  let d ← atD 26
  let f ← atD 36
  let qty ← atD 52
  let epoch := (← atD 30).a
  amountM a.b
  amountM a.c
  requireLtW z a.c
  withGuard up (do
    requireLeW (← atD 10).a a.c
    requireEqW a.b epoch)
  withGuard (← notW up) (requireLtW a.b epoch)
  requireEqW f.a (← adjust up d.a a.c)
  requireEqW qty.b (← adjust up qty.a a.c)
  let live ← neZeroW d.a
  withGuard live (do
    requireEqW v.a w.a
    checkDiv (← mulW v.b f.a) d.a w.b
    ratio up v.c w.c a.c d.a
    ratio up v.d w.d a.c d.a)
  withGuard (← notW live) (do
    requireW up
    requireEqW w.b z
    requireEqW w.c (← plus v.c ⟨2⟩)
    requireEqW w.d (← plus v.d ⟨3⟩))
  let cum ← atD 34
  let start ← atD 50
  withGuard (← qty.a === z) (sameD start cum)
  let fees ← earned (cum.a,cum.b) (start.a,start.b) a.c up
  let income ← earned (cum.c,cum.d) (start.c,start.d) a.c up
  let pots ← atD 22
  let q ← atD 32
  requireEqW q.a (← adjust up pots.a fees)
  requireEqW q.b (← adjust up (← plus pots.b qty.d) income)
  rights a up
  requireLtW z qty.c
  requireLeW qty.c (← lit 1024)
  let zero : DW := ⟨z,z,z,z⟩
  next 6 z p (zero.wires ++ zero.wires ++ [z,z,z])

/-- Walk the union of cohorts. Only the named epoch can be inserted,
resized or deleted. Empty rows are omitted from their respective roots. -/
def cohort : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let z ← lit 0
  let one ← lit 1
  let a ← atD 44
  let qty ← atD 52
  let c ← readD p
  let start ← readD (← addKW p 2#64)
  requireW (← orW (← i === z) (← (⟨10⟩ : U) <w c.a))
  let hit ← c.a === a.b
  withGuard hit (do
    requireEqW c.b qty.a
    sameD start (← atD 50))
  withGuard (← notW hit) (requireLtW z c.b)
  let n ← muxW hit qty.b c.b
  let old ← muxD (← neZeroW c.b) (← chainM (dwAt 2) [⟨c.a,c.b,z,z⟩,start]) (dwAt 2)
  let now ← muxD (← neZeroW n) (← chainM (dwAt 6) [⟨c.a,n,z,z⟩,start]) (dwAt 6)
  let seen ← muxW hit one ⟨11⟩
  let depth ← plus ⟨12⟩ c.b
  let j ← plus i one
  let more ← j <w qty.c
  withGuard (← notW more) (do
    requireEqW seen one
    requireEqW depth (← atD 26).a
    sameD old (← atD 40)
    sameD now (← atD 42))
  let go ← muxW more (← lit 6) (← lit 8)
  callW go j (← addKW p 4#64) (old.wires ++ now.wires ++ [c.a,seen,depth])

def stop : SemM U := lit 0

def book := program "autopoietic_ladder_v1" [
  region 0 8 "entry" entry, region 1 4 "audit" audit, region 2 11 "price" price,
  region 3 11 "reserves" reserves, region 4 0 "update" update, region 5 2 "shares" shares,
  region 6 11 "cohort" cohort, region 7 2 "done" stop, region 8 11 "complete" stop]

#assert_std_axioms book

end PanZk.Zkvm.GeneralVenueBook.Autopoietic
