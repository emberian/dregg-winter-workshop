-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralVenueBook

/-! Shared transaction for a margin escrow, the settled partitions it
reads, and the accounts that sign their receipts. Every participant
opens the same salt and the same ordered list of touched accounts.
No exits. The fixed storage reservation is the portfolio protocol's
eight markets and two beneficiaries. Only live entries enter the hash. -/

namespace PanZk.Zkvm.GeneralVenueBook.MarginPlan
open SemVmRegionsEmit SemDsl SemVmState SolanaSquared.Book

set_option autoImplicit false

def tag : Nat := 0x4d524752454c3031

def home : SemM DW := do
  let a ← atD 2
  let b ← atD 4
  return ⟨a.c,a.d,b.a,b.b⟩

/-- Header at 18: tag, markets, recipients, nonce. Escrow and post at
20 and 22, then eight pairs (market, prices digest), then two pairs
(account, payment). The next free cell is 64. -/
def check : SemM DW := do
  let z ← lit 0
  let zero : DW := ⟨z,z,z,z⟩
  let a ← atD 18
  requireEqW a.a (← lit tag)
  requireLtW z a.b
  requireLeW a.b (← lit 8)
  requireLtW z a.c
  requireLeW a.c (← lit 2)
  -- With no bearer changes, the last receipt must never be the
  -- reserved account used to authorize a SignedRights transaction.
  let rights ← chainM zero [⟨← lit 28,z,z,z⟩,zero,zero,⟨← constW tagPlain,z,z,z⟩]
  let last ← muxD (← a.c === (← lit 1)) (← atD 56) (← atD 60)
  let x ← orW (← xorW last.a rights.a) (← xorW last.b rights.b)
  let y ← orW (← xorW last.c rights.c) (← xorW last.d rights.d)
  requireW (← neZeroW (← orW x y))
  let escrow ← atD 20
  let mut salt ← chainM zero [a,escrow,← atD 22]
  let mut pairs := #[]
  for i in [0:10] do
    let live ← ltW (← lit (if i < 8 then i else i-8)) (if i < 8 then a.b else a.c)
    let key ← atD (24+4*i)
    let value ← atD (26+4*i)
    salt ← muxD live (← chainM salt [key,value]) salt
    pairs := pairs.push (live,key)
  let mut tx ← chainM zero [← hashD salt zero,escrow]
  for (live,key) in pairs do
    tx ← muxD live (← hashD tx key) tx
  sameD tx (← atD 0)
  return a

def marketPtr (i : U) : SemM U := do addKW (← shlW i 2) 24#64

/-- The pre-state already has the resolution bit and the payout digest.
This entry cannot put a market into that state. -/
def observe : SemM U := do
  let z ← lit 0
  let one ← lit 1
  let a ← atD 12
  requireEqW a.a (← lit 4)
  amountM a.d
  let plan ← check
  requireLtW a.b plan.b
  let p ← marketPtr a.b
  sameD (← home) (← readD p)
  let prices ← readD (← addKW p 2#64)
  let settled ← hashD (← hashD (dwAt 6) ⟨a.d,one,z,z⟩) prices
  sameD (dwAt 2) settled
  finish settled a.d z z

end PanZk.Zkvm.GeneralVenueBook.MarginPlan
