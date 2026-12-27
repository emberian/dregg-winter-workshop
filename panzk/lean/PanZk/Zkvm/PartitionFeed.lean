-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MarginPlan

/-! An on-ledger single-slot feed for binary range partitions.

The feed address must be registered with the anchor program below and
the three reporter addresses must be signing accounts. Publication is
a single transaction of the anchor and two of those accounts at t.
The step checks the signatures on their legs. After t the only possible
move is a read, preserving the commitment. Its right child in record
block 4, word 0, is the value at the end of slot t. The corresponding
rule is Path (Ledger HERE feed 4 [true]) (Whole (word 0)) (at t) Last.
This is a ledger oracle, with no statement about a foreign chain. -/

namespace PanZk.Zkvm.GeneralVenueBook.PartitionFeed
open SemVmRegionsEmit SemDsl SemVmState SolanaSquared.Book

set_option autoImplicit false

def anchorTag : Nat := 0x414e43484f5231
def readTag : Nat := 0x5245534f4c5631
def rangeTag : Nat := 0x52414e47453031

def distinct (x y : DW) : SemM Unit := do
  let l ← orW (← xorW x.a y.a) (← xorW x.b y.b)
  let r ← orW (← xorW x.c y.c) (← xorW x.d y.d)
  requireW (← neZeroW (← orW l r))

def notRights (x : DW) : SemM Unit := do
  let z ← lit 0
  let zero : DW := ⟨z,z,z,z⟩
  distinct x (← chainM zero [⟨← lit 28,z,z,z⟩,zero,zero,⟨← constW tagPlain,z,z,z⟩])

/-- Both proofs must be of this same two-account transaction. The
issuer cannot ask for a different time, authority or observation. -/
def pair (issuer feed terms : DW) (t x number : U) : SemM Unit := do
  let z ← lit 0
  let zero : DW := ⟨z,z,z,z⟩
  notRights feed
  distinct issuer feed
  requireLtW t (← atD 2).b
  let salt ← chainM zero [⟨← lit readTag,t,x,number⟩,issuer,feed,terms]
  sameD (← atD 0) (← chainM zero [← hashD salt zero,issuer,feed])

/-- 8 = mode, time, value, pair index or read number. 10,12,14 are
the named reporters. 16 is the reading issuer for an observation. -/
def anchor : SemM U := do
  let z ← lit 0
  let one ← lit 1
  let zero : DW := ⟨z,z,z,z⟩
  let a ← atD 8
  let f ← MarginPlan.home
  let u ← atD 10
  let v ← atD 12
  let w ← atD 14
  let terms := dwAt 6
  sameD terms (← chainM zero [⟨← lit anchorTag,a.b,z,z⟩,u,v,w])
  sameD f (← hashD ⟨← lit anchorTag,a.b,z,z⟩ terms)
  let post ← hashD terms ⟨a.c,a.b,one,z⟩
  requireLeW a.a one
  withGuard (← a.a === z) (do
    sameD (dwAt 2) zero
    requireEqW (← atD 2).b a.b
    requireLeW a.d (← lit 2)
    distinct u v
    distinct v w
    distinct w u
    let first ← muxD (← a.d === (← lit 2)) v u
    let second ← muxD (← a.d === z) v w
    distinct u f
    distinct v f
    distinct w f
    notRights u
    notRights v
    notRights w
    let salt ← chainM zero [⟨← lit anchorTag,a.b,a.c,a.d⟩,f,terms]
    sameD (← atD 0) (← chainM zero [← hashD salt zero,f,first,second]))
  withGuard (← a.a === one) (do
    sameD (dwAt 2) post
    pair (← atD 16) f terms a.b a.c a.d)
  finish post a.c z z

def book := program "partition_feed_v1" [region 0 8 "anchor" anchor]

/-- 8 = partition terms, 10 = name, 12 = action 5, value, number,
sets. 14 = range tag, time, opens, cut. 16 = anchor address, 18 =
anchor terms, 20 = market digest. The unresolved pre-state contains
no price digest. No price or winner is supplied by the prover. -/
def resolve : SemM U := do
  let z ← lit 0
  let one ← lit 1
  let zero : DW := ⟨z,z,z,z⟩
  let t ← atD 8
  let name ← atD 10
  let a ← atD 12
  let rule ← atD 14
  let feed ← atD 16
  let authority ← atD 18
  let terms := dwAt 6
  requireEqW t.a (← lit 0x50415254495431)
  requireEqW t.b (← lit 2)
  requireLtW z t.c
  amountM t.c
  requireEqW a.a (← lit 5)
  amountM a.d
  requireEqW rule.a (← lit rangeTag)
  sameD feed (← hashD ⟨← lit anchorTag,rule.b,z,z⟩ authority)
  sameD name (← chainM zero [rule,feed,← atD 20])
  sameD terms (← hashD t name)
  sameD (dwAt 2) (← hashD (← hashD terms ⟨a.d,z,z,z⟩) zero)
  let slot := (← atD 2).b
  requireLeW rule.c slot
  requireLtW slot t.d
  pair (← MarginPlan.home) feed authority rule.b a.b a.c
  let low ← muxW (← a.b <w rule.d) t.c z
  let high ← t.c -w low
  let prices ← chainM zero [⟨z,low,z,z⟩,⟨one,high,z,z⟩]
  let post ← hashD (← hashD terms ⟨a.d,one,z,z⟩) prices
  finish post a.d z z

#assert_std_axioms book resolve

end PanZk.Zkvm.GeneralVenueBook.PartitionFeed
