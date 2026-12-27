-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Program
import PanZk.Zkvm.SolanaSquaredBook.Closed
import PanZk.Zkvm.ScoringDealer
import Dsig.Tactics.StdAxioms

/-! Variable-length venue statements. Each specialization has its own descriptor.
The first seven heap cells are the place of the leg in lane 18. The next cell is
reserved. All offsets below count two-word cells. No witness selects a region. -/

namespace PanZk.Zkvm.GeneralVenueBook

open SemVmRegionsEmit SemDsl SemVmState SolanaSquared.Book
open ProofFission.Book (mulW minM restM)

set_option autoImplicit false

abbrev U := W .u64
abbrev Wide := U × U
def lit (n : Nat) : SemM U := constW (w64 n)
def atD (i : Nat) : SemM DW := do readD (← lit i)
def next (id : Nat) (i j : U) (xs : List U) : SemM U := do callW (← lit id) i j xs

def plus (a b : U) : SemM U := do
  let c ← a +w b
  requireLeW a c
  return c

def widen (a : U) : SemM Wide := do return (a, ← lit 0)

def wideAdd (a b : Wide) : SemM Wide := do
  let lo ← a.1 +w b.1
  let c ← muxW (← lo <w a.1) (← lit 1) (← lit 0)
  return (lo, ← plus (← plus a.2 b.2) c)

def wideLt (a b : Wide) : SemM (W .mask) := do
  orW (← a.2 <w b.2) (← andW (← a.2 === b.2) (← a.1 <w b.1))

def wideMux (c : W .mask) (a b : Wide) : SemM Wide := do
  return (← muxW c a.1 b.1, ← muxW c a.2 b.2)

/-- Checked unsigned subtraction of two pairs. -/
def wideSub (a b : Wide) : SemM Wide := do
  requireW (← notW (← wideLt a b))
  let c ← muxW (← a.1 <w b.1) (← lit 1) (← lit 0)
  return (← a.1 -w b.1, ← subW (← a.2 -w b.2) c)

def checkDiv (num : Wide) (den q : U) : SemM Unit := do
  let product ← mulW q den
  let r ← wideSub num product
  requireEqW r.2 (← lit 0)
  requireLtW r.1 den

def shr62 (x : Wide) : SemM U := do
  requireLtW x.2 (← lit (2^62))
  orW (← shrW x.1 62) (← shlW x.2 2)

def finish (post : DW) (first lamports amount : U) : SemM U := do
  smallM lamports
  smallM amount
  let tx ← atD 0
  let place ← atD 2
  let middle ← atD 4
  let last ← consReadW (← lit 6).toConsPtr
  let root ← allocD post
  let mut tail ← lit 0
  for x in ([first, lamports, amount] ++ tx.wires ++ place.wires ++ middle.wires ++ [last.1, last.2]).reverse do
    tail := (← consAllocW x tail).fromConsPtr
  return (← consAllocW root.fromHashPtr tail).fromConsPtr

def region (id carry : Nat) (name : String) (prog : SemM U) :=
  SemM.regionCF id name 1 carry prog

def program (name : String) (srcs : List SemSrc) : SemBook where
  name := name
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := srcs

def abi : StateAbi := ⟨4, 17⟩

namespace Ladder

/-- Heap block 8 is (length, last bin id, old cursor, new cursor).
Each lot from cell 10 takes four cells: owner, then bin and price.
The entire book, including its unused suffix, has one ordered commitment. -/
def entry : SemM U := do
  let t := dwAt 6
  let z ← lit 0
  requireEqW t.a (← lit 0x4c414444455231)
  requireLtW z t.b
  requireLtW z t.c
  let a ← atD 8
  requireLeW a.c a.a
  requireLeW a.d a.a
  requireLtW a.a (← lit (2^60))
  let h ← hashD t ⟨a.a, a.b, z, z⟩
  next 1 z (← lit 10) ((dwAt 2).wires ++ h.wires ++ [z,z,z,t.c])

def scan : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let pre := dwAt 2
  let h := dwAt 6
  let price : U := ⟨10⟩
  let old : U := ⟨11⟩
  let new : U := ⟨12⟩
  let a ← atD 8
  let more ← i <w a.a
  let go ← muxW more (← lit 2) (← lit 3)
  callW go i p (pre.wires ++ h.wires ++ [price,old,new,⟨13⟩])

def tick : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let a ← atD 8
  let owner ← readD p
  let lot ← consReadW (← addKW p 2#64).toConsPtr
  let z ← lit 0
  requireLeW ⟨10⟩ lot.2
  requireLeW lot.1 a.b
  let h ← chainM (dwAt 6) [owner, ⟨lot.1, lot.2, i, z⟩]
  let old ← plus ⟨11⟩ (← muxW (← i <w a.c) lot.2 z)
  let new ← plus ⟨12⟩ (← muxW (← i <w a.d) lot.2 z)
  next 1 (← addKW i 1#64) (← addKW p 4#64) ((dwAt 2).wires ++ h.wires ++ [lot.2,old,new,⟨13⟩])

def close : SemM U := do
  let a ← atD 8
  let old : U := ⟨11⟩
  let new : U := ⟨12⟩
  let z ← lit 0
  let lim ← lit (2^62)
  requireLtW old lim
  requireLtW new lim
  -- The lot size comes from the public terms.
  let size : U := ⟨13⟩
  let base ← mulW (← a.a -w a.c) size
  let after ← mulW (← a.a -w a.d) size
  requireEqW base.2 z
  requireEqW after.2 z
  requireLtW base.1 lim
  requireLtW after.1 lim
  sameD (dwAt 2) (← hashD (dwAt 6) ⟨a.c,old,base.1,z⟩)
  let post ← hashD (dwAt 6) ⟨a.d,new,after.1,z⟩
  finish post a.d (← new -w old) (← after.1 -w base.1)

def book := program "general_ladder_v1" [
  region 0 8 "entry" entry, region 1 12 "scan" scan, region 2 12 "tick" tick, region 3 12 "close" close]

end Ladder

namespace Dealer

/-- The fractional exponent and the integer quotient are advice. Check both
Euclidean divisions before using a bit of either. -/
def exp (b d n fq : U) : SemM U := do
  let one ← lit (2^62)
  let unit ← lit 1
  let z ← lit 0
  let r ← restM n b d unit b
  let num ← wideAdd (← mulW r one) (← widen (← b -w unit))
  checkDiv num b fq
  let mut x := one
  for i in [0:62] do
    let bit ← bit0W (← shrW fq (UInt8.ofNat (61-i)))
    let y ← shr62 (← mulW x (← lit (ScoringDealer.table (i+1))))
    x ← muxW bit y x
  for i in [0:6] do
    let bit ← bit0W (← shrW n (UInt8.ofNat i))
    x ← muxW bit (← shrW x (UInt8.ofNat (2^i))) x
  let clamp ← orW (← z === x) (← leW (← lit 62) n)
  muxW clamp unit x

/-- Normalize a sum in [one,512 * one], take all 62 squarings, then
round the product with b upwards. Splitting off the integral part avoids
truncating the high bits of the logarithm. -/
def cost (b : U) (s : Wide) : SemM U := do
  let z ← lit 0
  let one ← lit (2^62)
  let mut n := z
  let mut x := s.1
  for j in [1:10] do
    let ok ← notW (← wideLt s (← mulW one (← lit (2^j))))
    let v ← orW (← shrW s.1 (UInt8.ofNat j)) (← shlW s.2 (UInt8.ofNat (64-j)))
    x ← muxW ok v x
    n ← muxW ok (← lit j) n
  requireLeW one x
  requireLtW x (← lit (2^63))
  let mut frac := z
  for j in [0:62] do
    let y ← shr62 (← mulW x x)
    let large ← bit0W (← shrW y 63)
    x ← muxW large (← shrW y 1) y
    frac ← orW frac (← muxW large (← lit (2^(61-j))) z)
  let q ← plus frac (← lit ScoringDealer.logSlack)
  let ceil ← wideAdd (← mulW b q) (← widen (← lit (2^62-1)))
  let integer ← mulW b n
  requireEqW integer.2 z
  plus integer.1 (← shr62 ceil)

/-- Cells 8..19 hold the parameters, row count, both cash balances,
signed retired sets, minima, gross dispersion, fee, market, total of the
biased inventory deltas, and dealer number. Cells 20..23 carry the counterparty and its rights digest. Each inventory row
from cell 24 is (old, new, received, delivered). -/
def entry : SemM U := do
  let t ← atD 8
  let a ← atD 10
  let z ← lit 0
  let one ← lit (2^62)
  requireLtW z t.a
  requireLeW t.a one
  requireLeW (← lit 2) t.d
  requireLeW t.d (← lit 64)
  requireLtW z a.a
  requireLeW a.a (← lit 512)
  requireLtW a.b one
  requireLtW a.c one
  smallM a.d
  let tag ← lit 0x4445414c455231
  let number ← atD 18
  let h ← chainM ⟨tag,a.a,number.a,z⟩ [t, ← atD 14]
  let old ← hashD t ⟨a.b,z,z,z⟩
  let new ← hashD t ⟨a.c,z,z,z⟩
  next 1 z (← lit 24) ((dwAt 2).wires ++ (dwAt 6).wires ++ h.wires ++ old.wires ++ new.wires ++
    [z,z,z,z,← lit (2^64-1),z,one,one] ++ [z,z,z,z])

/-- Compute G, R and both inventory commitments in one walk. The biased
sum used to center every delta is checked against the walk at its end. -/
def leg : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let t ← atD 8
  let a ← atD 10
  let sums ← atD 16
  let row ← readD p
  let z ← lit 0
  let bias ← lit (2^62)
  for x in row.wires do requireLtW x bias
  -- Both physical movements and the change in normalized coordinates.
  requireEqW (← row.a +w row.c) (← addW (← row.b +w row.d) a.d)
  let delta ← subW (← bias +w row.b) row.a
  let kd ← mulW t.d delta
  let s := (sums.a,sums.b)
  let lt ← wideLt kd s
  let dev ← wideSub (← wideMux lt s kd) (← wideMux lt kd s)
  let gross ← wideAdd (⟨24⟩,⟨25⟩) dev
  let total ← wideAdd (⟨22⟩,⟨23⟩) (← widen delta)
  let lo ← minM ⟨26⟩ delta
  let hi ← muxW (← ltW ⟨27⟩ delta) delta ⟨27⟩
  let old ← hashD (dwAt 14) ⟨i,row.a,z,z⟩
  let new ← hashD (dwAt 18) ⟨i,row.b,z,z⟩
  let u ← row.c -w row.d
  let place ← atD 2
  let middle ← atD 4
  let home : DW := ⟨place.c,place.d,middle.a,middle.b⟩
  let updated ← chainM (dwAt 30) [home, ⟨i,u,z,z⟩]
  let rights ← muxD (← neZeroW u) updated (dwAt 30)
  let j ← addKW i 1#64
  let go ← muxW (← j <w t.d) (← lit 1) (← lit 2)
  callW go j (← addKW p 2#64) ((dwAt 2).wires ++ (dwAt 6).wires ++ (dwAt 10).wires ++ old.wires ++ new.wires ++
    [total.1,total.2,gross.1,gross.2,lo,hi,← minM ⟨28⟩ row.a,← minM ⟨29⟩ row.b] ++ rights.wires)

def fees : SemM U := do
  let z ← lit 0
  let t ← atD 8
  let advice ← atD 12
  let sums ← atD 16
  requireEqW ⟨22⟩ sums.a
  requireEqW ⟨23⟩ sums.b
  requireEqW ⟨28⟩ z
  requireEqW ⟨29⟩ z
  checkDiv (⟨24⟩,⟨25⟩) t.d advice.c
  let fee ← wideAdd (← mulW advice.c t.b) (← mulW (← subW ⟨27⟩ ⟨26⟩) t.c)
  requireLtW advice.d (← lit (2^62))
  let ceiling ← mulW (← addKW advice.d 1#64) (← lit 10000)
  requireW (← wideLt fee ceiling)
  sameD (dwAt 2) (dwAt 14)
  let post := dwAt 18
  next 3 z ⟨1⟩ ((dwAt 6).wires ++ (dwAt 10).wires ++ post.wires ++
    [z,z,z,z,z,z,z,z,z,z,z,← lit (2^62),← lit (2^62)] ++ (dwAt 30).wires)

/-- Row-major payoff table, one cell per entry followed by two cells
of exponent advice per row. Both books read the very same payout. -/
def cell : SemM U := do
  let j : U := ⟨0⟩
  let p : U := ⟨1⟩
  let t ← atD 8
  let z ← lit 0
  let w := (← consReadW p.toConsPtr).1
  let pos ← addKW (← shlW j 1) 24#64
  let inv ← consReadW pos.toConsPtr
  let mass ← plus ⟨16⟩ w
  let old ← wideAdd (⟨17⟩,⟨18⟩) (← mulW w inv.1)
  let new ← wideAdd (⟨19⟩,⟨20⟩) (← mulW w inv.2)
  let h ← hashD (dwAt 6) ⟨⟨14⟩,j,w,z⟩
  let k ← addKW j 1#64
  let go ← muxW (← k <w t.d) (← lit 3) (← lit 4)
  callW go k (← addKW p 1#64) ((dwAt 2).wires ++ h.wires ++ (dwAt 10).wires ++
    [⟨14⟩,z,mass,old.1,old.2,new.1,new.2,⟨21⟩,⟨22⟩,⟨23⟩,⟨24⟩,⟨25⟩,⟨26⟩] ++ (dwAt 27).wires)

def row : SemM U := do
  let p : U := ⟨1⟩
  let t ← atD 8
  let a ← atD 10
  let advice ← atD 12
  let z ← lit 0
  requireEqW ⟨16⟩ (← lit (2^62))
  let old ← shr62 (⟨17⟩,⟨18⟩)
  let new ← shr62 (⟨19⟩,⟨20⟩)
  requireLeW advice.a old
  requireLeW advice.b new
  let x ← consReadW p.toConsPtr
  let y ← consReadW (← addKW p 1#64).toConsPtr
  let e ← exp t.a (← old -w advice.a) x.1 x.2
  let f ← exp t.a (← new -w advice.b) y.1 y.2
  let s ← wideAdd (⟨21⟩,⟨22⟩) (← widen e)
  let u ← wideAdd (⟨23⟩,⟨24⟩) (← widen f)
  let i ← addKW ⟨14⟩ 1#64
  let go ← muxW (← i <w a.a) (← lit 3) (← lit 5)
  callW go z (← addKW p 2#64) ((dwAt 2).wires ++ (dwAt 6).wires ++ (dwAt 10).wires ++
    [i,z,z,z,z,z,z,s.1,s.2,u.1,u.2,← minM ⟨25⟩ old,← minM ⟨26⟩ new] ++ (dwAt 27).wires)

def close : SemM U := do
  let t ← atD 8
  let a ← atD 10
  let advice ← atD 12
  sameD (dwAt 2) (dwAt 6)
  requireEqW advice.a ⟨25⟩
  requireEqW advice.b ⟨26⟩
  let kb ← cost t.a (⟨21⟩,⟨22⟩)
  let ka ← cost t.a (⟨23⟩,⟨24⟩)
  let before ← plus a.b advice.a
  let after ← plus a.c advice.b
  requireLeW kb before
  requireLeW ka after
  requireLeW (← plus (← before -w kb) advice.d) (← after -w ka)
  let gain ← subW (← a.c -w a.b) a.d
  -- Two owners in the salt, ordered by their first word. Opening the
  -- salt alone would not force a transaction to touch any cells.
  let z ← lit 0
  let zero : DW := ⟨z,z,z,z⟩
  let place ← atD 2
  let middle ← atD 4
  let home : DW := ⟨place.c,place.d,middle.a,middle.b⟩
  let holder ← atD 20
  let theirs ← atD 22
  let number ← atD 18
  let first ← home.a <w holder.a
  let low ← muxD first home holder
  let high ← muxD first holder home
  requireLtW z low.a
  requireLtW low.a high.a
  let salt ← chainM zero [⟨← lit 26,number.b,z,z⟩, low, ← muxD first (dwAt 27) theirs,
    high, ← muxD first theirs (dwAt 27)]
  let tx ← chainM zero [← hashD salt zero, home, holder]
  next 6 z (← lit 24) ((dwAt 10).wires ++ tx.wires ++ home.wires ++ holder.wires ++ [advice.d,gain])

-- The same two blocks as SignedRights.rightVkM, adapted from M2A.
/-- The 17 words of a block into the empty state. -/
private def oneBlockM (l : List (W .u64)) (zero : W .u64) : SemM (List (W .u64)) := permW (l ++ List.replicate 8 zero)

private def rightVkM (home : DW) (kind zero : W .u64) : SemM DW := do
  let c0 ← constW 0x5448474952475244#64
  let c1 ← constW 0x31762f0000000000#64
  let pad ← constW 0x1f#64
  let top ← constW 0x8000000000000000#64
  let a ← spillM 24 40 c1 (home.wires ++ [zero])
  let b ← spillM 40 24 zero [kind, pad]
  let x ← oneBlockM ([c0] ++ a ++ [zero] ++ b ++ List.replicate 7 zero ++ [top]) zero
  let d0 ← constW 0x1c#64
  let d1 ← constW 0x732d616e616c6f73#64
  let d2 ← constW 0x6f2e646572617571#64
  let d3 ← constW 0x726f702d676e6977#64
  let d4 ← constW 0x0000003231762f74#64
  let d5 ← constW 0x0008000000000000#64
  let e ← spillM 32 32 zero (home.wires ++ [zero])
  let f ← spillM 48 16 zero [kind, pad]
  let y ← oneBlockM ([d0, d1, d2, d3, d4] ++ e ++ [zero, d5] ++ f ++ List.replicate 2 zero ++ [top]) zero
  let i ← (headD x).a ||w top
  pure ⟨i, (headD y).b, (headD y).c, (headD y).d⟩

def cellKey (vk owner : DW) (z : U) : SemM DW := do
  let zero : DW := ⟨z,z,z,z⟩
  chainM zero [vk,zero,⟨z,owner.b,owner.c,owner.d⟩,⟨← constW tagPlain,owner.a,z,z⟩]

/-- Reopen the very inventory records that determined the issuer digest.
For each non-zero change require both touched cells in StepRightsBook order.
There are no exits on this two-owner trade. -/
def touched : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let row ← readD p
  let z ← lit 0
  let t ← atD 8
  let home := dwAt 10
  let holder := dwAt 14
  let vk ← rightVkM home i z
  let both ← chainM (dwAt 6) [← cellKey vk holder z, ← cellKey vk home z]
  let tx ← muxD (← eqW row.c row.d) (dwAt 6) both
  let j ← addKW i 1#64
  let go ← muxW (← j <w t.d) (← lit 6) (← lit 7)
  callW go j (← addKW p 2#64) ((dwAt 2).wires ++ tx.wires ++ home.wires ++ holder.wires ++ [⟨18⟩,⟨19⟩])

def settle : SemM U := do
  sameD (dwAt 6) (← atD 0)
  finish (dwAt 2) ⟨18⟩ ⟨19⟩ (← lit 0)

def book := program "general_dealer_v1" [
  region 0 8 "entry" entry, region 1 32 "leg" leg, region 2 32 "fees" fees,
  region 3 29 "cell" cell, region 4 29 "row" row, region 5 29 "close" close,
  region 6 18 "touched" touched, region 7 18 "settle" settle]

end Dealer

namespace Margin

/-- The terms bind the complete augmented system, in column order.
Multipliers are read at a fixed address per row across all columns.
The last column is the right side. The escrow is funded only once. -/
def entry : SemM U := do
  let z ← lit 0
  let a ← atD 8
  requireLtW z a.a
  requireLtW a.a (← lit (2^30))
  requireLtW a.b (← lit (2^30))
  requireLtW a.c (← lit (2^62))
  requireLtW z a.d
  let tag ← lit 0x4641524b415331
  let h ← hashD ⟨tag,z,z,z⟩ a
  sameD (dwAt 2) (← hashD (dwAt 6) ⟨z,z,z,z⟩)
  next 1 z (← addKW a.a 10#64) ((dwAt 6).wires ++ h.wires ++ [z,z,z,z,z])

def facet : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let j : U := ⟨10⟩
  let z ← lit 0
  let a ← atD 8
  let w := (← consReadW (← addKW i 10#64).toConsPtr).1
  let x := (← consReadW p.toConsPtr).1
  let negative ← bit0W (← shrW x 63)
  let mag ← muxW negative (← z -w x) x
  let term ← mulW mag w
  let zero := (z,z)
  let pos ← wideAdd (⟨11⟩,⟨12⟩) (← wideMux negative zero term)
  let neg ← wideAdd (⟨13⟩,⟨14⟩) (← wideMux negative term zero)
  let digest ← hashD (dwAt 6) ⟨j,i,x,z⟩
  let k ← addKW i 1#64
  let go ← muxW (← k <w a.a) (← lit 1) (← lit 2)
  callW go k (← addKW p 1#64) ((dwAt 2).wires ++ digest.wires ++ [j,pos.1,pos.2,neg.1,neg.2])

def column : SemM U := do
  let j : U := ⟨10⟩
  let a ← atD 8
  let rhs ← j === a.b
  let cancelled ← andW (← eqW (⟨11⟩ : U) ⟨13⟩) (← eqW (⟨12⟩ : U) ⟨14⟩)
  let absurd ← wideLt (⟨11⟩,⟨12⟩) (⟨13⟩,⟨14⟩)
  requireW (← muxW rhs absurd cancelled)
  let z ← lit 0
  let go ← muxW rhs (← lit 3) (← lit 1)
  callW go z ⟨1⟩ ((dwAt 2).wires ++ (dwAt 6).wires ++ [← addKW j 1#64,z,z,z,z])

def close : SemM U := do
  let a ← atD 8
  let z ← lit 0
  sameD (dwAt 2) (dwAt 6)
  let post ← hashD (dwAt 2) ⟨a.c,← lit 1,z,z⟩
  finish post a.a a.c z

def book := program "general_margin_v1" [
  region 0 8 "entry" entry, region 1 13 "facet" facet, region 2 13 "column" column,
  region 3 13 "close" close]

end Margin

namespace Bands

/-- Ordered short positions in disjoint bands. The two remaining words
of block 8 salt the commitment. No padding or distinguished fourth band. -/
def entry : SemM U := do
  let a ← atD 8
  let z ← lit 0
  requireLtW z a.a
  requireLtW a.a (← lit (2^62))
  requireLtW a.b (← lit (2^62))
  let tag ← lit 0x42414e445331
  let digest ← hashD ⟨tag,z,z,z⟩ a
  sameD (dwAt 2) (← hashD (dwAt 6) ⟨z,z,z,z⟩)
  next 1 z (← lit 10) ((dwAt 6).wires ++ digest.wires)

def band : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let a ← atD 8
  let z ← lit 0
  let size := (← consReadW p.toConsPtr).1
  requireLeW size a.b
  let digest ← hashD (dwAt 6) ⟨i,size,z,z⟩
  let k ← addKW i 1#64
  let go ← muxW (← k <w a.a) (← lit 1) (← lit 2)
  callW go k (← addKW p 1#64) ((dwAt 2).wires ++ digest.wires)

def close : SemM U := do
  let a ← atD 8
  let z ← lit 0
  sameD (dwAt 2) (dwAt 6)
  let post ← hashD (dwAt 2) ⟨a.b,← lit 1,z,z⟩
  finish post a.a a.b z

def book := program "general_bands_v1" [
  region 0 8 "entry" entry, region 1 8 "band" band, region 2 8 "close" close]

end Bands

namespace Gauge

def satSub (a b : U) : SemM U := do
  muxW (← a <w b) (← lit 0) (← a -w b)

def capped (a b cap : U) : SemM U := do
  let p ← mulW a b
  muxW (← neZeroW p.2) cap (← minM p.1 cap)

def quote (curve : DW) (age : U) : SemM U := do
  capped (← satSub age curve.a) curve.b curve.c

/-- Validate a Q62 increment even when a single share earns over four
units. The numerator and cumulative indices need both limbs. -/
def accrue (cum : Wide) (n depth : U) (q : Wide) : SemM Wide := do
  let num ← mulW n (← lit (2^62))
  let high ← mulW q.2 depth
  requireEqW high.2 (← lit 0)
  requireLeW high.1 num.2
  checkDiv (num.1, ← num.2 -w high.1) depth q.1
  wideAdd cum q

/-- Fixed depth between share changes. The terms pin the epoch, fee
rates and curves. The fee enters the quote reserve less the keeper's
rebate. Relayer and compiler quotes authorize no external payment. -/
def entry : SemM U := do
  let z ← lit 0
  let t ← atD 8
  let budget ← atD 10
  let keeper ← atD 12
  let relay ← atD 14
  let epoch ← atD 16
  let pots ← atD 18
  let cum ← atD 20
  let clocks ← atD 22
  let terms ← chainM ⟨← lit 0x474155474531,z,z,z⟩ [t,budget,keeper,relay]
  sameD terms (dwAt 6)
  sameD (dwAt 2) (← chainM terms [epoch,pots,cum,clocks])
  requireLtW z t.a
  requireLtW z t.b
  requireLtW z t.c
  requireLeW (← plus budget.c budget.d) (← lit 10000)
  requireLeW epoch.b budget.b
  requireLeW clocks.a epoch.d
  requireLeW clocks.b epoch.d
  let advice ← atD 24
  requireLtW z advice.a
  requireLtW advice.a (← lit (2^58))
  next 1 z (← lit 26) (terms.wires ++ epoch.wires ++ pots.wires ++ cum.wires ++ clocks.wires ++ [z])

def step : SemM U := do
  let i : U := ⟨0⟩
  let p : U := ⟨1⟩
  let z ← lit 0
  let a ← readD p
  let rate ← readD (← addKW p 2#64)
  let inc ← readD (← addKW p 4#64)
  let t ← atD 8
  let budget ← atD 10
  let keeper ← atD 12
  let relay ← atD 14
  let old := dwAt 6
  let pots := dwAt 10
  let cum := dwAt 14
  let clocks := dwAt 18
  let slot := a.a
  requireLeW old.d slot
  checkDiv (← widen slot) t.b a.b
  let spent ← muxW (← a.b === old.a) old.b z
  let room ← minM (← budget.b -w spent) (← satSub old.c budget.a)
  checkDiv (← mulW t.d (← satSub t.c t.a)) t.c a.c
  let lp ← capped a.c (← slot -w old.d) room
  let epoch : DW := ⟨a.b,← plus spent lp,← old.c -w lp,slot⟩
  let income ← accrue (cum.c,cum.d) lp t.a (inc.a,inc.b)
  let den ← lit 10000
  checkDiv (← mulW a.d budget.c) den rate.a
  checkDiv (← mulW a.d budget.d) den rate.b
  let cut ← plus rate.a rate.b
  requireLeW cut a.d
  let shares ← a.d -w cut
  let fees ← accrue (cum.a,cum.b) shares t.a (inc.c,inc.d)
  let pot ← plus pots.c rate.b
  let back ← minM (← quote keeper (← slot -w clocks.a)) (← minM pot cut)
  let pots' : DW := ⟨← plus pots.a shares,← plus pots.b lp,← pot -w back,← plus pots.d rate.a⟩
  let cum' : DW := ⟨fees.1,fees.2,income.1,income.2⟩
  -- Reprice the other two dependencies after the epoch and fee updates.
  let news ← minM (← quote relay (← slot -w clocks.b)) (← room -w lp)
  let bounty ← minM keeper.d pots'.d
  requireEqW rate.c news
  requireEqW rate.d bounty
  let last ← muxW (← neZeroW a.d) slot clocks.a
  let clocks' : DW := ⟨last,clocks.b,news,bounty⟩
  let gain ← plus ⟨22⟩ (← a.d -w back)
  let n ← addKW i 1#64
  let go ← muxW (← n <w (← atD 24).a) (← lit 1) (← lit 2)
  callW go n (← addKW p 6#64) ((dwAt 2).wires ++ epoch.wires ++ pots'.wires ++ cum'.wires ++ clocks'.wires ++ [gain])

def close : SemM U := do
  requireEqW (dwAt 6).d (← atD 2).b
  requireLtW ⟨22⟩ (← lit (2^62))
  let post ← chainM (dwAt 2) [dwAt 6,dwAt 10,dwAt 14,dwAt 18]
  finish post ⟨0⟩ ⟨22⟩ (← lit 0)

def book := program "general_gauge_v1" [
  region 0 8 "entry" entry, region 1 21 "gauge" step, region 2 21 "close" close]

end Gauge

open SemVmRegionsEmit.SemReg SemVmRefine SemBookWP

inductive Venue where
  | ladder | dealer | margin | bands | gauge

def Venue.code : Venue → SemBook
  | .ladder => Ladder.book
  | .dealer => Dealer.book
  | .margin => Margin.book
  | .bands => Bands.book
  | .gauge => Gauge.book

def Venue.layout : Venue → StateAbi
  | _ => abi

theorem region_cost (v : Venue) : ∀ src ∈ v.code.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by
  intro src h
  cases v <;> simp only [Venue.code, Ladder.book, Dealer.book, Gauge.book,
    Bands.book, Margin.book, program, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals repeat' first | subst src | (apply Or.elim h <;> clear h <;> intro h)
  all_goals exact ⟨Nat.le_refl 1, by change 1 < 2^64; decide⟩

/-- Soundness at the SemVM boundary, for any number of loop activations.
The linked lanes witness a successful execution of this specialization,
and all the public outputs
come from that same execution's return spine. -/
theorem state_sound (v : Venue) (obl : Bool) (heap : Heap) (sponge : SpongeRel)
    (lanes : List (SemSrc × (Nat → BitVec 64)))
    (sat : ∀ l ∈ lanes, l.1 ∈ v.code.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (calls : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (cells : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(heap (l.2 a)).1, (heap (l.2 a)).2])
    (hashes : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (tables : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (w : Nat → BitVec 64) (on_ : w entryWEn = BitVec.allOnes 64)
    (root : ∃ m ∈ lanes, (stateEntryRecord v.layout obl).map w = (compile m.1).record.map m.2)
    (entry : (stateEntryCircuit v.layout obl).Sat w)
    (ports : ∀ p ∈ stateEntryArenaPorts v.layout obl, (w p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map w = [(heap (w a)).1, (heap (w a)).2])
    (start : w entryWRegion = 0#64) (ok : w entryWStatus = 0#64) :
    BookSem v.code heap sponge
      ⟨0#64, w entryWArg0, w entryWArg1, w entryWFuelIn, w entryWRet0, w entryWFuelOut,
        0#64, entryPreRoots.map w ++ (stateEntryArgs v.layout obl).map w⟩ ∧
    entrySettledRoots.map w = hashRec heap (heap (w entryWRet0)).1 ∧
    ∀ j, j < v.layout.nouts → w (sOut v.layout obl j) = spineWord heap (heap (w entryWRet0)).2 j := by
  have run := stateEntry_sound v.code v.layout obl (region_cost v) heap sponge lanes sat calls cells hashes tables w on_ root
  rw [start, ok] at run
  exact ⟨run, (stateEntry_reads v.layout obl w entry heap ports).2.1 ok⟩

open ScoringDealer in
/-- Translating by any number of sets leaves net-of-reserve value
and the dispersion charge unchanged, also for non-identity matrices. -/
theorem wash (b κ κ' : Nat) (rows : List (List Nat)) (inv : List Nat)
    (delta : List Int) (sets : Nat) (some : 0 < rows.length)
    (unity : ∀ p ∈ rows, inv.length = p.length ∧ p.sum = one) :
    hullLmsrValue b rows (shift inv sets) - sets = hullLmsrValue b rows inv ∧
    dispersionFee κ κ' 10000 (delta.map (· + (sets : Int))) = dispersionFee κ κ' 10000 delta := by
  rw [hullLmsrValue_shift b rows inv sets some unity, dispersionFee_wash_invariant]
  exact ⟨by omega, rfl⟩

/-- A sorted prefix has a unique quote change at any two cursors.
Changes telescope over an arbitrarily long sequence of sweeps. -/
def swept (prices : List Nat) (i : Nat) : List Nat → Int
  | [] => 0
  | j :: js => ((prices.take j).sum : Int) - (prices.take i).sum + swept prices j js

def endpoint (i : Nat) : List Nat → Nat
  | [] => i
  | j :: js => endpoint j js

theorem sweep_sound (prices : List Nat) (i : Nat) (js : List Nat) :
    swept prices i js = ((prices.take (endpoint i js)).sum : Int) - (prices.take i).sum := by
  induction js generalizing i with
  | nil => simp [swept, endpoint]
  | cons j js ih =>
    rw [swept, ih j]
    rw [endpoint]; omega

#assert_std_axioms state_sound wash sweep_sound

#assert_std_axioms Ladder.book Dealer.book Margin.book Bands.book Gauge.book

end PanZk.Zkvm.GeneralVenueBook
