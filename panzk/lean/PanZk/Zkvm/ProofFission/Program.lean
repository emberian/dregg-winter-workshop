-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Program

/-!
# The book of a batch of orders on one constant-product pool

One run takes a pool's commitment to another by `n` orders, one lane of region `1` an order. The lane quotes the order against
the reserves the lane before it left, and either fills it or leaves the pool as it was; it calls the next lane with what it
leaves. The pool's commitment is opened by region `0` and made again by region `2`, once a batch.

The quotient of a division is advice, and the lane checks the division it is of (`restM`): the two products are the
multiplier's, over 128 bits, and the remainder is below the divisor. `Regions.lean` proves that what a lane leaves is
`ProofFission.fill`, `Sound.lean` what an accepted proof says.

The four argument words are the pool's terms (`Terms`), so one book is every pool's. The seven outputs are the number of
orders, what the pool gained in lamports and in its token, and the digest of the orders with what each was paid.
-/

namespace PanZk.Zkvm.ProofFission.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- The product of two words: its low word and its high word. -/
def mulW (a b : W .u64) : SemM (W .u64 × W .u64) := do
  let lo ← emitW .u64 (.mul a.id b.id)
  pure (lo, ⟨lo.id + 1⟩)

/-- `c * d - a * b`, which it requires to be neither negative nor `bound` or more. -/
def restM (a b c d bound : W .u64) : SemM (W .u64) := do
  let x ← mulW a b
  let y ← mulW c d
  let r ← y.1 -w x.1
  requireLtW r bound
  let carry ← y.1 <w x.1
  let zero ← constW 0#64
  let one ← constW 1#64
  let k ← muxW carry one zero
  let hi ← x.2 +w k
  requireEqW hi y.2
  pure r

/-- `min a b`. -/
def minM (a b : W .u64) : SemM (W .u64) := do
  let l ← a <w b
  muxW l a b

/-- Rates are parts of this many. -/
def den : Word := 10000#64

/-- The second block of a pool's commitment. -/
def poolTag : Dg := ⟨0x6c6f6f702d6d7063#64, 0#64, 0#64, 0#64⟩

/-- `1`: one order. Carried: the reserves of lamports and of the token, the fees and the token's transfer fees the pool keeps
apart; the terms; the digest of the orders before; what the pool held in all when the batch began; the orders before. At
`p`: `(direction, amount, least it takes, the fee on what comes in before its cap)`, `(quote, the fee on it before its cap, _, _)`. -/
def laneProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let pool : DW := dwAt 2
  let t : DW := dwAt 6
  let acc : DW := dwAt 10
  let s0 ← carryInW 12
  let s1 ← carryInW 13
  let cnt ← carryInW 14
  let zero ← constW 0#64
  let one ← constW 1#64
  let d ← constW den
  let lim ← constW 0x4000000000000000#64
  let o ← readD p
  let p₁ ← addKW p 2#64
  let q ← readD p₁
  requireLtW o.b lim
  let sell ← bit0W o.a
  -- What comes in, and what goes out.
  let a ← muxW sell pool.b pool.a
  let ea ← muxW sell pool.d pool.c
  let b ← muxW sell pool.a pool.b
  let eb ← muxW sell pool.c pool.d
  let ri ← muxW sell t.c t.a
  let ci ← muxW sell t.d t.b
  let ro ← muxW sell t.a t.c
  let co ← muxW sell t.b t.d
  -- The fee on what comes in; the quote; the fee on what goes out.
  let _ ← restM o.b ri o.d d d
  let i ← minM o.d ci
  let net ← o.b -w i
  let a₁ ← a +w net
  let _ ← restM q.a a₁ b net a₁
  let _ ← restM q.a ro q.b d d
  let f ← minM q.b co
  let out ← q.a -w f
  -- Whether it is filled.
  let ea₁ ← ea +w i
  let all ← a₁ +w ea₁
  let fits ← all <w lim
  let enough ← o.c <=w out
  let some_ ← neZeroW out
  let ok₁ ← fits &&w enough
  let ok ← ok₁ &&w some_
  let b₁ ← b -w q.a
  let eb₁ ← eb +w f
  let a' ← muxW ok a₁ a
  let ea' ← muxW ok ea₁ ea
  let b' ← muxW ok b₁ b
  let eb' ← muxW ok eb₁ eb
  let paid ← muxW ok out zero
  let x ← muxW sell b' a'
  let y ← muxW sell a' b'
  let fx ← muxW sell eb' ea'
  let fy ← muxW sell ea' eb'
  let acc' ← hashD acc ⟨o.a, o.b, o.c, paid⟩
  let cnt' ← cnt +w one
  let n' ← n -w one
  let carry := [x, y, fx, fy] ++ acc'.wires ++ [s0, s1, cnt']
  let more ← neZeroW n'
  let r ← withGuard more (do
    let p' ← addKW p 4#64
    callNextW one p' n' ([x, y, fx, fy] ++ t.wires ++ acc'.wires ++ [s0, s1, cnt']))
  let last ← ~w more
  let e ← withGuard last (do
    let two ← constW 2#64
    callW two zero zero carry)
  muxW more r e

/-- `2`: the pool's commitment, and the outputs. -/
def endProg : SemM (W .u64) := do
  let pool : DW := dwAt 2
  let acc : DW := dwAt 6
  let s0 ← carryInW 8
  let s1 ← carryInW 9
  let cnt ← carryInW 10
  let zero ← constW 0#64
  let tag ← constW poolTag.a
  let r ← hashD pool ⟨tag, zero, zero, zero⟩
  let root ← allocD r
  let h0 ← pool.a +w pool.c
  let h1 ← pool.b +w pool.d
  let d0 ← h0 -w s0
  let d1 ← h1 -w s1
  let c6 ← consAllocW acc.d zero
  let c5 ← consAllocW acc.c c6.fromConsPtr
  let c4 ← consAllocW acc.b c5.fromConsPtr
  let c3 ← consAllocW acc.a c4.fromConsPtr
  let c2 ← consAllocW d1 c3.fromConsPtr
  let c1 ← consAllocW d0 c2.fromConsPtr
  let c0 ← consAllocW cnt c1.fromConsPtr
  let ret ← consAllocW root.fromHashPtr c0.fromConsPtr
  pure ret.fromConsPtr

/-- `0`: opens the pool at cell `0` under the commitment carried first; the terms are carried after it. The first word of cell
`2` is how many orders there are, and they begin at cell `4`. -/
def entryProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let t : DW := dwAt 6
  let zero ← constW 0#64
  let one ← constW 1#64
  let d ← constW den
  let lim ← constW 0x4000000000000000#64
  let pool ← readD zero
  let two ← constW 2#64
  let (n, _) ← consReadW two.toConsPtr
  let tag ← constW poolTag.a
  let r ← hashD pool ⟨tag, zero, zero, zero⟩
  sameD r pre
  requireLeW t.a d
  requireLeW t.c d
  requireLtW pool.a lim
  requireLtW pool.b lim
  requireLtW pool.c lim
  requireLtW pool.d lim
  let s0 ← pool.a +w pool.c
  let s1 ← pool.b +w pool.d
  requireLtW s0 lim
  requireLtW s1 lim
  let p ← constW 4#64
  callW one p n (pool.wires ++ t.wires ++ [zero, zero, zero, zero, s0, s1, zero])

def entrySrc : SemSrc := SemM.regionC 0 "cpmm_entry" 1 8 entryProg
def laneSrc : SemSrc := SemM.regionC 1 "cpmm_order" 1 15 laneProg
def endSrc : SemSrc := SemM.regionC 2 "cpmm_end" 1 11 endProg

/-- **The book of a batch of orders on one pool.** -/
def cpmmFissionBook : SemBook where
  name := "cpmm_fission_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [entrySrc, laneSrc, endSrc]

/-- The terms; the count, two gains and a digest. -/
def cpmmAbi : StateAbi := ⟨4, 7⟩

def cpmmStateBook : ByteArray := encodeStateBook cpmmFissionBook cpmmAbi

end PanZk.Zkvm.ProofFission.Book
