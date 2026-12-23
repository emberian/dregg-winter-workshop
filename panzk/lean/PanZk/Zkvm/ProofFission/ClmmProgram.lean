-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Settle

/-!
# The book of a batch of orders on one concentrated-liquidity pool

One run takes a pool's commitment to another by `n` orders. Region `0` opens the pool: its reserves, its place (square-root price,
liquidity, tick) and its ticks, whose prices region `1` checks to rise and hashes, one lane a tick. A lane of region `2` moves the
price once, to the next tick or to where what is left of the order takes it; region `3` commits to the pool after.

**An order that crosses ticks is several lanes.** Each carries two places: the pool's, and the order's own on its way. The lane
that ends the order either makes the second the pool's, or drops it: an order that is not filled leaves nothing, however many
ticks it had crossed.

**One equation.** With `hi` and `lo` the prices of a move, `L` the liquidity and `x` the amount of the token, a lane compares
`x * hi * lo` with `L * 2^64 * (hi - lo)`, over 256 bits (`moveM`). The difference is below `hi * lo` when `x` is what the move takes
or gives, rounded up or down, and below `L * 2^64 + x * hi` when `lo` is where `x` moves the price, rounded up. The amount of
lamports is `L * (hi - lo) / 2^64`, whose words are the product's upper ones.

The heap is written once, so a tick that region `1` hashed is the tick every lane reads. Cells: the reserves at `0`, the place at `2`,
`(ticks, orders)` at `4`, `(first order, first step)` at `5`, the ticks from `6`. An order: `(how, amount, least, its fee before the
cap)`, `(limit)`; bit `0` of `how` says that tokens are sold and bit `1` that there is a limit. A step: `(price after, token
amount, the fee on what goes out before the cap)`.
-/

namespace PanZk.Zkvm.ProofFission.Clmm

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book

set_option autoImplicit false

/-- The last block of a pool's commitment. -/
def clmmPoolTag : Dg := ⟨0x6c6f6f702d6d6c63#64, 0#64, 0#64, 0#64⟩

/-- The cell of the first tick. -/
def ticksAt : Word := 6#64

/-- The product of two numbers of two words, the second words below `2^32`. -/
def mul2 (zero one : W .u64) (x0 x1 : W .u64) (y : List (W .u64)) : SemM (List (W .u64)) := do
  let p ← mulL zero one x0 y zero
  let q ← mulL zero one x1 y zero
  let r ← addL zero one p (zero :: q.take 2) zero
  pure r.1

/-- What a move of the price from `cur` to `nx` takes and gives, of an order that has `rem` left; `x` is the amount of tokens. -/
def moveM (zero one lim : W .u64) (sell cross : W .mask) (cur nx : List (W .u64)) (liq x rem : W .u64) : SemM (W .u64 × W .u64) := do
  let hi ← muxL sell cur nx
  let lo ← muxL sell nx cur
  let d ← subL zero one hi lo zero
  requireEqW d.2 zero
  -- The two products.
  let lo0 ← muxW sell (nx.getD 0 zero) (cur.getD 0 zero)
  let lo1 ← muxW sell (nx.getD 1 zero) (cur.getD 1 zero)
  let m ← mul2 zero one lo0 lo1 hi
  let xm ← mulL zero one x m zero
  let ld ← mulL zero one liq d.1 zero
  let l0 := ld.getD 0 zero
  let l1 := ld.getD 1 zero
  requireEqW (ld.getD 2 zero) zero
  requireLtW l1 lim
  let y : List (W .u64) := [zero, l0, l1, zero]
  let big ← muxL sell xm y
  let small ← muxL sell y xm
  let e ← subL zero one big small zero
  requireEqW e.2 zero
  -- What the difference is below.
  let rc ← mulL zero one rem (cur.take 2) zero
  let at_ ← addL zero one [zero, liq, zero] rc zero
  let stay ← ~w cross
  let price ← sell &&w stay
  let bound ← muxL price at_.1 m
  let ok ← ltL zero one e.1 (bound ++ [zero])
  requireW ok
  -- Lamports, rounded up and down.
  let some_ ← neZeroW l0
  let up ← muxW some_ one zero
  let above ← l1 +w up
  let din ← muxW sell x above
  let dout ← muxW sell l1 x
  requireLeW din rem
  requireLtW dout lim
  let all ← din === rem
  let ok₁ ← cross ||w all
  requireW ok₁
  let neg ← zero -w l0
  let near ← neg <w liq
  let ok₂ ← sell ||w cross
  let ok₃ ← ok₂ ||w near
  requireW ok₃
  pure (din, dout)

/-- Whether the price `x` is past the owner's limit `l`. -/
def pastM (zero one : W .u64) (sell limited : W .mask) (x0 x1 l0 l1 : W .u64) : SemM (W .mask) := do
  let a ← muxL sell [x0, x1] [l0, l1]
  let b ← muxL sell [l0, l1] [x0, x1]
  let p ← ltL zero one a b
  p &&w limited

/-- Whether a move to `x` can go on, and the place after it: `tk` is the tick at `x`, `up` the one after the place's and `last` the
last. -/
def passM (zero one lim : W .u64) (sell cross : W .mask) (x0 x1 : W .u64) (cur : DW) (net up last : W .u64) : SemM (W .mask × DW) := do
  let down ← neZeroW cur.d
  let top ← up === last
  let notTop ← ~w top
  let can ← muxW sell down notTop
  let ld ← cur.c -w net
  let lu ← cur.c +w net
  let lq ← muxW sell ld lu
  let lq₁ ← neZeroW lq
  let lq₂ ← lq <w lim
  let good₁ ← can &&w lq₁
  let good ← good₁ &&w lq₂
  let stay ← ~w cross
  let goes ← stay ||w good
  let tdown ← cur.d -w one
  let tn ← muxW sell tdown up
  let liq ← muxW cross lq cur.c
  let tick ← muxW cross tn cur.d
  pure (goes, ⟨x0, x1, liq, tick⟩)

/-- The order whose record is at `op`, its limit, whether it sells and whether it has a limit. -/
def orderM (lim op : W .u64) : SemM (DW × (W .u64 × W .u64) × W .mask × W .mask) := do
  let o ← readD op
  let op₁ ← addKW op 2#64
  let l ← consReadW op₁.toConsPtr
  requireLtW o.b lim
  let sell ← bit0W o.a
  let how ← shrW o.a 1
  let limited ← bit0W how
  pure (o, l, sell, limited)

/-- The next tick and the number of the one above the place, where the step at `s` takes the price, and whether that is the tick; it is
short of it otherwise. -/
def aimM (zero one : W .u64) (sell : W .mask) (tick s : W .u64) : SemM (W .u64 × DW × DW × W .mask) := do
  let up ← tick +w one
  let j ← muxW sell tick up
  let j₂ ← shlW j 1
  let tp ← addKW j₂ ticksAt
  let tk ← readD tp
  let x ← readD s
  let high ← constW 0x100000000#64
  requireLtW x.b high
  let e0 ← x.a === tk.a
  let e1 ← x.b === tk.b
  let cross ← e0 &&w e1
  let from_ ← muxL sell [tk.a, tk.b] [x.a, x.b]
  let to_ ← muxL sell [x.a, x.b] [tk.a, tk.b]
  let short ← ltL zero one from_ to_
  let ok ← cross ||w short
  requireW ok
  pure (up, tk, x, cross)

/-- One step of the walk from `cur`, with `rem` left: what it takes and gives, whether the walk goes on or ends well after it, the place
after, and the step's word on the fee. -/
def reachM (zero one lim : W .u64) (sell limited : W .mask) (cur : DW) (l0 l1 last s rem : W .u64) :
    SemM (W .u64 × W .u64 × W .mask × DW × W .u64) := do
  let aim ← aimM zero one sell cur.d s
  let x := aim.2.2.1
  let mv ← moveM zero one lim sell aim.2.2.2 [cur.a, cur.b] [x.a, x.b] cur.c x.c rem
  let ps ← passM zero one lim sell aim.2.2.2 x.a x.b cur aim.2.1.c aim.1 last
  let past ← pastM zero one sell limited x.a x.b l0 l1
  let within ← ~w past
  let live ← within &&w ps.1
  pure (mv.1, mv.2, live, ps.2, x.d)

/-- `2`: one move of the price. Carried: the pool's reserves, its place, the order's place, the terms, the digest of the orders
before, the ticks' digest, what the order put in and is owed so far, what the pool held at first, the orders before, the order's
record and the last tick. -/
def stepProg : SemM (W .u64) := do
  let s ← arg0W
  let n ← arg1W
  let pool : DW := dwAt 2
  let spot : DW := dwAt 6
  let cur : DW := dwAt 10
  let t : DW := dwAt 14
  let acc : DW := dwAt 18
  let root : DW := dwAt 22
  let used ← carryInW 24
  let gross ← carryInW 25
  let s0 ← carryInW 26
  let s1 ← carryInW 27
  let cnt ← carryInW 28
  let op ← carryInW 29
  let last ← carryInW 30
  let zero ← constW 0#64
  let one ← constW 1#64
  let d ← constW den
  let lim ← constW 0x4000000000000000#64
  let w ← orderM lim op
  let o := w.1
  let l := w.2.1
  let sell := w.2.2.1
  let limited := w.2.2.2
  let i ← feeInM d sell t o.b o.d
  let rem ← i.2 -w used
  let mv ← reachM zero one lim sell limited cur l.1 l.2 last s rem
  let used₁ ← used +w mv.1
  let gross₁ ← gross +w mv.2.1
  requireLtW gross₁ lim
  let rz ← mv.1 === rem
  let live := mv.2.2.1
  let dead ← ~w live
  let fin ← rz &&w live
  let done ← rz ||w dead
  -- The end of the order.
  let r ← settleM zero d lim sell fin pool t i.1 i.2 o.c gross₁ mv.2.2.2.2
  let new := mv.2.2.2.1
  let spot' ← muxD r.2.2 new spot
  let cur' ← muxD done spot' new
  let used' ← muxW done zero used₁
  let gross' ← muxW done zero gross₁
  let acc' ← slipM done limited acc ⟨o.a, o.b, o.c, r.2.1⟩ ⟨l.1, l.2, zero, zero⟩
  let k ← muxW done one zero
  let cnt' ← cnt +w k
  let n' ← n -w k
  let op₂ ← addKW op 4#64
  let op' ← muxW done op₂ op
  -- An order on its way is never the last lane's.
  let onWay ← ~w done
  let left ← neZeroW n'
  let more ← onWay ||w left
  let r₁ ← withGuard more (do
    let two ← constW 2#64
    let s' ← addKW s 2#64
    callNextW two s' n' (r.1.wires ++ spot'.wires ++ cur'.wires ++ t.wires ++ acc'.wires ++ root.wires ++
      [used', gross', s0, s1, cnt', op', last]))
  let ends ← ~w more
  let r₂ ← withGuard ends (do
    let three ← constW 3#64
    callW three zero zero (r.1.wires ++ spot'.wires ++ acc'.wires ++ root.wires ++ [s0, s1, cnt']))
  muxW more r₁ r₂

/-- `3`: the pool's commitment, and the outputs. -/
def endProg : SemM (W .u64) := do
  let pool : DW := dwAt 2
  let spot : DW := dwAt 6
  let acc : DW := dwAt 10
  let root : DW := dwAt 14
  let s0 ← carryInW 16
  let s1 ← carryInW 17
  let cnt ← carryInW 18
  let zero ← constW 0#64
  let tag ← constW clmmPoolTag.a
  let h₁ ← hashD pool spot
  let h₂ ← hashD h₁ root
  let r ← hashD h₂ ⟨tag, zero, zero, zero⟩
  let post ← allocD r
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
  let ret ← consAllocW post.fromHashPtr c0.fromConsPtr
  pure ret.fromConsPtr

/-- `1`: `n` ticks from `p`, whose prices rise from the one carried; it returns their digest, on from the one carried. -/
def tickProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let p0 ← carryInW 0
  let p1 ← carryInW 1
  let acc : DW := dwAt 4
  let zero ← constW 0#64
  let one ← constW 1#64
  let high ← constW 0x100000000#64
  let t ← readD p
  requireW (← neZeroW n)
  requireLtW t.b high
  let up ← ltL zero one [p0, p1] [t.a, t.b]
  requireW up
  let h ← hashD acc t
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← withGuard more (do
    let p' ← addKW p 2#64
    callNextW one p' n' ([t.a, t.b] ++ h.wires))
  let ends ← ~w more
  let e ← withGuard ends (allocD h)
  muxW more r e.fromHashPtr

/-- The place is between two of the `m` ticks, with liquidity. -/
def placeM (zero one lim : W .u64) (spot : DW) (m : W .u64) : SemM Unit := do
  let high ← constW 0x100000000#64
  requireLtW spot.b high
  let some_ ← neZeroW spot.c
  requireW some_
  requireLtW spot.c lim
  requireLtW m lim
  requireLtW spot.d lim
  let up ← spot.d +w one
  requireLtW up m
  let at₁ ← shlW spot.d 1
  let at₂ ← addKW at₁ ticksAt
  let lo ← readD at₂
  let at₃ ← addKW at₂ 2#64
  let hi ← readD at₃
  let below ← ltL zero one [spot.a, spot.b] [lo.a, lo.b]
  let ok₁ ← ~w below
  requireW ok₁
  let above ← ltL zero one [hi.a, hi.b] [spot.a, spot.b]
  let ok₂ ← ~w above
  requireW ok₂

/-- `0`: opens the pool under the commitment carried first; the terms are carried after it. -/
def entryProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let t : DW := dwAt 6
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let four ← constW 4#64
  let five ← constW 5#64
  let first ← constW ticksAt
  let d ← constW den
  let lim ← constW 0x4000000000000000#64
  let pool ← readD zero
  let spot ← readD two
  let m ← consReadW four.toConsPtr
  let ptr ← consReadW five.toConsPtr
  let s ← balancesM d lim pool t
  placeM zero one lim spot m.1
  -- The commitment.
  let q ← callW one first m.1 [zero, zero, zero, zero, zero, zero]
  let root ← readD q
  let tag ← constW clmmPoolTag.a
  let h₁ ← hashD pool spot
  let h₂ ← hashD h₁ root
  let r ← hashD h₂ ⟨tag, zero, zero, zero⟩
  sameD r pre
  let last ← m.1 -w one
  callW two ptr.2 m.2 (pool.wires ++ spot.wires ++ spot.wires ++ t.wires ++ [zero, zero, zero, zero] ++ root.wires ++
    [zero, zero, s.1, s.2, zero, ptr.1, last])

def entrySrc : SemSrc := SemM.regionC 0 "clmm_entry" 1 8 entryProg
def tickSrc : SemSrc := SemM.regionC 1 "clmm_tick" 1 6 tickProg
def stepSrc : SemSrc := SemM.regionC 2 "clmm_step" 1 31 stepProg
def endSrc : SemSrc := SemM.regionC 3 "clmm_end" 1 19 endProg

/-- **The book of a batch of orders on one concentrated-liquidity pool.** -/
def clmmFissionBook : SemBook where
  name := "clmm_fission_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [entrySrc, tickSrc, stepSrc, endSrc]

/-- The terms; the count, two gains and a digest. -/
def clmmAbi : StateAbi := ⟨4, 7⟩

def clmmStateBook : ByteArray := encodeStateBook clmmFissionBook clmmAbi

end PanZk.Zkvm.ProofFission.Clmm
