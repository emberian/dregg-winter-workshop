-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Settle
import PanZk.Zkvm.ProofFission.Orderbook

/-!
# The book of a batch of operations on one order book

One run takes a book of eight slots from its commitment to another by the makers' and takers' operations in the order they are given.
Region `0` opens it, `2` is a maker's operation, `3` a lane of a taker's, `1` commits to the book after. A lane says itself which region
comes next.

**The best quote is computed, not named.** Every taker's lane goes through all eight slots (`scanM`), and there is no advice to be wrong
about: a slot is passed over only for one with a better price, or the same price and an earlier place. A comparison of prices is of
words with the taker's side added to every bit, so that the least is the best for both sides.

**One division.** For a quote of `q` at `p` and `rem` left, a lane checks one quotient (`fillM`): what the taker is owed when it sells;
what the whole quote costs when that is no more than `rem`; or what `rem` buys when it is less than the quote.

**A taker's order that meets several quotes is several lanes**, each with the slots as the book has them and as the order would leave
them. The lane that ends the order makes the second the first, or drops them. What changes of a slot in trade is its quantity and what its
maker is owed, so a lane carries only those twice.

The heap: the reserves at cell `0`, `(next place, _)` at `2`, eight slots of four cells from `4`, `(first operation, first step)` at `36`,
`(first region, _)` at `37`. An operation: a taker's `(how, amount, least, its fee before the cap)`, `(limit, _)`; a maker's `(how, price,
quantity, slot)`, `(maker, _)`. Bit `0` of `how` is the side, bit `1` says that the digest has a second block, bit `2` that a maker acts.
A step: `(quotient, the fee on what goes out before its cap, whether the quote is used up, next region)`; a maker's: `(what the old bid
holds, what the new one needs, _, next region)`.
-/

namespace PanZk.Zkvm.ProofFission.Lob

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book

set_option autoImplicit false

/-- In the second block of a book's commitment. -/
def lobPoolTag : Word := 0x6b6f6f622d626f6c#64

/-- Slots of a book. -/
def slotCount : Nat := 8

/-! ## Slots as wires -/

structure SW where
  maker : W .u64
  price : W .u64
  qty : W .u64
  /-- Twice the place, and `1` for an ask. -/
  key : W .u64
  owed : W .u64

def SW.wires (s : SW) : List (W .u64) := [s.maker, s.price, s.qty, s.key, s.owed]
/-- What trade changes. -/
def SW.moving (s : SW) : List (W .u64) := [s.qty, s.owed]

/-- What passes from lane to lane: the reserves, the terms, the digest of the operations before, what the book held at first, the
operations before, the next place, what the order put in and is owed so far, the slots, and the slots as the order would leave them. -/
structure CW where
  res : DW
  t : DW
  acc : DW
  s0 : W .u64
  s1 : W .u64
  cnt : W .u64
  next : W .u64
  used : W .u64
  gross : W .u64
  slots : List SW
  work : List SW

def CW.wires (c : CW) : List (W .u64) :=
  c.res.wires ++ c.t.wires ++ c.acc.wires ++ [c.s0, c.s1, c.cnt, c.next, c.used, c.gross] ++ c.slots.flatMap SW.wires ++
    c.work.flatMap SW.moving

def ncarry : Nat := 74

def slotW (i : Nat) : SW := ⟨⟨20 + 5 * i⟩, ⟨21 + 5 * i⟩, ⟨22 + 5 * i⟩, ⟨23 + 5 * i⟩, ⟨24 + 5 * i⟩⟩
def workW (i : Nat) : SW := { slotW i with qty := ⟨60 + 2 * i⟩, owed := ⟨61 + 2 * i⟩ }

/-- A region's own. -/
def cw : CW where
  res := dwAt 2
  t := dwAt 6
  acc := dwAt 10
  s0 := ⟨14⟩
  s1 := ⟨15⟩
  cnt := ⟨16⟩
  next := ⟨17⟩
  used := ⟨18⟩
  gross := ⟨19⟩
  slots := (List.range slotCount).map slotW
  work := (List.range slotCount).map workW

/-- The next lane, of region `k`, which is not the first: its step at `s`, its operation at `op`. -/
def goM (k s op : W .u64) (c : CW) : SemM (W .u64) := do
  let ok ← neZeroW k
  requireW ok
  callW k s op c.wires

/-! ## Going through the slots -/

/-- The best quote so far. -/
structure Acc where
  found : W .mask
  rank : W .u64
  key : W .u64
  qty : W .u64
  owed : W .u64
  idx : W .u64

/-- The best quote of the side a taker meets, on from the slot number `k`. -/
def scanM (sell : W .mask) : List SW → Nat → Acc → SemM Acc
  | [], _, a => pure a
  | s :: l, k, a => do
    let live ← neZeroW s.qty
    let ask ← bit0W s.key
    let opp ← ask ^w sell
    let meets ← live &&w opp
    let rank ← s.price ^w (⟨sell.id⟩ : W .u64)
    let lt ← rank <w a.rank
    let same ← rank === a.rank
    let early ← s.key <w a.key
    let tie ← same &&w early
    let better ← lt ||w tie
    let none_ ← ~w a.found
    let take₁ ← none_ ||w better
    let take ← meets &&w take₁
    let found ← a.found ||w take
    let rank' ← muxW take rank a.rank
    let key' ← muxW take s.key a.key
    let qty' ← muxW take s.qty a.qty
    let owed' ← muxW take s.owed a.owed
    let i ← constW (w64 k)
    let idx' ← muxW take i a.idx
    scanM sell l (k + 1) ⟨found, rank', key', qty', owed', idx'⟩

/-- The slot `idx` with another quantity and debt, if `on`. -/
def setM (on : W .mask) (idx qty owed : W .u64) : List SW → Nat → SemM (List SW)
  | [], _ => pure []
  | s :: l, k => do
    let i ← constW (w64 k)
    let e ← idx === i
    let hit ← e &&w on
    let q ← muxW hit qty s.qty
    let o ← muxW hit owed s.owed
    let r ← setM on idx qty owed l (k + 1)
    pure ({ s with qty := q, owed := o } :: r)

/-- The quantities and debts of `xs` or of `ys`, two states of the same slots. -/
def muxS (c : W .mask) : List SW → List SW → SemM (List SW)
  | x :: xs, y :: ys => do
    let q ← muxW c x.qty y.qty
    let o ← muxW c x.owed y.owed
    let r ← muxS c xs ys
    pure ({ y with qty := q, owed := o } :: r)
  | _, _ => pure []

/-- The slot number `idx`, and whether there is one. -/
def pickM (idx : W .u64) : List SW → Nat → W .mask → SW → SemM (W .mask × SW)
  | [], _, found, a => pure (found, a)
  | s :: l, k, found, a => do
    let i ← constW (w64 k)
    let hit ← idx === i
    let found' ← found ||w hit
    let m ← muxW hit s.maker a.maker
    let p ← muxW hit s.price a.price
    let q ← muxW hit s.qty a.qty
    let ky ← muxW hit s.key a.key
    let o ← muxW hit s.owed a.owed
    pickM idx l (k + 1) found' ⟨m, p, q, ky, o⟩

/-- Another slot in the place `idx`, if `on`. -/
def putM (on : W .mask) (idx : W .u64) (new : SW) : List SW → Nat → SemM (List SW)
  | [], _ => pure []
  | s :: l, k => do
    let i ← constW (w64 k)
    let e ← idx === i
    let hit ← e &&w on
    let m ← muxW hit new.maker s.maker
    let p ← muxW hit new.price s.price
    let q ← muxW hit new.qty s.qty
    let ky ← muxW hit new.key s.key
    let o ← muxW hit new.owed s.owed
    let r ← putM on idx new l (k + 1)
    pure (⟨m, p, q, ky, o⟩ :: r)

/-- Whether no slot but `idx` crosses a quote at `price`. -/
def clearM (ask : W .mask) (price idx : W .u64) : List SW → Nat → W .mask → SemM (W .mask)
  | [], _, ok => pure ok
  | s :: l, k, ok => do
    let live ← neZeroW s.qty
    let side ← bit0W s.key
    let opp ← side ^w ask
    let x ← muxW ask s.price price
    let y ← muxW ask price s.price
    let apart ← x <w y
    let meet ← ~w apart
    let c₁ ← live &&w opp
    let c ← c₁ &&w meet
    let i ← constW (w64 k)
    let own ← idx === i
    let nc ← ~w c
    let fine ← own ||w nc
    let ok' ← ok &&w fine
    clearM ask price idx l (k + 1) ok'

/-! ## A taker's lane -/

/-- What a taker with `rem` left gives for a quote of `q` at `p` and gets from it, and what is left of the quote. `x` is the quotient,
and `f` says that a buyer takes the whole quote. -/
def fillM (sell f : W .mask) (p q rem x : W .u64) : SemM (W .u64 × W .u64 × W .u64) := do
  let s ← constW (w64 scale)
  let le ← q <=w rem
  let least ← muxW le q rem
  let qx ← muxW f q x
  let a ← muxW sell x qx
  let b ← muxW sell s p
  let xr ← muxW f x rem
  let c ← muxW sell least xr
  let d ← muxW sell p s
  let bp ← muxW f s p
  let bound ← muxW sell s bp
  let _ ← restM a b c d bound
  let i₁ ← x <=w rem
  let i₂ ← x <w q
  let i ← muxW f i₁ i₂
  let ok ← sell ||w i
  requireW ok
  let gone ← muxW sell c a
  let left ← q -w gone
  pure (c, a, left)

/-- One step of a taker's walk over the slots `work`: what it gives and gets, whether the walk goes on or ends well after it, and the
slots after. -/
def meetM (zero lim : W .u64) (sell limited f : W .mask) (limit rem x : W .u64) (work : List SW) :
    SemM (W .u64 × W .u64 × W .mask × List SW) := do
  let none_ ← falseW
  let b ← scanM sell work 0 ⟨none_, ⟨sell.id⟩, zero, zero, zero, zero⟩
  let p ← b.rank ^w (⟨sell.id⟩ : W .u64)
  let r ← fillM sell f p b.qty rem x
  let owed ← b.owed +w r.1
  let fits ← owed <w lim
  let u ← muxW sell p limit
  let v ← muxW sell limit p
  let lt ← u <w v
  let past ← lt &&w limited
  let within ← ~w past
  let l₁ ← b.found &&w within
  let live ← l₁ &&w fits
  let w ← setM b.found b.idx r.2.2 owed work 0
  pure (r.1, r.2.1, live, w)

/-- The operation at `op`. -/
def readOpM (op : W .u64) : SemM (DW × W .u64) := do
  let o ← readD op
  let op₁ ← addKW op 2#64
  let m ← consReadW op₁.toConsPtr
  pure (o, m.1)

/-- `3`: a quote that a taker's order meets. -/
def takeProg : SemM (W .u64) := do
  let s ← arg0W
  let op ← arg1W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let d ← constW den
  let lim ← constW 0x4000000000000000#64
  let w ← readOpM op
  let o := w.1
  requireLtW o.b lim
  let sell ← bit0W o.a
  let a₁ ← shrW o.a 1
  let limited ← bit0W a₁
  let a₂ ← shrW o.a 2
  let maker ← bit0W a₂
  let taker ← ~w maker
  requireW taker
  let limit ← muxW limited w.2 zero
  let i ← feeInM d sell c.t o.b o.d
  let rem ← i.2 -w c.used
  let st ← readD s
  let f ← bit0W st.c
  let mv ← meetM zero lim sell limited f limit rem st.a c.work
  requireLtW mv.2.1 lim
  let used₁ ← c.used +w mv.1
  let gross₁ ← c.gross +w mv.2.1
  requireLtW gross₁ lim
  let rz ← mv.1 === rem
  let live := mv.2.2.1
  let dead ← ~w live
  let fin ← rz &&w live
  let done ← rz ||w dead
  let r ← settleM zero d lim sell fin c.res c.t i.1 i.2 o.c gross₁ st.b
  let slots' ← muxS r.2.2 mv.2.2.2 c.slots
  let work' ← muxS done slots' mv.2.2.2
  let used' ← muxW done zero used₁
  let gross' ← muxW done zero gross₁
  let acc' ← slipM done limited c.acc ⟨o.a, o.b, o.c, r.2.1⟩ ⟨limit, zero, zero, zero⟩
  let k ← muxW done one zero
  let cnt' ← c.cnt +w k
  let op₂ ← addKW op 4#64
  let op' ← muxW done op₂ op
  let s' ← addKW s 2#64
  goM st.d s' op' ⟨r.1, c.t, acc', c.s0, c.s1, cnt', c.next, used', gross', slots', work'⟩

/-! ## A maker's lane -/

/-- What a slot holds in lamports and in tokens; `x` is what its quantity costs, if it is a bid. -/
def holdsM (zero : W .u64) (ask : W .mask) (price qty owed x : W .u64) : SemM (W .u64 × W .u64) := do
  let s ← constW (w64 scale)
  let q ← muxW ask zero qty
  let _ ← restM q price x s s
  let a ← muxW ask owed x
  let b ← muxW ask qty owed
  pure (a, b)

/-- One balance of the book when a slot's `old` goes out of it and `new` comes in, and whether both can be: `apart` is held beside it. -/
def turnM (lim have_ apart old new : W .u64) : SemM (W .u64 × W .mask) := do
  let g ← have_ +w new
  let h ← g +w apart
  let fits ← h <w lim
  let covers ← old <=w g
  let left ← g -w old
  let ok ← fits &&w covers
  pure (left, ok)

/-- Whether a slot is free or `maker`'s, and whether it is an ask. -/
def ownM (old : SW) (maker : W .u64) : SemM (W .mask × W .mask) := do
  let ask ← bit0W old.key
  let q0 ← isZeroW old.qty
  let o0 ← isZeroW old.owed
  let free ← q0 &&w o0
  let mine ← old.maker === maker
  let own ← free ||w mine
  pure (own, ask)

/-- The slot a maker asks for: whether it is an ask, and whether it is of nothing. -/
def newM (zero one : W .u64) (ask : W .mask) (maker price qty next : W .u64) : SemM (SW × W .mask × W .mask × W .mask) := do
  let gone ← isZeroW qty
  let stays ← ~w gone
  let newAsk ← ask &&w stays
  let twice ← next +w next
  let side ← muxW ask one zero
  let ky ← twice +w side
  let key ← muxW gone zero ky
  let maker' ← muxW gone zero maker
  let price' ← muxW gone zero price
  pure (⟨maker', price', qty, key, zero⟩, newAsk, gone, stays)

/-- Whether a quote is of nothing, or has a price at which it crosses no other slot. -/
def goodM (ask gone : W .mask) (price idx : W .u64) (slots : List SW) : SemM (W .mask) := do
  let priced ← neZeroW price
  let all ← trueW
  let clear ← clearM ask price idx slots 0 all
  let good₁ ← priced &&w clear
  gone ||w good₁

/-- What a maker's operation leaves of the balances and of the next place, and what its maker gains; as before and nothing, unless all of
`oks` hold and there is a next place. -/
def leaveM (zero one lim : W .u64) (ok₀ own good : W .mask) (x y : W .u64 × W .mask) (stays : W .mask) (a b next : W .u64)
    (out inn : W .u64 × W .u64) : SemM (W .mask × (W .u64 × W .u64) × W .u64 × (W .u64 × W .u64)) := do
  let next₁ ← next +w one
  let room ← next₁ <w lim
  let ok₁ ← ok₀ &&w own
  let ok₂ ← ok₁ &&w good
  let ok₃ ← ok₂ &&w x.2
  let ok₄ ← ok₃ &&w y.2
  let ok ← ok₄ &&w room
  let a' ← muxW ok x.1 a
  let b' ← muxW ok y.1 b
  let posted ← ok &&w stays
  let next' ← muxW posted next₁ next
  let g₀ ← out.1 -w inn.1
  let g₁ ← out.2 -w inn.2
  let gq ← muxW ok g₀ zero
  let gb ← muxW ok g₁ zero
  pure (ok, (a', b'), next', (gq, gb))

/-- `2`: a maker's operation. -/
def makeProg : SemM (W .u64) := do
  let s ← arg0W
  let op ← arg1W
  let c := cw
  let zero ← constW 0#64
  let one ← constW 1#64
  let lim ← constW 0x4000000000000000#64
  let w ← readOpM op
  let o := w.1
  let ask ← bit0W o.a
  let a₁ ← shrW o.a 1
  let two ← bit0W a₁
  requireW two
  let a₂ ← shrW o.a 2
  let quotes ← bit0W a₂
  requireW quotes
  requireLtW o.b lim
  requireLtW o.c lim
  let st ← readD s
  let none_ ← falseW
  let old ← pickM o.d c.slots 0 none_ ⟨zero, zero, zero, zero, zero⟩
  let own ← ownM old.2 w.2
  let new ← newM zero one ask w.2 o.b o.c c.next
  let good ← goodM ask new.2.2.1 o.b o.d c.slots
  requireLtW st.a lim
  requireLtW st.b lim
  let out ← holdsM zero own.2 old.2.price old.2.qty old.2.owed st.a
  let inn ← holdsM zero new.2.1 new.1.price o.c zero st.b
  let x ← turnM lim c.res.a c.res.c out.1 inn.1
  let y ← turnM lim c.res.b c.res.d out.2 inn.2
  let r ← leaveM zero one lim old.1 own.1 good x y new.2.2.2 c.res.a c.res.b c.next out inn
  let slots' ← putM r.1 o.d new.1 c.slots 0
  let h₁ ← hashD c.acc o
  let acc' ← hashD h₁ ⟨w.2, r.2.2.2.1, r.2.2.2.2, zero⟩
  let cnt' ← c.cnt +w one
  let op' ← addKW op 4#64
  let s' ← addKW s 2#64
  goM st.d s' op' ⟨⟨r.2.1.1, r.2.1.2, c.res.c, c.res.d⟩, c.t, acc', c.s0, c.s1, cnt', r.2.2.1, zero, zero, slots', slots'⟩

/-! ## The ends -/

/-- The blocks of a book in its commitment. -/
def blocksW (zero tag : W .u64) (res : DW) (next : W .u64) (slots : List SW) : List DW :=
  res :: ⟨next, zero, zero, tag⟩ :: slots.flatMap fun s => [⟨s.maker, s.price, s.qty, s.key⟩, ⟨s.owed, zero, zero, zero⟩]

/-- `1`: the book's commitment, and the outputs. -/
def endProg : SemM (W .u64) := do
  let c := cw
  let zero ← constW 0#64
  let tag ← constW lobPoolTag
  let r ← chainM ⟨zero, zero, zero, zero⟩ (blocksW zero tag c.res c.next c.slots)
  let post ← allocD r
  let h0 ← c.res.a +w c.res.c
  let h1 ← c.res.b +w c.res.d
  let d0 ← h0 -w c.s0
  let d1 ← h1 -w c.s1
  let c6 ← consAllocW c.acc.d zero
  let c5 ← consAllocW c.acc.c c6.fromConsPtr
  let c4 ← consAllocW c.acc.b c5.fromConsPtr
  let c3 ← consAllocW c.acc.a c4.fromConsPtr
  let c2 ← consAllocW d1 c3.fromConsPtr
  let c1 ← consAllocW d0 c2.fromConsPtr
  let c0 ← consAllocW c.cnt c1.fromConsPtr
  let ret ← consAllocW post.fromHashPtr c0.fromConsPtr
  pure ret.fromConsPtr

/-- `n` slots from cell `p`, whose words are amounts. -/
def slotsM (lim : W .u64) : Nat → W .u64 → SemM (List SW)
  | 0, _ => pure []
  | n + 1, p => do
    let a ← readD p
    let p₁ ← addKW p 2#64
    let o ← consReadW p₁.toConsPtr
    requireLtW a.b lim
    requireLtW a.c lim
    let half ← shrW a.d 1
    requireLtW half lim
    requireLtW o.1 lim
    let p₂ ← addKW p 4#64
    let r ← slotsM lim n p₂
    pure (⟨a.a, a.b, a.c, a.d, o.1⟩ :: r)

/-- `0`: opens the book under the commitment carried first; the terms are carried after it. -/
def entryProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let t : DW := dwAt 6
  let zero ← constW 0#64
  let d ← constW den
  let lim ← constW 0x4000000000000000#64
  let tag ← constW lobPoolTag
  let res ← readD zero
  let two ← constW 2#64
  let nx ← consReadW two.toConsPtr
  requireLtW nx.1 lim
  let four ← constW 4#64
  let slots ← slotsM lim slotCount four
  let s ← balancesM d lim res t
  let r ← chainM ⟨zero, zero, zero, zero⟩ (blocksW zero tag res nx.1 slots)
  sameD r pre
  let at₁ ← constW 36#64
  let ptr ← consReadW at₁.toConsPtr
  let at₂ ← constW 37#64
  let first ← consReadW at₂.toConsPtr
  goM first.1 ptr.2 ptr.1 ⟨res, t, ⟨zero, zero, zero, zero⟩, s.1, s.2, zero, nx.1, zero, zero, slots, slots⟩

def entrySrc : SemSrc := SemM.regionC 0 "lob_entry" 1 8 entryProg
def endSrc : SemSrc := SemM.regionC 1 "lob_end" 1 ncarry endProg
def makeSrc : SemSrc := SemM.regionC 2 "lob_make" 1 ncarry makeProg
def takeSrc : SemSrc := SemM.regionC 3 "lob_take" 1 ncarry takeProg

/-- **The book of a batch of operations on one order book.** -/
def lobFissionBook : SemBook where
  name := "lob_fission_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [entrySrc, endSrc, makeSrc, takeSrc]

/-- The terms; the count, two gains and a digest. -/
def lobAbi : StateAbi := ⟨4, 7⟩

def lobStateBook : ByteArray := encodeStateBook lobFissionBook lobAbi

end PanZk.Zkvm.ProofFission.Lob
