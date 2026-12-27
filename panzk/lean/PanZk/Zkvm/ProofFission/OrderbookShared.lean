-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookBound

/-!
# One shared order book

The tree indexes storage, independently of priority. Each fork authenticates both
children's top of book. Its two minima are (ask price, time) and (complement
of bid price, time). A spent order loses priority immediately. Its payment and
the original posting nonce remain in the parallel receipts tree until claimed.

The first three slots of the ordinary Lob program are a temporary projection.
The wrapper authenticates the projection in execution order, against the root
*after* each previous fill. Makers use just slot zero, with the stable order
number (one plus sequence) in the maker word. Neither signing nor collecting
requires knowing the physical leaf. The two receipts of a maker operation are
the same as Lob.Personal's. The account key distinguishes the books.
-/

namespace PanZk.Zkvm.ProofFission.Lob.Shared

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.ProofFission.Book

set_option autoImplicit false
set_option maxRecDepth 16000

def depth : Nat := 8
def width : Nat := 3
def tag : Word := 0x31626f6c63647373#64

structure NodeW where
  best : DW
  orders : DW
  fills : DW

def readAt (i : Nat) : SemM DW := do readD (← constW (w64 i))

def readNode (i : Nat) : SemM NodeW := do
  let b ← readAt i
  let o ← readAt (i+2)
  let f ← readAt (i+4)
  pure ⟨b, o, f⟩

def better (p t q u : W .u64) : SemM (W .u64 × W .u64) := do
  let lt ← p <w q
  let eq ← p === q
  let early ← t <w u
  let tie ← eq &&w early
  let fst ← lt ||w tie
  let price ← muxW fst p q
  let time ← muxW fst t u
  pure (price, time)

def top (a b : DW) : SemM DW := do
  let x ← better a.a a.b b.a b.b
  let y ← better a.c a.d b.c b.d
  pure ⟨x.1, x.2, y.1, y.2⟩

def joinD (right : W .mask) (here other : DW) : SemM DW := do
  let l ← muxD right other here
  let r ← muxD right here other
  hashD l r

def up (right : W .mask) (a b : NodeW) (sibling : DW) : SemM NodeW := do
  let m ← top a.best b.best
  let own ← hashD a.best a.orders
  let o ← joinD right own sibling
  let f ← joinD right a.fills b.fills
  pure ⟨m, o, f⟩

/-- Rehash before and after on exactly the same path, low bit first. -/
def path : Nat → Nat → W .u64 → NodeW → NodeW → SemM (NodeW × NodeW)
  | 0, _, _, a, b => pure (a, b)
  | n+1, i, idx, a, b => do
    let s ← readNode i
    let h ← hashD s.best s.orders
    let r ← bit0W idx
    let a' ← up r a s h
    let b' ← up r b s h
    let j ← shrW idx 1
    path n (i+6) j a' b'

def leaf (z owner : DW) (once : W .u64) (s : SW) : SemM NodeW := do
  let inf ← constW 0xffffffffffffffff#64
  let ask ← bit0W s.key
  let rev ← notW s.price
  let live ← neZeroW s.qty
  let p ← muxW ask s.price inf
  let u ← muxW ask s.key inf
  let q ← muxW ask inf rev
  let v ← muxW ask inf s.key
  let best ← muxD live ⟨p,u,q,v⟩ ⟨inf,inf,inf,inf⟩
  let present ← neZeroW s.maker
  let who ← muxD present owner z
  let salt ← muxW present once z.a
  let orders ← hashD who ⟨s.maker, s.price, s.qty, s.key⟩
  pure ⟨best, orders, ⟨s.owed, salt, z.a, z.a⟩⟩

def sameIf (c : W .mask) (a b : DW) : SemM Unit := do
  let x ← muxD c a b
  sameD x b

def bindNode (n : NodeW) (a b : NodeW) (live : W .mask) : SemM NodeW := do
  sameIf live n.best a.best
  sameIf live n.orders a.orders
  sameIf live n.fills a.fills
  let m ← muxD live b.best n.best
  let o ← muxD live b.orders n.orders
  let f ← muxD live b.fills n.fills
  pure ⟨m,o,f⟩

/-- Padding cannot supply any liquidity. A taker must open the winner on
the requested side. A maker can only touch a free leaf or its own receipt. -/
def edit (i : Nat) (z actor x y : DW) (once : W .u64) (n : NodeW) (s t : SW) : SemM NodeW := do
  let owner ← readAt i
  let info ← readAt (i+2)
  let maker ← bit0W (← shrW x.a 2)
  let side ← bit0W x.a
  let take ← ~w maker
  let old ← neZeroW s.maker
  let new ← neZeroW t.maker
  let used ← old ||w new
  let hit ← take &&w used
  let quote ← maker &&w used
  let post ← quote &&w new
  let price ← muxW side n.best.c n.best.a
  let key ← muxW side n.best.d n.best.b
  let actual ← s.price ^w (⟨side.id⟩ : W .u64)
  let ask ← bit0W s.key
  let opp ← ask ^w side
  let qty ← neZeroW s.qty
  let ok ← opp &&w qty
  let ones ← constW 0xffffffffffffffff#64
  sameIf hit ⟨actual,s.key,⟨ok.id⟩,s.maker⟩ ⟨price,key,ones,t.maker⟩
  sameIf quote owner actor
  let distinct ← old ^w new
  let id ← muxW new t.maker s.maker
  sameIf quote ⟨⟨distinct.id⟩,id,x.d,z.a⟩ ⟨ones,y.a,z.a,z.a⟩
  let other ← muxW side n.best.c n.best.a
  let px ← muxW side (← notW x.b) x.b
  let clear ← px <w other
  let seq ← shrW t.key 1
  let number ← addKW seq 1#64
  let maxSeq ← constW 0x3ffffffffffffffd#64
  let room ← seq <=w maxSeq
  sameIf post ⟨⟨clear.id⟩,number,⟨room.id⟩,info.b⟩ ⟨ones,id,ones,once⟩
  let pad ← ~w used
  sameIf pad ⟨s.price,s.qty,s.key,s.owed⟩ z
  sameIf pad ⟨t.price,t.qty,t.key,t.owed⟩ z
  let a ← leaf z owner info.b s
  let b ← leaf z owner info.b t
  let pair ← path depth (i+4) info.a a b
  bindNode n pair.1 pair.2 used

def commit (z res : DW) (next q b : W .u64) (n : NodeW) : SemM DW := do
  let d ← constW tag
  chainM z [res, ⟨next,q,b,d⟩, n.best, n.orders, n.fills]

def projected (z res : DW) (next : W .u64) (a b c : SW) : SemM DW := do
  let d ← constW lobPoolTag
  let empty : SW := ⟨z.a,z.a,z.a,z.a,z.a⟩
  chainM z (blocksW z.a d res next ([a,b,c] ++ List.replicate (slotCount - width) empty))

def slotAt (i : Nat) : SemM SW := do
  let s ← readAt i
  let f ← readAt (i+2)
  pure ⟨s.a,s.b,s.c,s.d,f.a⟩

/-- Per-book minima in the two spare words at cell 2. Compare the full
double-word notional on both sides. Neither a fill nor a withdrawal is
subject to a minimum, including an arbitrarily small residual. -/
def minimum (zero q b : W .u64) (x : DW) : SemM Unit := do
  let maker ← bit0W (← shrW x.a 2)
  let adds ← neZeroW x.c
  let post ← maker &&w adds
  let ask ← bit0W x.a
  let base ← post &&w ask
  let need ← muxW base b zero
  requireLeW need x.c
  let limit ← muxW post q zero
  let sc ← constW (w64 scale)
  let lo ← mulW limit sc
  let value ← mulW x.b x.c
  let less ← lo.2 <w value.2
  let equal ← lo.2 === value.2
  let enough ← lo.1 <=w value.1
  let tie ← equal &&w enough
  let ok ← less ||w tie
  requireW ok

def program : SemM (W .u64) := do
  let zero ← constW 0#64
  let z : DW := ⟨zero,zero,zero,zero⟩
  let res ← readAt 0
  let nx ← readAt 2
  let a₀ ← slotAt 4
  let a₁ ← slotAt 8
  let a₂ ← slotAt 12
  let time ← readAt 38
  let market ← readAt 40
  let actor ← readAt 42
  let inst ← readAt 44
  let x ← readAt 46
  let y ← readAt 48
  let tree ← readNode 50
  let endRes ← readAt 56
  let endNx ← readAt 58
  let b₀ ← slotAt 60
  let b₁ ← slotAt 64
  let b₂ ← slotAt 68
  let pre ← commit z res nx.a nx.b nx.c tree
  sameD pre (dwAt 2)
  minimum zero nx.b nx.c x
  let two ← bit0W (← shrW x.a 1)
  requireW two
  let quote ← bit0W (← shrW x.a 2)
  sameIf quote ⟨x.d,a₁.maker,a₂.maker,zero⟩ z
  let effect ← muxW quote (← xorW a₀.maker b₀.maker) x.d
  requireW (← neZeroW effect)
  let before ← projected z res nx.a a₀ a₁ a₂
  let expected ← projected z endRes endNx.a b₀ b₁ b₂
  let salt ← hashD (← hashD z x) y
  let inner ← callW zero zero zero (before.wires ++ (dwAt 6).wires)
  let head ← consReadW inner.toConsPtr
  let after ← readD head.1
  sameD after expected
  let count ← consReadW head.2.toConsPtr
  requireEqW count.1 (← constW 1#64)
  let d0 ← consReadW count.2.toConsPtr
  let d1 ← consReadW d0.2.toConsPtr
  let a ← consReadW d1.2.toConsPtr
  let b ← consReadW a.2.toConsPtr
  let c ← consReadW b.2.toConsPtr
  let d ← consReadW c.2.toConsPtr
  sameD ⟨a.1, b.1, c.1, d.1⟩ salt
  let first ← edit 72 z actor x y time.c tree a₀ b₀
  let second ← edit 124 z actor x y time.c first a₁ b₁
  let third ← edit 176 z actor x y time.c second a₂ b₂
  let uniq ← hashD salt ⟨time.c, zero, zero, zero⟩
  let tx ← chainM z [← hashD uniq z, market, actor]
  let post ← allocD (← commit z endRes endNx.a nx.b nx.c third)
  let c16 ← consAllocW inst.d zero
  let c15 ← consAllocW inst.c c16.fromConsPtr
  let c14 ← consAllocW inst.b c15.fromConsPtr
  let c13 ← consAllocW inst.a c14.fromConsPtr
  let c12 ← consAllocW market.d c13.fromConsPtr
  let c11 ← consAllocW market.c c12.fromConsPtr
  let c10 ← consAllocW market.b c11.fromConsPtr
  let c9 ← consAllocW market.a c10.fromConsPtr
  let c8 ← consAllocW time.b c9.fromConsPtr
  let c7 ← consAllocW time.a c8.fromConsPtr
  let c6 ← consAllocW tx.d c7.fromConsPtr
  let c5 ← consAllocW tx.c c6.fromConsPtr
  let c4 ← consAllocW tx.b c5.fromConsPtr
  let c3 ← consAllocW tx.a c4.fromConsPtr
  let c2 ← consAllocW d1.1 c3.fromConsPtr
  let c1 ← consAllocW d0.1 c2.fromConsPtr
  let c0 ← consAllocW count.1 c1.fromConsPtr
  let ret ← consAllocW post.fromHashPtr c0.fromConsPtr
  pure ret.fromConsPtr

def src := SemM.regionC 4 "lob_shared" 1 8 program

def book : SemBook := { lobFissionBook with
  name := "lob_shared_v1"
  srcs := [entrySrc, endSrc, makeSrc, takeSrc, src] }

def stateBook : ByteArray := encodeStateBook book Personal.abi

end PanZk.Zkvm.ProofFission.Lob.Shared
