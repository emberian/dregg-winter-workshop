-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedStep
import PanZk.Zkvm.SolanaSquaredBook.Signature

/-!
# Orders that their owners signed, as one proof

An owner trades with a market by a leg of its own account, and cannot sign that leg: what the market pays is known when the batch is made. It signs an
*order* with its one-time key: which market, which way, how much, the least it takes, an optional price limit, the fee it pays the maker of the batch, and until when. Its leg then
moves what the order was paid, or, unfilled, the fee alone.

The book here checks the legs of all orders of one transaction on one market. Its statement is of a stretch of a batch's claims: from the chain of claims before
them to the chain after (as roots), for the instance; its outputs are how many orders, the transaction, the market's account, its asset, and the digest of the orders
each with what it was paid, which is what a venue's proof has as its last output (`ProofFission`). Who holds both proofs compares the two.

* `ordersBook_semantics`: an accepted run opens the claims of signed orders or an entire co-signed payment group. The latter names the cleared receipt and uses asset zero.
* `Filled.Good.takes`: what an owner is sure of: its key signed an order for this ledger, this market and this count of its account, and its leg moves no more than the order says: the
  amount for the least it takes or more, and the fee, or the fee alone.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-! ## An order -/

/-- An order of the owner of the account `key`, whose key is `vk`, with what it was paid: `sell` is one for the market's token against lamports and zero for lamports against the
token; `com` is the account's commitment, which a trade leaves as it is; the leg is for the count `nonce` and in the slot `slot`. -/
structure Filled where
  key : Dg
  com : Dg
  vk : Dg
  nonce : Word
  slot : Word
  sell : Word
  amount : Word
  least : Word
  paid : Word
  fee : Word
  last : Word
  limited : Bool
  lo : Word
  hi : Word

/-- Bit one marks the second block. Bit zero remains the trade direction. -/
def Filled.how (o : Filled) : Word := if o.limited then o.sell + 2#64 else o.sell

def Filled.extra (o : Filled) : List Dg :=
  if o.limited then [⟨o.lo, o.hi, 0#64, 0#64⟩] else []

/-- What the owner signs: the ledger, the account, the market's account; the asset, the way, the amount and the least it takes; the fee, the last slot and the count. -/
def Filled.blocks (o : Filled) (inst pool : Dg) (asset : Word) : List Dg :=
  [inst, o.key, pool, ⟨asset, o.how, o.amount, o.least⟩, ⟨o.fee, o.last, o.nonce, 20#64⟩] ++ o.extra

/-- The lamports and the tokens that come into the owner's account. -/
def Filled.lamports (o : Filled) : Word := (if o.paid = 0#64 then 0#64 else if o.sell.getLsbD 0 then o.paid else 0#64 - o.amount) - o.fee
def Filled.tokens (o : Filled) : Word := if o.paid = 0#64 then 0#64 else if o.sell.getLsbD 0 then 0#64 - o.amount else o.paid

/-- The owner's leg in the transaction `tx`. -/
def Filled.leg (o : Filled) (tx inst : Dg) (asset : Word) : List Dg := legOf tx o.key o.com o.lamports asset o.tokens o.com o.vk inst o.nonce o.slot

/-- The order with what it was paid, as a venue's proof has it. -/
def Filled.slip (o : Filled) : Dg := ⟨o.how, o.amount, o.least, o.paid⟩

def Filled.slips (o : Filled) : List Dg := o.slip :: o.extra

/-- What the book checks of an order: its numbers are amounts; when it is paid something, that is the least it takes or more; it is in time; and the account's key signed it. -/
structure Filled.Good (H : Comp) (Q : Asked) (inst pool : Dg) (asset : Word) (o : Filled) : Prop where
  way : o.sell.toNat < 2
  amount : o.amount.toNat < lim
  paid : o.paid.toNat < lim
  fee : o.fee.toNat < lim
  enough : o.paid ≠ 0#64 → o.least.toNat ≤ o.paid.toNat
  time : o.slot.toNat ≤ o.last.toNat
  place : o.nonce.toNat % 2 ^ keyDepth < legKeys
  hashed : ChainIn H Q Dg.zero (o.blocks inst pool asset)
  signed : ∃ s path, SigOk H Q o.vk o.nonce.toNat (chain H (o.blocks inst pool asset)) s path

/-! ## The program -/

/-- What all orders of a run are of, at the start of the heap: the transaction, the market's account, `(asset, _)`, `(where the orders are, how many)`. -/
def txAt (mem : Heap) : Dg := recAt mem 0#64
def poolAt (mem : Heap) : Dg := recAt mem 2#64
def assetAt (mem : Heap) : Word := (mem 4#64).1

/-- `3`: one order. At `p`: the account, its commitment, its key, `(count, slot)`, `(way, amount)`, `(least, paid)`, `(fee, last slot)`, `(the signature's salt, signature)`, `(siblings of
the one-time key, limit present)`, the low and high words of the limit, then a padding cell for digest alignment. Carried are the chain of claims, the instance, the digest of the orders so far and how many. -/
def signedOrderProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let inst : DW := dwAt 6
  let fills : DW := dwAt 10
  let cnt ← carryInW 12
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let four ← constW 4#64
  let tx ← readD zero
  let pool ← readD two
  let (asset, _) ← consReadW four.toConsPtr
  let key ← readD p
  let p₁ ← addKW p 2#64
  let com ← readD p₁
  let p₂ ← addKW p 4#64
  let vk ← readD p₂
  let p₃ ← addKW p 6#64
  let (nonce, slot) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 7#64
  let (sell, amount) ← consReadW p₄.toConsPtr
  let p₅ ← addKW p 8#64
  let (least, paid) ← consReadW p₅.toConsPtr
  let p₆ ← addKW p 9#64
  let (fee, last) ← consReadW p₆.toConsPtr
  let p₇ ← addKW p 10#64
  let (salt, sig) ← consReadW p₇.toConsPtr
  let p₈ ← addKW p 11#64
  let (ksib, flag) ← consReadW p₈.toConsPtr
  let (low, high) ← consReadW (← addKW p 12#64).toConsPtr
  let limited ← neZeroW flag
  let tagged ← sell +w two
  let how ← muxW limited tagged sell
  let price : DW := ⟨low, high, zero, zero⟩
  amountM cnt
  requireLtW sell two
  amountM amount
  amountM paid
  amountM fee
  requireLeW slot last
  -- What it is paid, and for what.
  let some_ ← neZeroW paid
  let lo ← muxW some_ least zero
  requireLeW lo paid
  let s ← bit0W sell
  let out ← zero -w amount
  let i₀ ← muxW s paid out
  let i₁ ← muxW s out paid
  let g₀ ← muxW some_ i₀ zero
  let d1 ← muxW some_ i₁ zero
  let d0 ← g₀ -w fee
  -- The order, signed; and the leg.
  let tag ← constW 20#64
  let base ← chainM z [inst, key, pool, ⟨asset, how, amount, least⟩, ⟨fee, last, nonce, tag⟩]
  let bound ← hashD base price
  let m ← muxD limited bound base
  signedM m vk nonce salt sig ksib zero legKeys
  let y ← chainM z [tx, key, com, ⟨d0, asset, d1, zero⟩, com, vk, inst, ⟨one, nonce, slot, zero⟩]
  let acc' ← hashD acc y
  let first ← hashD fills ⟨how, amount, least, paid⟩
  let both ← hashD first price
  let fills' ← muxD limited both first
  let cnt' ← cnt +w one
  let n' ← n -w one
  let carry := acc'.wires ++ inst.wires ++ fills'.wires ++ [cnt']
  let more ← neZeroW n'
  let r ← withGuard more (do
    let three ← constW 3#64
    let p' ← addKW p 14#64
    callNextW three p' n' carry)
  let done ← ~w more
  let e ← withGuard done (callW four zero zero carry)
  muxW more r e

/-- `4`: the chain of claims after the orders, and the outputs. -/
def signedEndProg : SemM (W .u64) := do
  let acc : DW := dwAt 2
  let fills : DW := dwAt 10
  let cnt ← carryInW 12
  let zero ← constW 0#64
  let two ← constW 2#64
  let four ← constW 4#64
  let tx ← readD zero
  let pool ← readD two
  let (asset, _) ← consReadW four.toConsPtr
  let root ← allocD acc
  let c13 ← consAllocW fills.d zero
  let c12 ← consAllocW fills.c c13.fromConsPtr
  let c11 ← consAllocW fills.b c12.fromConsPtr
  let c10 ← consAllocW fills.a c11.fromConsPtr
  let c9 ← consAllocW asset c10.fromConsPtr
  let c8 ← consAllocW pool.d c9.fromConsPtr
  let c7 ← consAllocW pool.c c8.fromConsPtr
  let c6 ← consAllocW pool.b c7.fromConsPtr
  let c5 ← consAllocW pool.a c6.fromConsPtr
  let c4 ← consAllocW tx.d c5.fromConsPtr
  let c3 ← consAllocW tx.c c4.fromConsPtr
  let c2 ← consAllocW tx.b c3.fromConsPtr
  let c1 ← consAllocW tx.a c2.fromConsPtr
  let c0 ← consAllocW cnt c1.fromConsPtr
  let ret ← consAllocW root.fromHashPtr c0.fromConsPtr
  pure ret.fromConsPtr

/-- A funding account signs an immutable group of payments. Every signer
names the same ordered list of actual leg claims, the anchor transaction,
the account that clears, and its receipt. -/
structure Payment where
  key : Dg
  com : Dg
  vk : Dg
  nonce : Word
  slot : Word
  cash : Word
  asset : Word
  amount : Word
  tx : Dg

def Payment.blocks (o : Payment) (inst market tx receipt group : Dg) : List Dg :=
  [inst, market, tx, receipt, group, o.key, ⟨o.nonce, o.slot, 0#64, 0x3150524747535353#64⟩]

def Payment.leg (o : Payment) (inst : Dg) : List Dg :=
  legOf o.tx o.key o.com o.cash o.asset o.amount o.com o.vk inst o.nonce o.slot

structure Payment.Good (H : Comp) (Q : Asked) (inst market tx receipt group : Dg) (o : Payment) : Prop where
  place : o.nonce.toNat % 2 ^ keyDepth < legKeys
  hashed : ChainIn H Q Dg.zero (o.blocks inst market tx receipt group)
  signed : ∃ s path, SigOk H Q o.vk o.nonce.toNat (chain H (o.blocks inst market tx receipt group)) s path

def paymentTarget (mem : Heap) := recAt mem 6#64
def paymentReceipt (mem : Heap) := recAt mem 8#64

/-- Region 5 carries two accumulators. The first continues from the batch
prefix. The second starts at zero and must equal the signed digest before
the last lane can return. Thus a prefix cannot stand for a complete block. -/
def paymentProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let inst : DW := dwAt 6
  let localD : DW := dwAt 10
  let cnt ← carryInW 12
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let four ← constW 4#64
  let six ← constW 6#64
  let eight ← constW 8#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let tx ← readD zero
  let market ← readD two
  let target ← readD six
  let receipt ← readD eight
  let key ← readD p
  let com ← readD (← addKW p 2#64)
  let vk ← readD (← addKW p 4#64)
  let u ← consReadW (← addKW p 6#64).toConsPtr
  let d ← consReadW (← addKW p 7#64).toConsPtr
  let v ← consReadW (← addKW p 8#64).toConsPtr
  let w ← consReadW (← addKW p 9#64).toConsPtr
  let payTx ← readD (← addKW p 10#64)
  let tag ← constW 0x3150524747535353#64
  let m ← chainM z [inst, market, tx, receipt, target, key, ⟨u.1, u.2, zero, tag⟩]
  signedM m vk u.1 v.2 w.1 w.2 zero legKeys
  let y ← chainM z [payTx, key, com, ⟨d.1, d.2, v.1, zero⟩, com, vk, inst, ⟨one, u.1, u.2, zero⟩]
  let acc' ← hashD acc y
  let group ← hashD localD y
  let cnt' ← cnt +w one
  let n' ← n -w one
  let more ← neZeroW n'
  let carry := fun (q : DW) => acc'.wires ++ inst.wires ++ q.wires ++ [cnt']
  let r ← withGuard more (do
    let five ← constW 5#64
    let p' ← addKW p 12#64
    callNextW five p' n' (carry group))
  let done ← ~w more
  let e ← withGuard done (do
    sameD group target
    callW four zero zero (carry receipt))
  muxW more r e

def paymentSrc : SemSrc := SemM.regionC 5 "ssq_payment" 1 13 paymentProg

/-- `0`: carried are the chain of claims before, and the instance. -/
def signedEntryProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let inst : DW := dwAt 6
  let zero ← constW 0#64
  let five ← constW 5#64
  let (p, n) ← consReadW five.toConsPtr
  let three ← constW 3#64
  let four ← constW 4#64
  let (asset, _) ← consReadW four.toConsPtr
  let ordinary ← neZeroW asset
  let which ← muxW ordinary three five
  callW which p n (pre.wires ++ inst.wires ++ [zero, zero, zero, zero, zero])

def signedEntrySrc : SemSrc := SemM.regionC 0 "ssq_orders" 1 8 signedEntryProg
def signedOrderSrc : SemSrc := SemM.regionC 3 "ssq_order" 1 13 signedOrderProg
def signedEndSrc : SemSrc := SemM.regionC 4 "ssq_orders_end" 1 13 signedEndProg

/-- **The book of the orders of one transaction on one market.** Regions `1` and `2` are the step book's: of a tree's path, and of a one-time signature's chains. -/
def ordersBook : SemBook where
  name := "solana_squared_orders"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [signedEntrySrc, climbSrc, sigSrc, signedOrderSrc, signedEndSrc, paymentSrc]

/-- The instance; the count, the transaction, the market's account, its asset and the digest of the orders. -/
def ordersAbi : StateAbi := ⟨4, 14⟩

/-! ## What its regions establish -/

/-- The last region's result: the chain `acc`, and the outputs. -/
def OrdersEnd (mem : Heap) (acc fills : Dg) (cnt ret : Word) : Prop :=
  recAt mem (mem ret).1 = acc ∧
    (List.range 14).map (spineWord mem (mem ret).2) = cnt :: ((txAt mem).words ++ ((poolAt mem).words ++ (assetAt mem :: fills.words)))

/-- Some orders, one or more, each good; their legs are the claims after the chain `acc`, and their slips after `fills`. -/
def OrdersFrom (H : Comp) (Q : Asked) (mem : Heap) (inst acc fills : Dg) (cnt ret : Word) : Prop :=
  ∃ l : List Filled, l ≠ [] ∧ cnt.toNat + l.length ≤ lim ∧ (∀ o ∈ l, o.Good H Q inst (poolAt mem) (assetAt mem)) ∧ (∀ o ∈ l, ChainIn H Q Dg.zero (o.leg (txAt mem) inst (assetAt mem))) ∧
    ChainIn H Q acc (l.map fun o => chain H (o.leg (txAt mem) inst (assetAt mem))) ∧ ChainIn H Q fills (l.flatMap Filled.slips) ∧
    OrdersEnd mem (chainFrom H acc (l.map fun o => chain H (o.leg (txAt mem) inst (assetAt mem)))) (chainFrom H fills (l.flatMap Filled.slips)) (cnt + w64 l.length) ret

def PaymentsFrom (H : Comp) (Q : Asked) (mem : Heap) (inst acc first : Dg) (cnt ret : Word) : Prop :=
  ∃ l : List Payment, l ≠ [] ∧
    (∀ o ∈ l, o.Good H Q inst (poolAt mem) (txAt mem) (paymentReceipt mem) (paymentTarget mem)) ∧
    (∀ o ∈ l, ChainIn H Q Dg.zero (o.leg inst)) ∧
    ChainIn H Q acc (l.map fun o => chain H (o.leg inst)) ∧
    ChainIn H Q first (l.map fun o => chain H (o.leg inst)) ∧
    chainFrom H first (l.map fun o => chain H (o.leg inst)) = paymentTarget mem ∧
    OrdersEnd mem (chainFrom H acc (l.map fun o => chain H (o.leg inst))) (paymentReceipt mem) (cnt + w64 l.length) ret

def EntryOrders (H : Comp) (Q : Asked) (mem : Heap) (inst pre : Dg) (ret : Word) : Prop :=
  (assetAt mem ≠ 0#64 ∧ OrdersFrom H Q mem inst pre Dg.zero 0#64 ret) ∨
  (assetAt mem = 0#64 ∧ PaymentsFrom H Q mem inst pre Dg.zero 0#64 ret)

def ordersContracts (H : Comp) (Q : Asked) : BookContracts ordersBook
  | 0, mem, _, _, cs, ret => cs.length = 8 ∧ EntryOrders H Q mem (dgAt cs 4) (dgAt cs 0) ret
  | 1, mem, a0, a1, cs, ret => stepContracts H Q 1 mem a0 a1 cs ret
  | 2, mem, a0, a1, cs, ret => stepContracts H Q 2 mem a0 a1 cs ret
  | 3, mem, _, _, cs, ret => cs.length = 13 ∧ OrdersFrom H Q mem (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (cs.getD 12 0#64) ret
  | 4, mem, _, _, cs, ret => cs.length = 13 ∧ OrdersEnd mem (dgAt cs 0) (dgAt cs 8) (cs.getD 12 0#64) ret

  | _ + 5, mem, _, _, cs, ret => cs.length = 13 ∧ PaymentsFrom H Q mem (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (cs.getD 12 0#64) ret

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-- A region of the step book whose calls pass nine words each meets its contract here. -/
theorem step_region_here {src : SemSrc} (id : src.regionId = 1 ∨ src.regionId = 2) (calls : src.ops.all (callsOf (· == 9)) = true)
    (h : RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) src) : RegionSatisfiesContract ordersBook sponge (ordersContracts H Q) src := by
  intro mem a0 a1 fuel cs rs hcs st log
  have key := h mem a0 a1 fuel cs rs hcs st fun qr m => ⟨(log qr m).1, fun c e ok => by
    have nine := evalSrc_calls src calls a0 a1 fuel cs rs qr m c e
    have nine : c.carry.length = 9 := by simpa using nine
    have h := (log qr m).2 c e ok
    generalize c.region.toNat = k at h ⊢
    match k, h with
    | 0, h => exact absurd (nine.symm.trans h.1) (by decide)
    | 1, h => exact h
    | 2, h => exact h
    | 3, h => exact absurd (nine.symm.trans h.1) (by decide)
    | 4, h => exact absurd (nine.symm.trans h.1) (by decide)
    | _ + 5, h => exact absurd (nine.symm.trans h.1) (by decide)⟩
  rcases id with id | id <;> rw [id] at key ⊢ <;> exact key

theorem signedEnd_region : RegionSatisfiesContract ordersBook sponge (ordersContracts H Q) signedEndSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hf : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hc : V 14 = cs.getD 12 0#64 := hvc 12 (by decide)
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ signedEndProg (fun r _ _ => cs.length = 13 ∧ OrdersEnd mem (dgAt cs 0) (dgAt cs 8) (cs.getD 12 0#64) (V r.id))
  rw [← ha, ← hf, ← hc]
  unfold signedEndProg
  dsimp only [W.fromConsPtr, W.fromHashPtr, W.toConsPtr]
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro cnt _ _ _ ⟨_, _, _, _, c0⟩
  bstep zero h0
  bstep two h2
  bstep four h4
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro tx _ _ _ ⟨_, ⟨_, _, _, _⟩, e1⟩
  have e1 : tx.v V = recAt mem (V zero.id) := e1 rfl
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro pool _ _ _ ⟨_, ⟨_, _, _, _⟩, e2⟩
  have e2 : pool.v V = recAt mem (V two.id) := e2 rfl
  bstep a e3
  bfrag allocD_bwp (by dlt) with root e4
  bstep c13 k13
  bstep c12 k12
  bstep c11 k11
  bstep c10 k10
  bstep c9 k9
  bstep c8 k8
  bstep c7 k7
  bstep c6 k6
  bstep c5 k5
  bstep c4 k4
  bstep c3 k3
  bstep c2 k2
  bstep c1 k1
  bstep c0' k0
  bstep ret kr
  refine .pure fun _ _ _ => ⟨hcs, ?_, ?_⟩
  · rw [kr]; exact e4
  · have tx' : txAt mem = tx.v V := by rw [e1, h0]; rfl
    have pool' : poolAt mem = pool.v V := by rw [e2, h2]; rfl
    have a' : assetAt mem = V a.1.id := by rw [e3.1]; show _ = (mem (V four.id)).1; rw [h4]; rfl
    rw [kr, tx', pool', a', ← show V cnt.id = V 14 by assumption]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13]
    rfl

theorem signedEntry_region : RegionSatisfiesContract ordersBook sponge (ordersContracts H Q) signedEntrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hi : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ signedEntryProg (fun r _ _ => cs.length = 8 ∧ EntryOrders H Q mem (dgAt cs 4) (dgAt cs 0) (V r.id))
  rw [← ha, ← hi]
  unfold signedEntryProg
  dsimp only
  bstep zero h0
  bstep five h5
  bstep x e1
  bstep three h3
  bstep four h4
  bstep aa ha'
  bstep ordinary ho
  bstep which hw
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro r _ _ _ ⟨_, _, c, _⟩
  have c := c rfl rfl
  dsimp only at c
  have asset' : V aa.1.id = assetAt mem := by rw [ha'.1]; show (mem (V four.id)).1 = _; rw [h4]; rfl
  rw [hw, ho, maskOf_getLsbD_zero, asset', h3, h5] at c
  by_cases az : assetAt mem = 0#64
  · simp only [az, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at c
    have from_ : PaymentsFrom H Q mem (DW.v V (dwAt 6)) (DW.v V (dwAt 2)) (DW.v V ⟨zero, zero, zero, zero⟩) (V zero.id) (V r.id) := c.2
    rw [dw0 h0, h0] at from_
    exact ⟨hcs, .inr ⟨az, from_⟩⟩
  rw [ite_eq_left (decide_eq_true az)] at c
  have c : OrdersFrom H Q mem (DW.v V (dwAt 6)) (DW.v V (dwAt 2)) (DW.v V ⟨zero, zero, zero, zero⟩) (V zero.id) (V r.id) := c.2
  rw [dw0 h0, h0] at c
  exact ⟨hcs, .inl ⟨az, c⟩⟩

set_option maxHeartbeats 4000000 in
/-- **A lane of an order.** -/
theorem signedOrder_region (hs : IsComp H Q sponge) : RegionSatisfiesContract ordersBook sponge (ordersContracts H Q) signedOrderSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hi : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hf : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hc : V 14 = cs.getD 12 0#64 := hvc 12 (by decide)
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ signedOrderProg (fun r _ _ => cs.length = 13 ∧ OrdersFrom H Q mem (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (cs.getD 12 0#64) (V r.id))
  rw [← ha, ← hi, ← hf, ← hc]
  unfold signedOrderProg
  dsimp only
  bstep p hp
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, hn⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro cnt _ _ _ ⟨_, _, _, _, hcnt⟩
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep four h4
  bfrag readD_bwp (by wlt) with tx i1
  bfrag readD_bwp (by wlt) with pool i2
  bstep a i3
  bfrag readD_bwp (by wlt) with key i4
  bstep p₁ i5
  bfrag readD_bwp (by wlt) with com i6
  bstep p₂ i7
  bfrag readD_bwp (by wlt) with vk i8
  bstep p₃ i9
  bstep u i10
  bstep p₄ i11
  bstep o i12
  bstep p₅ i13
  bstep w i14
  bstep p₆ i15
  bstep f i16
  bstep p₇ i17
  bstep g i18
  bstep p₈ i19
  bstep k i20
  bstep p₉ i21
  bstep price i22
  bstep limited hlim
  bstep tagged htag
  bstep how hhow
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, small⟩
  have small := small rfl
  bstep u1 r1
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, r2⟩
  have r2 := r2 rfl
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, r3⟩
  have r3 := r3 rfl
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, r4⟩
  have r4 := r4 rfl
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, r5⟩
  have r5 := r5 rfl
  bstep some_ m1
  bstep lo m2
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, r6⟩
  have r6 := r6 rfl
  bstep s m3
  bstep out m4
  bstep i₀ m5
  bstep i₁ m6
  bstep g₀ m7
  bstep d1 m8
  bstep d0 m9
  bstep tag m10
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  bfrag chainM_bwp hs _ (by dlt) (by dall) with base q1
  bfrag hashD_bwp hs (by dlt) (by dlt) with bound qbound
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with m qm
  refine SemBWP.step (signedM_bwp (C := ordersContracts H Q) rfl rfl hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 (by decide)) ?_
  intro _ _ _ _ ⟨_, q2⟩
  obtain ⟨place, sg, path, sok⟩ := q2 rfl
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y q3
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' q4
  bfrag hashD_bwp hs (by dlt) (by dlt) with first q5
  bfrag hashD_bwp hs (by dlt) (by dlt) with both qboth
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with fills' qfills
  bstep cnt' q6
  bstep n' q7
  bstep more q8
  have hcar : ∀ {N : Nat}, cnt'.id < N → acc'.Lt N → fills'.Lt N → 10 ≤ N → ∀ x ∈ acc'.wires ++ DW.wires (dwAt 6) ++ fills'.wires ++ [cnt'], x.id < N := by
    intro N h₁ ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ x hx
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep three t1
  bstep p' t2
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (hcar (by wlt) (by dlt) (by dlt) (by omega))).weaken ?_
  intro r _ _ _ ⟨_, _, t3, _⟩
  bstep done t4
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (hcar (by wlt) (by dlt) (by dlt) (by omega))).weaken ?_
  intro e _ _ _ ⟨_, _, t5, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, t6⟩
  refine ⟨hcs, ?_⟩
  -- The order.
  have tx' : tx.v V = txAt mem := by rw [i1, h0]; rfl
  have pool' : pool.v V = poolAt mem := by rw [i2, h2]; rfl
  have asset' : V a.1.id = assetAt mem := by rw [i3.1]; show (mem (V four.id)).1 = _; rw [h4]; rfl
  let F : Filled := ⟨key.v V, com.v V, vk.v V, V u.1.id, V u.2.id, V o.1.id, V o.2.id, V w.1.id, V w.2.id, V f.1.id, V f.2.id, (V limited.id).getLsbD 0, V price.1.id, V price.2.id⟩
  have way : V how.id = F.how := by rw [hhow, htag, h2]; rfl
  simp only [List.map_cons, List.map_nil, vz, dwv, tx', pool', asset', m10, h0, h1, way] at q1 q3
  rw [m1, maskOf_getLsbD_zero] at m2 m7 m8
  rw [m3, maskOf_getLsbD_zero] at m5 m6
  rw [h0] at m2 m4 m7 m8
  have sw : ∀ {α : Type} (x y : α), (if decide (V w.2.id ≠ 0#64) = true then x else y) = if V w.2.id = 0#64 then y else x := fun x y => by
    by_cases h : V w.2.id = 0#64 <;> simp [h]
  have e0 : V d0.id = F.lamports := by rw [m9, m7, sw, m5, m4]; rfl
  have e1 : V d1.id = F.tokens := by rw [m8, sw, m6, m4]; rfl
  rw [e0, e1] at q3
  have enc : DW.v V ⟨price.1, price.2, zero, zero⟩ = ⟨F.lo, F.hi, 0#64, 0#64⟩ := by rw [dwv, h0]
  have em : m.v V = chain H (F.blocks (DW.v V (dwAt 6)) (poolAt mem) (assetAt mem)) ∧
      ChainIn H Q Dg.zero (F.blocks (DW.v V (dwAt 6)) (poolAt mem) (assetAt mem)) := by
    rw [qm, qbound.1, enc, q1.1]
    rw [enc, q1.1] at qbound
    unfold Filled.blocks chain
    rw [ChainIn.append, chainFrom_append]
    refine ⟨?_, q1.2, ?_⟩
    · change (if F.limited then _ else _) = _
      cases e : F.limited <;> simp only [Filled.extra, e, Bool.false_eq_true, ite_false, ite_true] <;> rfl
    · unfold Filled.extra
      split
      · exact ⟨qbound.2, trivial⟩
      · trivial
  have ey : y.v V = chain H (F.leg (txAt mem) (DW.v V (dwAt 6)) (assetAt mem)) := q3.1
  have good : F.Good H Q (DW.v V (dwAt 6)) (poolAt mem) (assetAt mem) := by
    refine ⟨by rw [h2] at r1; exact r1, r2, r3, r4, fun nz => ?_, r5, place, em.2, ⟨sg, path, by rw [← em.1]; exact sok⟩⟩
    have nz' : V w.2.id ≠ 0#64 := nz
    rw [m2, sw, ite_eq_right nz'] at r6
    exact r6
  have hq : ChainIn H Q Dg.zero (F.leg (txAt mem) (DW.v V (dwAt 6)) (assetAt mem)) := q3.2
  rw [ey] at q4
  have slip : DW.v V ⟨how, o.2, w.1, w.2⟩ = F.slip := by rw [dwv, way] <;> rfl
  rw [slip] at q5
  rw [q5.1, enc] at qboth
  have sf : fills'.v V = chainFrom H (DW.v V (dwAt 10)) F.slips ∧ ChainIn H Q (DW.v V (dwAt 10)) F.slips := by
    rw [qfills, qboth.1, q5.1]
    refine ⟨?_, q5.2, ?_⟩
    · change (if F.limited then _ else _) = _
      cases e : F.limited <;> simp only [Filled.slips, Filled.extra, e, Bool.false_eq_true, ite_false, ite_true] <;> rfl
    · unfold Filled.extra
      split
      · exact ⟨qboth.2, trivial⟩
      · trivial
  rw [q8, maskOf_getLsbD_zero] at t6
  have hcnt' : V cnt.id = V 14 := by assumption
  rw [hcnt'] at small
  have inc : (V cnt'.id).toNat = (V 14).toNat + 1 := by
    rw [q6, h1, hcnt', BitVec.toNat_add]
    unfold lim at small
    exact Nat.mod_eq_of_lt (by change (V 14).toNat + 1 < 2 ^ 64; omega)
  by_cases last : V n'.id = 0#64
  · have off : (V done.id).getLsbD 0 = true := by rw [t4, q8, maskOf_not_eq, maskOf_getLsbD_zero]; simp [last]
    have t5 := t5 (by rw [off]; rfl) rfl
    dsimp only at t5
    rw [h4] at t5
    have fin : OrdersEnd mem (acc'.v V) (fills'.v V) (V cnt'.id) (V e.id) := t5.2
    have er : V ret.id = V e.id := by rw [t6]; simp [last]
    rw [er]
    refine ⟨[F], by simp, by simp only [List.length_singleton]; omega, fun x m => by rw [List.mem_singleton.1 m]; exact good, fun x m => by rw [List.mem_singleton.1 m]; exact hq, ⟨q4.2, trivial⟩, by simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using sf.2, ?_⟩
    rw [q4.1, sf.1, q6, h1, hcnt'] at fin
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact fin
  · have on : (V more.id).getLsbD 0 = true := by rw [q8, maskOf_getLsbD_zero]; simp [last]
    have t3 := t3 (by rw [on]; rfl) rfl
    dsimp only at t3
    rw [t1] at t3
    have rest : OrdersFrom H Q mem (DW.v V (dwAt 6)) (acc'.v V) (fills'.v V) (V cnt'.id) (V r.id) := t3.2
    have er : V ret.id = V r.id := by rw [t6]; simp [last]
    rw [er]
    obtain ⟨l, _, size, all, legs, c1, c2, fin⟩ := rest
    rw [q4.1] at c1 fin
    rw [sf.1] at c2 fin
    refine ⟨F :: l, by simp, by rw [List.length_cons]; omega, List.forall_mem_cons.2 ⟨good, all⟩, List.forall_mem_cons.2 ⟨hq, legs⟩, ⟨q4.2, c1⟩, ChainIn.append.2 ⟨sf.2, c2⟩, ?_⟩
    rw [List.flatMap_cons, chainFrom_append]
    have count : V 14 + w64 (F :: l).length = V cnt'.id + w64 l.length := by
      rw [q6, h1, hcnt', List.length_cons, Nat.add_comm l.length 1]
      simp only [w64, BitVec.ofNat_add, BitVec.add_assoc]
    rw [count]
    exact fin

set_option maxHeartbeats 4000000 in
theorem payment_region (hs : IsComp H Q sponge) : RegionSatisfiesContract ordersBook sponge (ordersContracts H Q) paymentSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hi : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hf : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hc : V 14 = cs.getD 12 0#64 := hvc 12 (by decide)
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ paymentProg (fun r _ _ => cs.length = 13 ∧ PaymentsFrom H Q mem (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (cs.getD 12 0#64) (V r.id))
  rw [← ha, ← hi, ← hf, ← hc]
  unfold paymentProg
  dsimp only
  bstep p hp
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, hn⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro cnt _ _ _ ⟨_, _, _, _, hcnt⟩
  bstep zero h0
  bstep one h1
  bstep two h2
  bstep four h4
  bstep six h6
  bstep eight h8
  bfrag readD_bwp (by wlt) with tx itx
  bfrag readD_bwp (by wlt) with market im
  bfrag readD_bwp (by wlt) with target ig
  bfrag readD_bwp (by wlt) with receipt ir
  bfrag readD_bwp (by wlt) with key ik
  bstep p₁ i1
  bfrag readD_bwp (by wlt) with com ic
  bstep p₂ i2
  bfrag readD_bwp (by wlt) with vk iv
  bstep p₃ i3
  bstep u iu
  bstep p₄ i4
  bstep d id_
  bstep p₅ i5
  bstep v ix
  bstep p₆ i6
  bstep w iw
  bstep p₇ i7
  bfrag readD_bwp (by wlt) with payTx ip
  bstep tag htag
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  bfrag chainM_bwp hs _ (by dlt) (by dall) with m q1
  refine SemBWP.step (signedM_bwp (C := ordersContracts H Q) rfl rfl hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0 (by decide)) ?_
  intro _ _ _ _ ⟨_, q2⟩
  obtain ⟨place, sg, path, sok⟩ := q2 rfl
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y q3
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' q4
  bfrag hashD_bwp hs (by dlt) (by dlt) with grp q5
  bstep cnt' q6
  bstep n' q7
  bstep more q8
  have car : ∀ {N : Nat} {b : DW}, cnt'.id < N → acc'.Lt N → b.Lt N → 10 ≤ N →
      ∀ x ∈ acc'.wires ++ DW.wires (dwAt 6) ++ b.wires ++ [cnt'], x.id < N := by
    intro N b h₁ ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ _ x hx
    simp only [DW.wires, dwAt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep five t1
  bstep p' t2
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (car (by wlt) (by dlt) (by dlt) (by omega))).weaken ?_
  intro r _ _ _ ⟨_, _, t3, _⟩
  bstep done t4
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, targetEq⟩
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (car (by wlt) (by dlt) (by dlt) (by omega))).weaken ?_
  intro e _ _ _ ⟨_, _, t5, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro ret _ _ _ ⟨_, _, _, t6⟩
  refine ⟨hcs, ?_⟩
  have tx' : tx.v V = txAt mem := by rw [itx, h0]; rfl
  have market' : market.v V = poolAt mem := by rw [im, h2]; rfl
  have target' : target.v V = paymentTarget mem := by rw [ig, h6]; rfl
  have receipt' : receipt.v V = paymentReceipt mem := by rw [ir, h8]; rfl
  let f : Payment := ⟨key.v V, com.v V, vk.v V, V u.1.id, V u.2.id, V d.1.id, V d.2.id, V v.1.id, payTx.v V⟩
  simp only [List.map_cons, List.map_nil, vz, dwv, tx', market', target', receipt', htag, h0, h1] at q1 q3
  have em : m.v V = chain H (f.blocks (DW.v V (dwAt 6)) (poolAt mem) (txAt mem) (paymentReceipt mem) (paymentTarget mem)) := q1.1
  have ey : y.v V = chain H (f.leg (DW.v V (dwAt 6))) := q3.1
  have good : f.Good H Q (DW.v V (dwAt 6)) (poolAt mem) (txAt mem) (paymentReceipt mem) (paymentTarget mem) :=
    ⟨place, q1.2, sg, path, by rw [← em]; exact sok⟩
  have hq : ChainIn H Q Dg.zero (f.leg (DW.v V (dwAt 6))) := q3.2
  rw [ey] at q4 q5
  rw [q8, maskOf_getLsbD_zero] at t6
  have hcnt' : V cnt.id = V 14 := by assumption
  by_cases last : V n'.id = 0#64
  · have off : (V done.id).getLsbD 0 = true := by rw [t4, q8, maskOf_not_eq, maskOf_getLsbD_zero]; simp [last]
    have t5 := t5 (by rw [off]; rfl) rfl
    have tg := targetEq (by rw [off]; rfl)
    dsimp only at t5
    rw [h4] at t5
    have fin : OrdersEnd mem (acc'.v V) (receipt.v V) (V cnt'.id) (V e.id) := t5.2
    have er : V ret.id = V e.id := by rw [t6]; simp [last]
    rw [er]
    refine ⟨[f], by simp, fun x m => by rw [List.mem_singleton.1 m]; exact good,
      fun x m => by rw [List.mem_singleton.1 m]; exact hq, ⟨q4.2, trivial⟩, ⟨q5.2, trivial⟩, ?_, ?_⟩
    · rw [q5.1, target'] at tg
      exact tg
    · rw [q4.1, receipt', q6, h1, hcnt'] at fin
      exact fin
  · have on_ : (V more.id).getLsbD 0 = true := by rw [q8, maskOf_getLsbD_zero]; simp [last]
    have t3 := t3 (by rw [on_]; rfl) rfl
    dsimp only at t3
    rw [t1] at t3
    have rest : PaymentsFrom H Q mem (DW.v V (dwAt 6)) (acc'.v V) (grp.v V) (V cnt'.id) (V r.id) := t3.2
    have er : V ret.id = V r.id := by rw [t6]; simp [last]
    rw [er]
    obtain ⟨l, _, all, legs, c1, c2, tg, fin⟩ := rest
    rw [q4.1] at c1 fin
    rw [q5.1] at c2 tg
    refine ⟨f :: l, by simp, List.forall_mem_cons.2 ⟨good, all⟩, List.forall_mem_cons.2 ⟨hq, legs⟩, ⟨q4.2, c1⟩, ⟨q5.2, c2⟩, tg, ?_⟩
    have count : V 14 + w64 (f :: l).length = V cnt'.id + w64 l.length := by
      rw [q6, h1, hcnt', List.length_cons, Nat.add_comm l.length 1]
      simp only [w64, BitVec.ofNat_add, BitVec.add_assoc]
    rw [count]
    exact fin

/-! ## The book -/

theorem ordersBook_anchors_ok : checkBookAnchors ordersBook 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

theorem ordersBook_regions (hs : IsComp H Q sponge) : ∀ src ∈ ordersBook.srcs, RegionSatisfiesContract ordersBook sponge (ordersContracts H Q) src := by
  intro src m
  simp only [ordersBook, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl
  · exact signedEntry_region
  · exact step_region_here (.inl (by decide +kernel)) (by decide +kernel) (climb_region hs)
  · exact step_region_here (.inr (by decide +kernel)) (by decide +kernel) (sig_region hs)
  · exact signedOrder_region hs
  · exact signedEnd_region
  · exact payment_region hs

/-- What a statement of the book says: `outs` are of some orders, one or more, on the account `pool` in the transaction `tx`, each good; and `post` is the chain `pre` with their
legs. -/
def OrdersSaid (H : Comp) (Q : Asked) (inst pre post : Dg) (outs : List Word) : Prop :=
  ∃ (tx pool : Dg) (asset : Word) (l : List Filled), l ≠ [] ∧ l.length ≤ lim ∧ (∀ o ∈ l, o.Good H Q inst pool asset) ∧ (∀ o ∈ l, ChainIn H Q Dg.zero (o.leg tx inst asset)) ∧
    ChainIn H Q pre (l.map fun o => chain H (o.leg tx inst asset)) ∧ post = chainFrom H pre (l.map fun o => chain H (o.leg tx inst asset)) ∧
    ChainIn H Q Dg.zero (l.flatMap Filled.slips) ∧ outs = w64 l.length :: (tx.words ++ (pool.words ++ (asset :: (chain H (l.flatMap Filled.slips)).words)))

/-- Atomic block of exact account movements. Each owner signed the same digest
of the same ordered claims. The market side of lane 16 must name its receipt. -/
def PaymentsSaid (H : Comp) (Q : Asked) (inst pre post : Dg) (outs : List Word) : Prop :=
  ∃ (tx market receipt : Dg) (l : List Payment), l ≠ [] ∧
    (∀ o ∈ l, o.Good H Q inst market tx receipt (chain H (l.map fun p => chain H (p.leg inst)))) ∧
    (∀ o ∈ l, ChainIn H Q Dg.zero (o.leg inst)) ∧
    ChainIn H Q pre (l.map fun o => chain H (o.leg inst)) ∧
    post = chainFrom H pre (l.map fun o => chain H (o.leg inst)) ∧
    ChainIn H Q Dg.zero (l.map fun o => chain H (o.leg inst)) ∧
    outs = w64 l.length :: (tx.words ++ (market.words ++ (0#64 :: receipt.words)))

def Authorizations (H : Comp) (Q : Asked) (inst pre post : Dg) (outs : List Word) : Prop :=
  OrdersSaid H Q inst pre post outs ∨ PaymentsSaid H Q inst pre post outs

/-- Keep the discriminator tested by the entry program. The nonzero asset
branch signs orders and the zero branch signs a group of payments. -/
theorem ordersBook_selected (hs : IsComp H Q sponge) (mem : Heap) (rec : SRec) (sem : BookSem ordersBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    (assetAt mem ≠ 0#64 → OrdersSaid H Q (dgAt rec.carry 4) (dgAt rec.carry 0) (recAt mem (mem rec.ret).1) ((List.range 14).map (spineWord mem (mem rec.ret).2))) ∧
    (assetAt mem = 0#64 → PaymentsSaid H Q (dgAt rec.carry 4) (dgAt rec.carry 0) (recAt mem (mem rec.ret).1) ((List.range 14).map (spineWord mem (mem rec.ret).2))) := by
  rcases (prove_sembook_sound ordersBook 0 ordersBook_anchors_ok sponge (ordersContracts H Q) (ordersBook_regions hs) mem rec sem entry ok).2 with ⟨nz, ord⟩ | ⟨zero, group⟩
  · obtain ⟨l, ne, size, good, legs, c1, c2, e1, e2⟩ := ord
    refine ⟨fun _ => ⟨txAt mem, poolAt mem, assetAt mem, l, ne, by simpa using size, good, legs, c1, e1, c2, ?_⟩, fun z => (nz z).elim⟩
    rw [e2, BitVec.zero_add]
    rfl
  · obtain ⟨l, ne, good, legs, c1, c2, target, e1, e2⟩ := group
    rw [← target] at good
    refine ⟨fun nz => (nz zero).elim, fun _ => ⟨txAt mem, poolAt mem, paymentReceipt mem, l, ne, good, legs, c1, e1, c2, ?_⟩⟩
    rw [e2, BitVec.zero_add, zero]

/-- An accepted run authorizes its public statement under the selected mode. -/
theorem ordersBook_semantics (hs : IsComp H Q sponge) (mem : Heap) (rec : SRec) (sem : BookSem ordersBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    Authorizations H Q (dgAt rec.carry 4) (dgAt rec.carry 0) (recAt mem (mem rec.ret).1) ((List.range 14).map (spineWord mem (mem rec.ret).2)) := by
  obtain ⟨orders, payments⟩ := ordersBook_selected hs mem rec sem entry ok
  by_cases zero : assetAt mem = 0#64
  · exact .inr (payments zero)
  · exact .inl (orders zero)

/-- **What an owner is sure of.** Unfilled, its account loses the fee and nothing else. Filled, it loses the amount of what it gives and the fee, and has the least it takes or more of
what it gets. The amounts are the signed words of its leg. -/
theorem Filled.Good.takes {inst pool : Dg} {asset : Word} {o : Filled} (g : o.Good H Q inst pool asset) :
    (o.lamports = 0#64 - o.fee ∧ o.tokens = 0#64) ∨
      (o.least.toNat ≤ o.paid.toNat ∧ ((o.sell = 1#64 ∧ o.lamports = o.paid - o.fee ∧ o.tokens = 0#64 - o.amount) ∨
        (o.sell = 0#64 ∧ o.lamports = 0#64 - o.amount - o.fee ∧ o.tokens = o.paid))) := by
  by_cases h : o.paid = 0#64
  · exact .inl (by simp [Filled.lamports, Filled.tokens, h])
  · refine .inr ⟨g.enough h, ?_⟩
    have way := g.way
    have : o.sell = 0#64 ∨ o.sell = 1#64 := by
      rcases (show o.sell.toNat = 0 ∨ o.sell.toNat = 1 by omega) with e | e
      · exact .inl (BitVec.eq_of_toNat_eq e)
      · exact .inr (BitVec.eq_of_toNat_eq e)
    rcases this with e | e
    · exact .inr ⟨e, by simp [Filled.lamports, h, e], by simp [Filled.tokens, h, e]⟩
    · exact .inl ⟨e, by simp [Filled.lamports, h, e], by simp [Filled.tokens, h, e]⟩

#assert_std_axioms step_region_here signedEnd_region signedEntry_region signedOrder_region payment_region ordersBook_regions ordersBook_selected ordersBook_semantics Filled.Good.takes

end PanZk.Zkvm.SolanaSquared.Book
