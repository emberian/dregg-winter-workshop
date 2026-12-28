-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SignedOrders

/-!
# A separate orders book for public trade receipts

The installed book takes a transaction as input. Here the same lanes that
check signatures and charge owners also rebuild that transaction. They fold
the actual signed messages into a counted salt and the corresponding owner
keys into the step transaction, followed by the venue. A salt hint lets the
two folds run together. The entry excludes payments and the end still returns
the usual fourteen words, including the digest of venue slips.

This program has its own identity. The sequence is a context word supplied
by the caller. Matching it to a batch and admitting this program under a
closing key are separate obligations.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.OrderReceipt

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-- Little-endian `ssq-ord1`. -/
def domain : Word := 0x3164726f2d717373#64

def header (seq n : Word) : Dg := ⟨seq, domain, n, 0#64⟩

def ids (H : Comp) (inst pool : Dg) (asset : Word) (os : List Filled) : List Dg :=
  os.map fun o => chain H (o.blocks inst pool asset)

def saltBlocks (seq : Word) (orders : List Dg) : List Dg :=
  header seq (w64 orders.length) :: orders

/-- The no-exit, no-write case of `step::tx_of`. -/
def txBlocks (H : Comp) (salt pool : Dg) (owners : List Dg) : List Dg :=
  H salt (owed H []) :: (owners ++ [pool])

def seqAt (mem : Heap) := (mem 4#64).2
def saltAt (mem : Heap) := recAt mem 6#64

/-- Cells 0..5 are the ordinary header, including the sequence in cell
4's second word. Cells 6..7 hold the checked salt. Records start at 8. -/
def entryProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let inst : DW := dwAt 6
  let zero ← constW 0#64
  let three ← constW 3#64
  let four ← constW 4#64
  let five ← constW 5#64
  let six ← constW 6#64
  let eight ← constW 8#64
  let tag ← constW domain
  let (asset, seq) ← consReadW four.toConsPtr
  let (p, n) ← consReadW five.toConsPtr
  requireLtW zero asset
  requireEqW p eight
  requireLtW zero n
  requireLeW n eight
  let salt ← readD six
  let z : DW := ⟨zero, zero, zero, zero⟩
  let msgs ← hashD z ⟨seq, tag, n, zero⟩
  let seed ← hashD salt z
  let keys ← hashD z seed
  callW three p n (pre.wires ++ inst.wires ++ z.wires ++ [zero] ++ msgs.wires ++ keys.wires)

/-- Same 14-cell records as `signedOrderProg`. Keep its thirteen carry
words in place, then carry the two digests. The signature and the receipt
use the very same wire `m`, including the signed optional limit. -/
def orderProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let inst : DW := dwAt 6
  let fills : DW := dwAt 10
  let cnt ← carryInW 12
  let msgs : DW := dwAt 15
  let keys : DW := dwAt 19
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
  let msgs' ← hashD msgs m
  let keys' ← hashD keys key
  let cnt' ← cnt +w one
  let n' ← n -w one
  let carry := acc'.wires ++ inst.wires ++ fills'.wires ++ [cnt']
  let more ← neZeroW n'
  let r ← withGuard more (do
    let three ← constW 3#64
    let p' ← addKW p 14#64
    callNextW three p' n' (carry ++ msgs'.wires ++ keys'.wires))
  let done ← ~w more
  let e ← withGuard done (do
    let six ← constW 6#64
    let hint ← readD six
    sameD msgs' hint
    let digest ← hashD keys' pool
    sameD digest tx
    callW four zero zero carry)
  muxW more r e

def entrySrc := SemM.regionC 0 "ssq_order_receipt" 1 8 entryProg
def orderSrc := SemM.regionC 3 "ssq_receipt_item" 1 21 orderProg

def book : SemBook where
  name := "solana_squared_order_receipt"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [entrySrc, climbSrc, sigSrc, orderSrc, signedEndSrc]

end PanZk.Zkvm.SolanaSquared.Book.OrderReceipt
