-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Closed

/-! Failed posted calls, with one existing wallet as the only ledger account.
The ordinary run region binds the payer's input through position, touches and
account. Here the wallet is opened *before* the call, not at batch start or
after credit. No write, fee or credit from the attempted run is committed. -/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- For a nonzero exit the four transaction words are instead the pointer to
the failure opening, the number of trees, the old balance and the amount.
The opening holds done, registry, fees/inbox, vault/bond, then the siblings
of the payer from the innermost tree out. Region 42 returns the accounts root.
The step book binds the refund recipient through the deposit and BACK exit. -/
def stuckClaim (payer salt detail : DW) (slot keys exit : W .u64) : SemM DW := do
  let z ← constW 0#64
  let zero : DW := ⟨z,z,z,z⟩
  let one ← constW 1#64
  requireLtW z exit
  let opening := detail.a
  let trees := detail.b
  let old := detail.c
  let amount := detail.d
  let limit ← constW 0x4000000000000000#64
  requireLtW old limit
  requireLtW amount limit
  let total ← old +w amount
  requireLtW total limit
  let (cells, _) ← consReadW keys.toConsPtr
  let (_, came) ← consReadW (← addKW keys 1#64).toConsPtr
  requireEqW came z
  let (lam, _) ← consReadW (← addKW cells 9#64).toConsPtr
  -- account bounds lam below 2^57. Neither addition can wrap.
  requireEqW (← lam +w (← constW feeW)) total
  let data : DW := ⟨← constW emptyData.a, ← constW emptyData.b, ← constW emptyData.c, ← constW emptyData.d⟩
  let place ← hashD zero payer
  let leaf ← chainM place [data, ⟨one,old,z,z⟩, zero, zero, zero]
  let siblings ← addKW opening 6#64
  let accounts ← readD (← callW (← constW 42#64) siblings (← trees -w one) (place.wires ++ leaf.wires))
  let done ← readD opening
  let reg ← readD (← addKW opening 2#64)
  let (fees, inbox) ← consReadW (← addKW opening 4#64).toConsPtr
  let (vault, bond) ← consReadW (← addKW opening 5#64).toConsPtr
  requireLtW vault limit
  requireLtW (← vault +w amount) limit
  let low ← chainM zero [accounts, done, ⟨fees,inbox,z,z⟩]
  let root ← chainM zero [low, reg, ⟨vault,slot,bond,z⟩]
  chainM zero [root, payer, salt, ⟨← constW 11#64, amount, ← constW kCall, z⟩]

#assert_std_axioms stuckClaim

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
