-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.ConcreteSecurity.SolanaOpening

/-!
# The opening parameters of the EVM verifier's tiers, read from the kernel-checked rows

`tierParams` takes every tier's rate, query counts and grinding from the rows of
`Dsig.ConcreteSecurity.SolanaOpening` (`rows_check`: each count meets its tier's target and one
query fewer does not), so the commitment contract (`KeccakSlabPcs`) and the constraint contracts
(`KeccakSlabVerifier`) carry no count of their own.
-/

namespace Dreggference.Evm.KeccakSlab

open Dsig.ConcreteSecurity.SolanaOpening

/-- The rows of the `Ext3`-layout tiers by tag (`SolanaSecurityTier`). -/
def tierRows : List (Nat × List Row) :=
  [(1, everyday80Rows), (3, evmUnique80Rows), (4, evmJohnson128Rows), (5, evmJohnson106Rows)]

/-- `(tier, log_inv_rate, queries at even code_word_vars, at odd, pow_bits)` of the `Ext3`-layout
tiers. -/
def tierParams : List (Nat × Nat × Nat × Nat × Nat) :=
  tierRows.map fun (tier, rows) =>
    let at_ := fun parity => ((rows.find? fun r => r.codeVars % 2 == parity).map Row.queries).getD 0
    ((rows.head?.map fun r => (tier, r.logInvRate, at_ 0, at_ 1, r.powBits)).getD (tier, 0, 0, 0, 0))

-- A tier's rows agree on rate and grinding, and on the count at each parity of the size; every
-- count fits the byte the contracts give it.
#guard (tierRows.zip tierParams).all fun ((_, rows), (_, lir, qe, qo, pow)) => rows.all fun r =>
  r.logInvRate == lir && r.powBits == pow && r.queries == (if r.codeVars % 2 = 0 then qe else qo) &&
    0 < r.queries && r.queries < 256

end Dreggference.Evm.KeccakSlab
