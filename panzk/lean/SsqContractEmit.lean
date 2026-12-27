-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredContract

/-! `ssq-contract-emit <dir>`: `solana_squared_contract`, one move of a contract with a bounty, which a closing takes in (`PanZk.Zkvm.SolanaSquared.Contract`). -/

def main (args : List String) : IO Unit := PanZk.Zkvm.SolanaSquared.Contract.main args
