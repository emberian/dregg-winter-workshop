-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredContract
import PanZk.Zkvm.KernelBountyLeg

/-! `ssq-contract-emit <dir>`: `solana_squared_contract`, one move of a contract with a bounty, which a closing takes in (`PanZk.Zkvm.SolanaSquared.Contract`).
With `--kernel-bounty <dir>`: two lane-18 SemVM books for `(SLBC, SLRN)` kernel bounty accounts (`PanZk.Zkvm.KernelBountyLeg`). -/

def main : List String → IO Unit
  | ["--kernel-bounty", dir] => PanZk.Zkvm.KernelBountyLeg.emit dir
  | args => PanZk.Zkvm.SolanaSquared.Contract.main args
