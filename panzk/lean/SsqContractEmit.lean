-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredContract
import PanZk.Zkvm.CanonicalBaseLeg
import PanZk.Zkvm.KernelBountyLeg
import PanZk.Zkvm.SolanaSquaredAgile

/-! `ssq-contract-emit <dir>`: `solana_squared_contract`, one move of a contract with a bounty, which a closing takes in (`PanZk.Zkvm.SolanaSquared.Contract`).
With `--finality <dir>`: five lane-18 SemVM books for canonical Base ETH/USD market finality (`PanZk.Zkvm.CanonicalBaseLeg`).
With `--kernel-bounty <dir>`: four lane-18 SemVM books for `(SLBC, SLRN)` kernel bounty accounts (`PanZk.Zkvm.KernelBountyLeg`).
With `--agile <dir>`: twenty-region lane-18 SemVM book for sharded `.zolean` agile verifiers (`PanZk.Zkvm.SolanaSquared.Agile`). -/

def main : List String → IO Unit
  | ["--finality", dir] => PanZk.Zkvm.CanonicalBaseLeg.emit dir
  | ["--kernel-bounty", dir] => PanZk.Zkvm.KernelBountyLeg.emit dir
  | ["--agile", dir] => PanZk.Zkvm.SolanaSquared.Agile.emit dir
  | args => PanZk.Zkvm.SolanaSquared.Contract.main args
