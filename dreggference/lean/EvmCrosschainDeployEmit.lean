-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CrosschainDeploy

/-! `evm-crosschain-deploy emit DIR`: `DIR/setup.json` to `DIR/bundle.json` and what proves its batches.
`evm-crosschain-deploy certificate REPOSITORY DIR`: `DIR/voters.json` and `DIR/finalize.json`, a mainnet epoch's voters and one of their certificates, from the
captures in the repository.
`evm-crosschain-deploy run DIR`: the bundle under Jaune, on `DIR/calls.json` and the proof of its first batch. -/

def main : List String → IO UInt32
  | ["epoch-escrow", dir] => Dreggference.Evm.CrosschainDeploy.emitEpochEscrow dir
  | ["emit", dir] => Dreggference.Evm.CrosschainDeploy.emit dir
  | ["certificate", root, dir] => Dreggference.Evm.AlpenglowCertVerifier.writeCapture root dir
  | ["run", dir] => Dreggference.Evm.CrosschainDeploy.run dir
  | _ => do IO.eprintln "usage: evm-crosschain-deploy certificate REPOSITORY DIR | emit DIR | epoch-escrow DIR | run DIR"; return 2
