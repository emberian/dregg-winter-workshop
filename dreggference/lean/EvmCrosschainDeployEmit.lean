-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CrosschainDeploy

/-! `evm-crosschain-deploy emit DIR`: `DIR/setup.json` to `DIR/bundle.json` and what proves its batches.
`evm-crosschain-deploy run DIR`: the bundle under Jaune, on `DIR/calls.json` and the proof of its first batch. -/

def main : List String → IO UInt32
  | ["emit", dir] => Dreggference.Evm.CrosschainDeploy.emit dir
  | ["run", dir] => Dreggference.Evm.CrosschainDeploy.run dir
  | _ => do IO.eprintln "usage: evm-crosschain-deploy emit DIR | run DIR"; return 2
