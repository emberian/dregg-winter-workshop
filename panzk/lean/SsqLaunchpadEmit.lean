-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredLaunchpadLeg

def main : List String → IO Unit
  | [dir] => PanZk.Zkvm.SolanaSquared.LaunchpadLeg.emit dir
  | _ => throw (IO.userError "usage: ssq-launchpad-emit <dir>")
