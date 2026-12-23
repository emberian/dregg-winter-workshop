-- SPDX-License-Identifier: AGPL-3.0-or-later
import ClosedWorld.SovereignAgent

/-! `closed-world-agent [DEPTH]`: the search of `ClosedWorld.SovereignAgent`, compiled, with the seeds that receivers use. It fails when the rule is broken within `DEPTH` moves, or when a planted fault is not found. -/

def main (args : List String) : IO Unit :=
  ClosedWorld.SovereignAgent.check ClosedWorld.SovereignAgent.real ((args.head?.bind String.toNat?).getD 7) 8
