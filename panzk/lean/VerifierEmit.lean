-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineEmit

/-! `panzk-verifier-emit <dir> <shape dir>..`: `PanZk.Zkvm.TransparentMachine.main`. -/

def main (args : List String) : IO Unit := PanZk.Zkvm.TransparentMachine.main args
