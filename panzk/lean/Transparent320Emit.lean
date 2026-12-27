-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Transparent320Emit

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: panzk-transparent320-emit DIR")
  PanZk.Zkvm.Transparent320.emit dir
