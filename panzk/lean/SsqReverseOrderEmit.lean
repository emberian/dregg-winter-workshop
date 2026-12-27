-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ReverseOrderLeg

def main : List String → IO Unit
  | [dir] => PanZk.Zkvm.ReverseOrderLeg.emit dir
  | _ => throw (IO.userError "usage: ssq-reverse-order-emit <dir>")
