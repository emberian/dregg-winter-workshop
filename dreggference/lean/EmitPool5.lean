-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3LocalLink
import Dreggference.Evm.ExitP

/-- Invoke the same linkers that Lake compiled and checked, without rewriting sources. -/
def main : List String → IO Unit
  | ["s03", out] =>
    Dreggference.Evm.P3LocalLink.emit [out, "Dreggference/Evm/P3LocalLink.tape"]
  | ["s03-sepolia", out] =>
    Dreggference.Evm.P3LocalLink.emit [out, "Dreggference/Evm/P3LocalLink.tape"]
      Dreggference.Evm.P3LocalLink.linkSepolia
  | ["exit", plan, out, graph] =>
    Dreggference.Evm.ExitP.emit [plan, out, graph]
  | _ => throw (IO.userError "expected s03 DIR, s03-sepolia DIR or exit PLAN DIR GRAPH")
