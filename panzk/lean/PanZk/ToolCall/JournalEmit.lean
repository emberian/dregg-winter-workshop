import PanZk.ToolCall.JournalCell
import PanZk.Zkvm.CycleTab

/-! Write the agent's journal class as the cycle registers it: `tool_journal.wprog`
(`JournalCell.cls.circuit` as `WPRG` v1) and `tool_journal.ports` (`JournalCell.cls.ports` as
`WPRT` v3). The bytes are written only when the written bytes decode to a circuit of the same
counters. Run from panzk/lean: `lake exe panzk-tool-journal-emit ../crates/panzk-zkvm/artifacts`;
`scripts/emit-all` writes the two files (job `panzk/tool-journal`). -/

open PanZk.ToolCall.JournalCell PanZk.Zkvm.WordCompile

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the artifacts directory")
  let c := cls.circuit
  IO.println s!"tool journal step: {c.numWords} words, {c.andRows.length} and rows, {c.mulRows.length} mul rows, output offset {c.outputOffset}"
  let bytes := encodeWordCircuitWprg c
  match decodeWordCircuitWprg bytes with
  | .ok d =>
    if d.numWords != c.numWords || d.andRows.length != c.andRows.length ||
        d.mulRows.length != c.mulRows.length || d.outputOffset != c.outputOffset then
      throw (IO.userError "tool_journal.wprog does not decode to the circuit")
  | .error _ => throw (IO.userError "tool_journal.wprog does not decode")
  IO.FS.writeBinFile s!"{dir}/tool_journal.wprog" bytes
  IO.FS.writeBinFile s!"{dir}/tool_journal.ports" (PanZk.Zkvm.CycleTab.encodePorts cls.ports)
  IO.println s!"wrote {bytes.size} bytes"
