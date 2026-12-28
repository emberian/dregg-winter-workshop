-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredNoteBox

/-! `ssq-note-box-emit <dir>`: emits `note_box.semstate` (`PanZk.Zkvm.SolanaSquared.NoteBox`). -/

def main (args : List String) : IO Unit := PanZk.Zkvm.SolanaSquared.NoteBox.main args
