import Dsig.Emit.Duplex
import Dsig.Emit.DuplexKatData

/-! # `Dsig.Emit.DuplexKat` — the Lean duplex draws what `dsig_field::duplex::Duplex` draws

`DuplexKatData.katLines` (written by `crates/dsig-field/src/duplex.rs`, test
`duplex_kat_file_is_current`) holds schedules that reach every case of `absorb` and `draw` (a draw
from the start, 17 and 18 draws, a full block then a draw, 17 absorbs, absorbs after a partial read,
several blocks) with the words the Rust duplex drew. The model of `Dsig.Emit.Duplex` runs each
schedule here, at build time, and must draw the same words: this ties the model's bytes to the Rust
duplex's words, which `call_output_eq_turboShake256` does not see.
-/
namespace Dsig.Emit.DuplexKat

open Dsig.Emit Dsig.Emit.Duplex

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def word (s : String) : UInt64 := (s.toList.foldl (fun acc c => 16 * acc + hexVal c) 0).toUInt64

/-- A line as a schedule and the words the Rust side drew. -/
def parse (line : String) : List Op × List UInt64 :=
  (line.splitOn " ").foldr (fun tok (ops, ws) =>
    match tok.splitOn ":" with
    | ["a", w] => (.absorb (word w) :: ops, ws)
    | ["d", w] => (.draw :: ops, word w :: ws)
    | _ => (ops, ws)) ([], [])

/-- The model draws the recorded words on every line, and every line has a draw. -/
def agrees : Bool :=
  katLines.all fun line =>
    let (ops, want) := parse line
    !want.isEmpty && (run ops init).1 == want

#guard katLines.length == 10
#guard agrees

-- A line with every recorded word changed is refused (the check can fail).
#guard
  let (ops, want) := parse (katLines.getD 4 "")
  (run ops init).1 != want.map (· ^^^ 1)

-- Seventeen words do not make one padded block: `absorb_padBlock` needs `|sigma| ≤ 16`.
#guard (absorbByteList (padBlock (List.replicate 17 0)) {} 0).2 != 0

end Dsig.Emit.DuplexKat
