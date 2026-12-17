import Lean.Data.Json
import PanZk.Solana.LatticeSlab

/-!
`panzk-solana-emit OUT_DIR CHANGES_JSON`: write the lattice-term circuit for the image of the
funded order's outcome marker in a captured Agave 4.5.0 bank, and its test vector.

* `OUT_DIR/solana_lattice_term_174.slbc`: `encodeSlabCircuitSlbc (termCircuit 174)`
  (`LatticeSlab.termCircuit_sound` says what it proves).
* `OUT_DIR/solana_lattice_term_174.vec`: little-endian `u64`s: the number of input words, then
  `(word index, value)` per input word (the image words and the accumulator's input), then the
  2048 public words (the parent bank's lattice vector and the vector after adding the image's
  lattice hash, computed by `Blake3.lattice`).

`CHANGES_JSON` is `consensus/agave/changes.json.gz` decompressed: banks of a private Agave 4.5.0
chain. The image is the new side of the change in `fill.json` whose data is 101 bytes.
-/

open Lean (Json)
open PanZk.Solana PanZk.Solana.LatticeSlab
open Dsig.Compiler.SlabCircuit (encodeSlabCircuitSlbc)

def hexByte (a b : Char) : Except String UInt8 := do
  let d (c : Char) : Except String Nat :=
    if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
    else throw s!"bad hex digit {c}"
  return UInt8.ofNat (16 * (← d a) + (← d b))

def unhex (s : String) : Except String (List UInt8) :=
  let rec go : List Char → Except String (List UInt8)
    | a :: b :: rest => do return (← hexByte a b) :: (← go rest)
    | [] => pure []
    | _ => throw "odd hex length"
  go s.toList

def account (j : Json) : Except String Account := do
  let data ← unhex (← j.getObjValAs? String "data")
  let lamports ← j.getObjValAs? Nat "lamports"
  let exec ← j.getObjValAs? Bool "executable"
  let owner ← unhex (← j.getObjValAs? String "owner")
  return ⟨UInt64.ofNat lamports, data, exec, owner⟩

def u64le (x : Nat) : ByteArray := ByteArray.mk ((leBytes 8 x).toArray)

def main (args : List String) : IO UInt32 := do
  let [dir, path] := args | IO.eprintln "usage: panzk-solana-emit OUT_DIR CHANGES_JSON"; return 2
  let len := 174
  IO.FS.writeBinFile s!"{dir}/solana_lattice_term_{len}.slbc" (encodeSlabCircuitSlbc (termCircuit len))
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let bank ← IO.ofExcept (j.getObjVal? "fill.json")
  let rows ← IO.ofExcept (bank.getObjValAs? (Array Json) "changes")
  let mut found : Option (List UInt8) := none
  for r in rows do
    if let .ok n := r.getObjVal? "new" then
      if let .ok a := account n then
        if a.data.length == 101 then
          let key ← IO.ofExcept (unhex (← IO.ofExcept (r.getObjValAs? String "key")))
          found := some (image key a)
  let some img := found | IO.eprintln "no 101-byte image"; return 1
  unless img.length == len do IO.eprintln s!"image length {img.length}"; return 1
  let raw ← IO.ofExcept (unhex (← IO.ofExcept (bank.getObjValAs? String "parent_raw")))
  unless raw.length == 2048 do IO.eprintln "parent_raw length"; return 1
  let coord (i : Nat) : Nat := (raw.getD (2 * i) 0).toNat + 256 * (raw.getD (2 * i + 1) 0).toNat
  let word (j : Nat) : Nat :=
    (List.range 4).foldr (fun r acc => (img.getD (4 * j + r) 0).toNat + 256 * acc) 0 |> (· % 2 ^ 32)
  let ib := imageBase 0
  let full := (List.range (len / 4)).map fun j => (ib + j, word j)
  let partialWord := if len % 4 = 0 then [(ib + len / 4, 0), (ib + len / 4 + 1, 0)]
    else [(ib + len / 4 + 1, word (len / 4))]
  let accIn := (List.range 1024).map fun i => (termWords len + i, coord i)
  let inputs := full ++ partialWord ++ accIn
  let after := (List.range 1024).map fun i =>
    if h : i < 1024 then (coord i + (Blake3.lattice img ⟨i, h⟩).val) % 65536 else 0
  let mut out := u64le inputs.length
  for (k, v) in inputs do out := out ++ u64le k ++ u64le v
  for i in List.range 1024 do out := out ++ u64le (coord i)
  for v in after do out := out ++ u64le v
  IO.FS.writeBinFile s!"{dir}/solana_lattice_term_{len}.vec" out
  IO.println s!"term circuit: {(termCircuit len).numWords} words, {(termCircuit len).andRows.length} rows; {inputs.length} inputs"
  return 0
