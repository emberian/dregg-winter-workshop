import Lean.Data.Json
import PanZk.Solana.LatticeSlab
import PanZk.Solana.BankSlab
import PanZk.Solana.BankStep

/-!
`panzk-solana-emit OUT_DIR CHANGES_JSON [data N | step]`: write the lattice-term circuit for the
image of the funded order's outcome marker in a captured Agave 4.5.0 bank, and its test vector.

Every circuit is a `SlabArxCircuit` written as `SLAX` (`Dsig.Compiler.SlabArx.encode`): AND rows
and the add-rotate-xor blocks running its BLAKE3 and SHA-256 compressions.

* `data N`: only the term circuit and vector of the bank's new image with `N` data bytes
  (`data 131097`: the 131,170-byte SlotHistory image, 2,209 compressions).
* `step`: only `BankStep.stepCircuit` of the bank's whole change table
  (`OUT_DIR/solana_bank_step.slax`) and its vector: the image words, the parent coordinates and
  the bank-hash message words, then Agave's frozen bank hash.
  `Dreggference.Finality.SolanaStep.stepCircuit_step` says what it proves.

The two large circuits are written for measurement and not committed
(`panzk-zkvm/tests/solana_lattice_term.rs`, the ignored tests).

* `OUT_DIR/solana_lattice_term_174.slax`: `termCircuit 174` (`LatticeSlab.termCircuit_sound`
  says what it proves).
* `OUT_DIR/solana_bank_hash.slax`: `BankSlab.bankCircuit` (`bankCircuit_sound`), and
  `OUT_DIR/solana_bank_hash.vec`: its input words, then the 32-byte bank hash. The vector is the
  whole bank: the child's lattice vector is the parent's plus the lattice hash of all 20 changed
  images (11 accounts, both SlotHistory images of 131,170 bytes included) computed by the Lean
  specification, and the emitter refuses to write it unless `bankHash` of that vector, the parent
  bank hash, the signature count and the last blockhash equals the bank hash Agave froze.
* `OUT_DIR/solana_lattice_term_174.vec`: little-endian `u64`s: the number of input words, then
  `(word index, value)` per input word (the image words and the accumulator's input), then the
  2048 public words (the parent bank's lattice vector and the vector after adding the image's
  lattice hash, computed by `Blake3.lattice`).

`CHANGES_JSON` is `consensus/agave/changes.json.gz` decompressed: banks of a private Agave 4.5.0
chain. The image is the new side of the change in `fill.json` whose data is 101 bytes.
-/

open Lean (Json)
open PanZk.Solana PanZk.Solana.LatticeSlab
open Dsig.Compiler.SlabArx (SlabArxCircuit)
open PanZk.Solana.BankSlab (bankCircuit bankAcc serialize bankHash le64 innerMsg outerMsg)
open PanZk.Passkey (sha256 sha256Pad)

/-- Words, AND rows and compression instances of a circuit, for the emitter's report. -/
def Dsig.Compiler.SlabArx.SlabArxCircuit.stats (c : SlabArxCircuit) : String :=
  s!"{c.base.numWords} words, {c.base.andRows.length} rows, " ++
    s!"{(c.arx.map fun b => b.instances.length).sum} compressions"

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

/-- All 1024 coordinates of `Blake3.lattice img`, hashing the image once: the emitter's fast
path for large images. The bank vector it produces is accepted only if the specification's
`bankHash` of it equals Agave's frozen bank hash. -/
def latticeAll (img : List UInt8) : Array Nat :=
  let o := Blake3.rootOutput img
  let blocks := ((List.range 32).map o.root).toArray
  ((List.range 1024).map fun i =>
    let x := (blocks[i / 32]!)[(i % 32) / 2]!
    (x.toNat >>> (16 * (i % 2))) % 65536).toArray

def u64le (x : Nat) : ByteArray := ByteArray.mk ((leBytes 8 x).toArray)

/-- Write `termCircuit len` and its vector for `img` added to the bank's parent vector. -/
def emitTerm (dir : String) (img : List UInt8) (coord : Nat → Nat) : IO Unit := do
  let len := img.length
  let c := termCircuit len
  IO.FS.writeBinFile s!"{dir}/solana_lattice_term_{len}.slax" (Dsig.Compiler.SlabArx.encode c)
  let word (j : Nat) : Nat :=
    (List.range 4).foldr (fun r acc => (img.getD (4 * j + r) 0).toNat + 256 * acc) 0 |> (· % 2 ^ 32)
  let ib := imageBase 0
  let full := (List.range (len / 4)).map fun j => (ib + j, word j)
  let partialWord := if len % 4 = 0 then [(ib + len / 4, 0), (ib + len / 4 + 1, 0)]
    else [(ib + len / 4 + 1, word (len / 4))]
  let accIn := (List.range 1024).map fun i => (termWords len + i, coord i)
  let inputs := full ++ partialWord ++ accIn
  let v := latticeAll img
  let mut out := u64le inputs.length
  for (k, x) in inputs do out := out ++ u64le k ++ u64le x
  for i in List.range 1024 do out := out ++ u64le (coord i)
  for i in List.range 1024 do out := out ++ u64le ((coord i + v[i]!) % 65536)
  IO.FS.writeBinFile s!"{dir}/solana_lattice_term_{len}.vec" out
  IO.println s!"term circuit, {len}-byte image: {c.stats}; {inputs.length} inputs"

/-- Little-endian 32-bit message word `j` of `img` (zero past its end). -/
def imgWord (img : List UInt8) (j : Nat) : Nat :=
  (List.range 4).foldr (fun r acc => (img.getD (4 * j + r) 0).toNat + 256 * acc) 0 % 2 ^ 32

/-- The words a term at base `b` reads from its image: its full words and its masked last word. -/
def imageInputs (img : List UInt8) (b : Nat) : List (Nat × Nat) :=
  let len := img.length
  let ib := imageBase b
  (List.range (len / 4)).map (fun j => (ib + j, imgWord img j)) ++
    (if len % 4 = 0 then [(ib + len / 4, 0), (ib + len / 4 + 1, 0)]
     else [(ib + len / 4 + 1, imgWord img (len / 4))])

/-- `BankStep.stepCircuit` of the whole bank, and its vector: the image words, the parent
coordinates, the inner and outer message words of the bank hash, then Agave's frozen bank hash. -/
def emitStep (dir : String) (table : List (Option (List UInt8) × Option (List UInt8))) (coord : Nat → Nat)
    (innerPadded outerPadded frozen : List UInt8) : IO Unit := do
  let shape : List BankStep.Change := table.map fun (o, n) =>
    let diff := match o, n with
      | some x, some y => ((List.range ((x.length + 3) / 4)).find? fun j => imgWord x j != imgWord y j).getD 0
      | _, _ => 0
    ⟨o.map List.length, n.map List.length, diff⟩
  let c := BankStep.stepCircuit shape
  IO.FS.writeBinFile s!"{dir}/solana_bank_step.slax" (Dsig.Compiler.SlabArx.encode c)
  let placed := BankStep.place shape BankStep.changesBase
  let images := (placed.zip table).flatMap fun (p, o, n) =>
    (match p.old, o with | some (_, b), some x => imageInputs x b | _, _ => []) ++
    (match p.new, n with | some (_, b), some y => imageInputs y b | _, _ => [])
  let parent := (List.range 1024).map fun i => (BankSlab.bankWords + i, coord i)
  let be (bs : List UInt8) (j : Nat) : Nat :=
    (List.range 4).foldl (fun acc r => acc * 256 + (bs.getD (4 * j + r) 0).toNat) 0
  let innerWords := (List.range 32).map fun j => (innerMsg 0 j, be innerPadded j)
  let outerWords := (List.range 528).filterMap fun j =>
    if j < 8 then none else some (outerMsg 0 j, be outerPadded j)
  let inputs := images ++ parent ++ innerWords ++ outerWords
  let mut out := u64le inputs.length
  for (k, v) in inputs do out := out ++ u64le k ++ u64le v
  out := out ++ ByteArray.mk frozen.toArray
  IO.FS.writeBinFile s!"{dir}/solana_bank_step.vec" out
  IO.println s!"bank step: {shape.length} changes, {c.stats}, {inputs.length} inputs"

def main (args : List String) : IO UInt32 := do
  let (dir, path, want) ← match args with
    | [dir, path] => pure (dir, path, 101)
    | [dir, path, "data", n] => pure (dir, path, n.toNat!)
    | [dir, path, "step"] => pure (dir, path, 0)
    | _ => IO.eprintln "usage: panzk-solana-emit OUT_DIR CHANGES_JSON [data N | step]"; return 2
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let bank ← IO.ofExcept (j.getObjVal? "fill.json")
  let rows ← IO.ofExcept (bank.getObjValAs? (Array Json) "changes")
  let mut found : Option (List UInt8) := none
  for r in rows do
    if let .ok n := r.getObjVal? "new" then
      if let .ok a := account n then
        if a.data.length == want then
          let key ← IO.ofExcept (unhex (← IO.ofExcept (r.getObjValAs? String "key")))
          found := some (image key a)
  let raw ← IO.ofExcept (unhex (← IO.ofExcept (bank.getObjValAs? String "parent_raw")))
  unless raw.length == 2048 do IO.eprintln "parent_raw length"; return 1
  let coord (i : Nat) : Nat := (raw.getD (2 * i) 0).toNat + 256 * (raw.getD (2 * i + 1) 0).toNat
  if want != 0 then
    let some img := found | IO.eprintln s!"no new image with {want} data bytes"; return 1
    emitTerm dir img coord
    unless want == 101 do return 0
  -- The whole bank.
  let mut child : Array Int := (List.range 1024).map (fun i => (coord i : Int)) |>.toArray
  let mut images := 0
  let mut table : Array (Option (List UInt8) × Option (List UInt8)) := #[]
  for r in rows do
    let key ← IO.ofExcept (unhex (← IO.ofExcept (r.getObjValAs? String "key")))
    let mut sides : Array (Option (List UInt8)) := #[]
    for (side, sign) in [("old", (-1 : Int)), ("new", 1)] do
      let mut img : Option (List UInt8) := none
      if let .ok v := r.getObjVal? side then
        if let .ok a := account v then
          images := images + 1
          img := some (image key a)
          let v := latticeAll (image key a)
          for i in List.range 1024 do
            child := child.set! i (child[i]! + sign * (v[i]! : Int))
      sides := sides.push img
    table := table.push (sides[0]!, sides[1]!)
  let raw : BankSlab.Raw := fun i => ⟨(child[i.val]! % 65536).toNat, by omega⟩
  let parentInner ← IO.ofExcept (unhex (← IO.ofExcept (bank.getObjValAs? String "parent_inner")))
  let parentRaw : BankSlab.Raw := fun i => ⟨coord i.val % 65536, Nat.mod_lt _ (by decide)⟩
  let parent := sha256 (parentInner ++ serialize parentRaw)
  let signatures ← IO.ofExcept (bank.getObjValAs? Nat "signatures")
  let last ← IO.ofExcept (unhex (← IO.ofExcept (bank.getObjValAs? String "last")))
  let frozen ← IO.ofExcept (unhex (← IO.ofExcept (bank.getObjValAs? String "bank")))
  let computed := bankHash parent (UInt64.ofNat signatures) last raw
  unless computed == frozen do
    IO.eprintln s!"bank hash differs from Agave's: {Blake3.hex computed} vs {Blake3.hex frozen}"; return 1
  let innerPadded := sha256Pad (parent ++ le64 (UInt64.ofNat signatures) ++ last)
  let outerPadded := sha256Pad (sha256 (parent ++ le64 (UInt64.ofNat signatures) ++ last) ++ serialize raw)
  if want == 0 then
    emitStep dir table.toList coord innerPadded outerPadded frozen
    return 0
  IO.FS.writeBinFile s!"{dir}/solana_bank_hash.slax" (Dsig.Compiler.SlabArx.encode bankCircuit)
  let be (bs : List UInt8) (j : Nat) : Nat :=
    (List.range 4).foldl (fun acc r => acc * 256 + (bs.getD (4 * j + r) 0).toNat) 0
  let innerWords := (List.range 32).map fun j => (innerMsg 0 j, be innerPadded j)
  let outerWords := (List.range 528).filterMap fun j =>
    if j < 8 then none else some (outerMsg 0 j, be outerPadded j)
  let accWords := (List.range 1024).map fun i =>
    if h : i < 1024 then (bankAcc ⟨i, h⟩, (raw ⟨i, h⟩).val) else (0, 0)
  let bankInputs := innerWords ++ outerWords ++ accWords
  let mut bout := u64le bankInputs.length
  for (k, v) in bankInputs do bout := bout ++ u64le k ++ u64le v
  bout := bout ++ ByteArray.mk frozen.toArray
  IO.FS.writeBinFile s!"{dir}/solana_bank_hash.vec" bout
  IO.println s!"bank: {images} images, Agave's bank hash {Blake3.hex frozen} reproduced; circuit {bankCircuit.stats}"
  return 0
