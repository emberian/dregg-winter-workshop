import Lean.Data.Json
import PanZk.Solana.LatticeSlab
import PanZk.Solana.BankSlab
import PanZk.Solana.BankStep
import PanZk.Solana.FoldJoin

/-!
`panzk-solana-emit OUT_DIR CHANGES_JSON [data N | step | join]`: write the lattice-term circuit for
the image of the funded order's outcome marker in a captured Agave 4.5.0 bank, and its test vector.

Every circuit is a `SlabArxCircuit` written as `SLAX` (`Dsig.Compiler.SlabArx.encode`): AND rows
and the add-rotate-xor blocks running its BLAKE3 and SHA-256 compressions.

* `data N`: only the term circuit and vector of the bank's new image with `N` data bytes
  (`data 131097`: the 131,170-byte SlotHistory image, 2,209 compressions).
* `step`: only `BankStep.stepCircuit` of the bank's whole change table
  (`OUT_DIR/solana_bank_step.slax`) and its vector: the image words, the parent coordinates and
  the bank-hash message words, then Agave's frozen bank hash.
  `Dreggference.Finality.SolanaStep.stepCircuit_step` says what it proves.
* `join`: only the Join program of the bank fold, `FoldJoin.joinCircuit` as `WPRG`
  (`OUT_DIR/solana_fold_join.wprg`, the header `Program::join_from_lean_wprg` reads;
  `FoldJoin.joinCircuit_jact` says what it proves), and `OUT_DIR/solana_fold_join.vec`: a close of
  the captured bank. Its left state is the chain begun at the parent bank hash, its right state the
  bank's run of changes (their number, first and last address, the sum of their lattice
  contributions), its output the chain of one bank ending at Agave's frozen bank hash; the inputs
  are those three states, the selectors, the shared adder, the opened parent vector and the
  message words of both hashes. The emitter refuses to write it unless the states `Fold.dec` reads
  satisfy the equations of `Fold.JAct.close`.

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

/-- Big-endian 32-bit word `j` of `bs`. -/
def beWord (bs : List UInt8) (j : Nat) : Nat :=
  (List.range 4).foldl (fun acc r => acc * 256 + (bs.getD (4 * j + r) 0).toNat) 0

/-- The `Fold.stateWords` words of a state: the listed registers, all others zero. -/
def stateOf (regs : List (Nat × Nat)) : Array Nat :=
  regs.foldl (fun a (i, v) => a.set! i v) (Array.replicate Fold.stateWords 0)

open PanZk.Solana.FoldJoin in
open PanZk.Solana.Fold (tagAt h0At hAt kAt nAt firstAt lastAt accAt) in
/-- `FoldJoin.joinCircuit` and the vector closing the captured bank (see the module doc). `delta`
is the sum of the bank's lattice contributions, `keys` the addresses of its changes in order. -/
def emitJoin (dir : String) (parentInner : List UInt8) (coord delta : Nat → Nat) (keys : List (List UInt8))
    (signatures : Nat) (last frozen : List UInt8) : IO UInt32 := do
  let c := joinCircuit
  IO.FS.writeBinFile s!"{dir}/solana_fold_join.wprg" (PanZk.Zkvm.WordCompile.encodeWordCircuitWprg c)
  let parentRaw : BankSlab.Raw := fun i => ⟨coord i.val % 65536, Nat.mod_lt _ (by decide)⟩
  let parent := sha256 (parentInner ++ serialize parentRaw)
  let hashRegs (at_ : Nat) (bs : List UInt8) := (List.range 8).map fun j => (at_ + j, beWord bs j)
  let left := stateOf ([(tagAt, 1), (kAt, 0)] ++ hashRegs h0At parent ++ hashRegs hAt parent)
  let right := stateOf ([(nAt, keys.length)] ++
    (List.range 8).map (fun j => (firstAt + j, imgWord keys.head! j)) ++
    (List.range 8).map (fun j => (lastAt + j, imgWord keys.getLast! j)) ++
    (List.range 1024).map fun i => (accAt + i, delta i))
  let out := stateOf ([(tagAt, 1), (kAt, 1)] ++ hashRegs h0At parent ++ hashRegs hAt frozen)
  -- The registers `Fold.dec` reads from the three states satisfy the equations of a close.
  let words (s : Array Nat) : List Fold.Word := s.toList.map (BitVec.ofNat 64)
  let a := Fold.dec (words left)
  let b := Fold.dec (words right)
  let t := Fold.dec (words out)
  let sig := UInt64.ofNat signatures
  unless a.banks && !b.banks && !b.active && decide (b.n ≤ 65536) && t.banks && t.h0 == a.h0 &&
      t.k == a.k + 1 && sha256 (parentInner ++ serialize parentRaw) == a.h &&
      bankHash a.h sig last (Fold.plus parentRaw b.acc) == t.h do
    IO.eprintln "the vector's states are not a close of the bank"; return 1
  let openPadded := sha256Pad (parentInner ++ serialize parentRaw)
  let innerPadded := sha256Pad (parent ++ le64 sig ++ last)
  let outerPadded := sha256Pad (sha256 (parent ++ le64 sig ++ last) ++ serialize (Fold.plus parentRaw b.acc))
  let inputs := (List.range Fold.stateWords).flatMap (fun i =>
      [(lW i, left[i]!), (rW i, right[i]!), (oW i, out[i]!)]) ++
    [(fC, 0), (fK, 2 ^ 64 - 1), (fH, 0), (addX, 0), (addY, 1), (addS, 1)] ++
    (List.finRange 1024).map (fun i => (accX i, coord i.val)) ++
    (List.range 528).map (fun j => (openMsg j, beWord openPadded j)) ++
    (List.range 32).map (fun j => (innerMsg bankBase j, beWord innerPadded j)) ++
    (List.range 528).filterMap fun j =>
      if j < 8 then none else some (outerMsg bankBase j, beWord outerPadded j)
  let mut v := u64le inputs.length
  for (k, x) in inputs do v := v ++ u64le k ++ u64le x
  v := v ++ ByteArray.mk frozen.toArray
  IO.FS.writeBinFile s!"{dir}/solana_fold_join.vec" v
  IO.println s!"fold join: {c.numWords} words, {c.andRows.length} rows; close of the bank, {keys.length} changes, {inputs.length} inputs"
  return 0

def main (args : List String) : IO UInt32 := do
  let (dir, path, want, join) ← match args with
    | [dir, path] => pure (dir, path, 101, false)
    | [dir, path, "data", n] => pure (dir, path, n.toNat!, false)
    | [dir, path, "step"] => pure (dir, path, 0, false)
    | [dir, path, "join"] => pure (dir, path, 0, true)
    | _ => IO.eprintln "usage: panzk-solana-emit OUT_DIR CHANGES_JSON [data N | step | join]"; return 2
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
  let mut keys : Array (List UInt8) := #[]
  for r in rows do
    let key ← IO.ofExcept (unhex (← IO.ofExcept (r.getObjValAs? String "key")))
    keys := keys.push key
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
  if join then
    let delta (i : Nat) : Nat := ((child[i]! - (coord i : Int)) % 65536).toNat
    return ← emitJoin dir parentInner coord delta keys.toList signatures last frozen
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
