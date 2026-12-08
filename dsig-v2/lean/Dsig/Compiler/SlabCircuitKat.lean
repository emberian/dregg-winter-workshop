import Dsig.Compiler.SlabCircuitCodec

/-!
# `Dsig.Compiler.SlabCircuitKat` — cross-implementation vectors for the `SLBC` loader

`slbcKatText` is the file `crates/dsig-slab/tests/descriptors/slbc_codec_kat.txt`. The Rust
loader (`dsig_slab::slab_circuit::LoadedSlabCircuit`) is tested against it
(`crates/dsig-slab/tests/slbc_codec_kat.rs`). For each circuit the file holds

* `slbc`: the bytes of `encodeSlabCircuitSlbc`;
* `flip01`, `flip80`: for each byte position, whether `decodeSlabCircuitSlbc` accepts the bytes
  with that byte xored by the mask;
* `cut`: for each strict prefix length, whether `decodeSlabCircuitSlbc` accepts the prefix;
* `vec`: public words, a witness, and whether `SlabCircuit.Sat` holds, decided here.

The circuits are the two codec samples of `SlabCircuitCodec` and `katBlockCircuit`, a
satisfiable circuit with a block whose template has an index reference and a read.
-/

namespace Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## `Sat` is decidable -/

instance (row : SlabAndRow) (w : Nat → BitVec 64) : Decidable (row.Sat w) := by
  delta SlabAndRow.Sat; infer_instance

instance (row : SlabMul64Row) (w : Nat → BitVec 64) : Decidable (row.Sat w) := by
  delta SlabMul64Row.Sat; infer_instance

/-- The part of `ShoutReadRow.Sat` that follows the table lookup. -/
def ShoutReadRow.SatAt (decl : ShoutTableDecl) (rd : ShoutReadRow) (w : Nat → BitVec 64) : Prop :=
  rd.vals.length = decl.tupleWords ∧
    (rd.addr.eval w).toNat < 2 ^ decl.addrBits ∧
    ∀ (j : Nat) (hj : j < rd.vals.length),
      (rd.vals[j]'hj).eval w = decl.entryWord w (rd.addr.eval w).toNat j

instance (decl : ShoutTableDecl) (rd : ShoutReadRow) (w : Nat → BitVec 64) :
    Decidable (rd.SatAt decl w) := by
  delta ShoutReadRow.SatAt; infer_instance

instance (tables : List ShoutTableDecl) (rd : ShoutReadRow) (w : Nat → BitVec 64) :
    Decidable (rd.Sat tables w) :=
  match h : tables[rd.tableId]? with
  | none => isFalse (fun ⟨_, hd, _⟩ => by rw [h] at hd; cases hd)
  | some decl =>
    if hrest : rd.SatAt decl w then isTrue ⟨decl, h, hrest⟩
    else isFalse (fun ⟨d, hd, hr⟩ => by
      rw [h] at hd
      cases hd
      exact hrest hr)

instance (c : SlabCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    Decidable (c.Sat pubIo w) := by
  delta SlabCircuit.Sat; infer_instance

/-! ## A satisfiable circuit with a block -/

/-- Two instances of `w (1 + r) &&& (3 + r) = w (3 + r)`, each reading `w (3 + r)` back from the
witness slice `w 5, w 6` at address `(3 + r) >>> 2`, next to the flat row `w 0 &&& w 7 = w 7`. -/
def katBlockCircuit : SlabCircuit where
  numWords := 8
  pubIoWords := [0]
  andRows := [⟨.word 0, .word 7, .word 7⟩]
  shoutTables := [⟨1, 1, .witnessSlice 5⟩]
  blocks := [⟨2, 3, [.affine 1 1, .index, .affine 3 1],
    [⟨.word 0, .word 1, .word 2⟩], [⟨0, .shift 1 (.srl 2), [.word 2]⟩]⟩]

theorem katBlockCircuit_fits : katBlockCircuit.FitsU32 := by decide

theorem katBlockCircuit_roundtrip :
    decodeSlabCircuitSlbc (encodeSlabCircuitSlbc katBlockCircuit) = some katBlockCircuit :=
  decodeSlabCircuitSlbc_encode _ katBlockCircuit_fits

/-! ## Vectors -/

/-- A witness given by its first words; every later word is `0`. -/
def assignOf (ws : List (BitVec 64)) : Nat → BitVec 64 := fun i => ws.getD i 0#64

structure KatCase where
  name : String
  circuit : SlabCircuit
  /-- `(pubIo, witness)` pairs; each witness has `circuit.numWords` words. -/
  vectors : List (List (BitVec 64) × List (BitVec 64))

def codecSamplePub : List (BitVec 64) := [1#64, 5#64]
def codecSampleWitness : List (BitVec 64) := [1#64, 5#64, 5#64, 0#64, 9#64, 1#64, 3#64, 4#64]

def katBlockPub : List (BitVec 64) := [9#64]
def katBlockWitness : List (BitVec 64) := [9#64, 15#64, 12#64, 3#64, 4#64, 3#64, 4#64, 1#64]

theorem codecSampleCircuit_kat_sat :
    codecSampleCircuit.Sat codecSamplePub (assignOf codecSampleWitness) := by decide

theorem katBlockCircuit_kat_sat :
    katBlockCircuit.Sat katBlockPub (assignOf katBlockWitness) := by decide

def katCases : List KatCase :=
  [ { name := "codec_sample"
      circuit := codecSampleCircuit
      vectors :=
        [ (codecSamplePub, codecSampleWitness),
          -- AND row, multiplication row, read value, read address, public word.
          (codecSamplePub, codecSampleWitness.set 2 4#64),
          (codecSamplePub, codecSampleWitness.set 3 1#64),
          (codecSamplePub, codecSampleWitness.set 6 2#64),
          (codecSamplePub, codecSampleWitness.set 5 2#64),
          ([1#64, 4#64], codecSampleWitness) ] },
    { name := "codec_sample_blocked"
      circuit := codecSampleBlocked
      vectors := [(codecSamplePub, codecSampleWitness)] },
    { name := "kat_block"
      circuit := katBlockCircuit
      vectors :=
        [ (katBlockPub, katBlockWitness),
          -- Block AND row of instance 0, block read of instance 1, flat row.
          (katBlockPub, katBlockWitness.set 3 2#64),
          (katBlockPub, katBlockWitness.set 6 5#64),
          (katBlockPub, katBlockWitness.set 7 2#64) ] } ]

/-! ## Rendering -/

def hexDigitChar (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

def hexOfBytes (bs : ByteArray) : String :=
  bs.data.foldl (fun s b => (s.push (hexDigitChar (b.toNat / 16))).push (hexDigitChar (b.toNat % 16))) ""

def bitChar (b : Bool) : Char := if b then '1' else '0'

/-- For each position, whether the decoder accepts `bs` with that byte xored by `mask`. -/
def flipAccepted (bs : ByteArray) (mask : UInt8) : String :=
  (List.range bs.size).foldl
    (fun s i => s.push (bitChar (decodeSlabCircuitSlbc (bs.set! i (bs.get! i ^^^ mask))).isSome)) ""

/-- For each strict prefix length, whether the decoder accepts that prefix. -/
def cutAccepted (bs : ByteArray) : String :=
  (List.range bs.size).foldl
    (fun s n => s.push (bitChar (decodeSlabCircuitSlbc (bs.extract 0 n)).isSome)) ""

def renderWords (ws : List (BitVec 64)) : String :=
  if ws.isEmpty then "-" else ",".intercalate (ws.map fun w => toString w.toNat)

def KatCase.render (k : KatCase) : List String :=
  let bytes := encodeSlabCircuitSlbc k.circuit
  [s!"case {k.name}", s!"slbc {hexOfBytes bytes}", s!"flip01 {flipAccepted bytes 1}",
    s!"flip80 {flipAccepted bytes 128}", s!"cut {cutAccepted bytes}"] ++
  k.vectors.map (fun v =>
    let sat := decide (k.circuit.Sat v.1 (assignOf v.2))
    s!"vec {bitChar sat} {renderWords v.1} {renderWords v.2}") ++
  ["end"]

def slbcKatText : String :=
  "\n".intercalate ("slbc-kat v1" :: katCases.flatMap KatCase.render) ++ "\n"

/-- The KAT file, by name, for `crates/dsig-slab/tests/descriptors`. -/
def slbcKatArtifacts : List (String × ByteArray) :=
  [("slbc_codec_kat.txt", slbcKatText.toUTF8)]

end Dsig.Compiler.SlabCircuit
