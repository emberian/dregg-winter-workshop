import PanZk.HashCost

/-!
`panzk-hash-cost-emit OUT_DIR [N ...]`: for each `N` (default `16 64 256`) write the bench
circuits of `PanZk.HashCost` and their vectors, which `panzk-zkvm/tests/hash_cost.rs` loads from
`HASH_COST_DIR` to measure the marginal prover cost of one compression. The circuits run to tens of
megabytes and are not committed.

* `OUT_DIR/hash_cost_{blake3,sha256,sha512}_N.slbc`: `encodeSlabCircuitSlbc` of `blake3Bench N`,
  `sha256Bench N`, `sha512Bench N`.
* `OUT_DIR/hash_cost_{blake3,sha256,sha512}_N.vec`: little-endian `u64`s: the mask of a value
  word (`2^32 - 1` for the 32-bit hashes, `2^64 - 1` for SHA-512); the number of free input words
  and their indices; the number of fixed inputs and `(word, value)` for each, the inputs of
  compression 0; the number of checked outputs and `(word, value)` for each, the output of
  compression 0 computed by the specification (`Blake3.compress`, `sha256Compress`,
  `Sha512.compress`). Compression 0 hashes a known message: the 64 bytes `0 .. 63` as one root
  chunk (BLAKE3), and `"abc"` padded to one block (SHA-256 and SHA-512).
-/

open PanZk.HashCost PanZk.Solana PanZk.Passkey
open Dsig.Compiler.SlabCircuit (SlabCircuit encodeSlabCircuitSlbc)
open PanZk.Passkey.Sha256Slab (sIdx oIdx wIdx)
open Dsig.Emit.RealCrypto (sha256Compress shaH0)

def u64le (x : Nat) : ByteArray :=
  ByteArray.mk ((List.range 8).map fun i => UInt8.ofNat ((x >>> (8 * i)) % 256)).toArray

def vecBytes (mask : Nat) (inputs : List Nat) (fixed out : List (Nat × Nat)) : ByteArray := Id.run do
  let mut b := u64le mask ++ u64le inputs.length
  for i in inputs do b := b ++ u64le i
  b := b ++ u64le fixed.length
  for (i, v) in fixed do b := b ++ u64le i ++ u64le v
  b := b ++ u64le out.length
  for (i, v) in out do b := b ++ u64le i ++ u64le v
  return b

def write (dir name : String) (n : Nat) (c : SlabCircuit) (vec : ByteArray) : IO Unit := do
  IO.FS.writeBinFile s!"{dir}/hash_cost_{name}_{n}.slbc" (encodeSlabCircuitSlbc c)
  IO.FS.writeBinFile s!"{dir}/hash_cost_{name}_{n}.vec" vec
  IO.println s!"{name} x {n}: {c.numWords} words, {c.andRows.length} rows"

/-- The block `"abc"` padded for SHA-256, as big-endian words. -/
def abc256 : Vector UInt32 16 := Vector.ofFn fun j => if j.val = 0 then 0x61626380 else if j.val = 15 then 0x18 else 0

/-- The block `"abc"` padded for SHA-512, as big-endian words. -/
def abc512 : List (BitVec 64) := (List.range 16).map fun j =>
  if j = 0 then 0x6162638000000000#64 else if j = 15 then 0x18#64 else 0#64

def blake3Vec (n : Nat) : ByteArray :=
  let cv := Blake3.iv
  let m := Blake3.blockWords ((List.range 64).map UInt8.ofNat)
  let flags := Blake3.chunkStart ||| Blake3.chunkEnd ||| Blake3.rootFlag
  let out := Blake3.compress cv m 0 64 flags
  let fixed := (List.range 8).map (fun i => (b3Base 0 + i, (cv[i]!).toNat)) ++
    (List.range 16).map (fun j => (b3Base 0 + 8 + j, (m[j]!).toNat)) ++
    [(b3Base 0 + 24, 0), (b3Base 0 + 25, 0), (b3Base 0 + 26, 64), (b3Base 0 + 27, flags.toNat)]
  vecBytes (2 ^ 32 - 1) (blake3BenchInputs n) fixed ((List.range 16).map fun i => (b3Out 0 i, (out[i]!).toNat))

def sha256Vec (n : Nat) : ByteArray :=
  let out := sha256Compress shaH0 abc256
  let fixed := (List.range 16).map (fun j => (wIdx (s2Base 0) j, (abc256[j]!).toNat)) ++
    (List.range 8).map (fun i => (sIdx (s2Base 0) 0 i, (shaH0[i]!).toNat))
  vecBytes (2 ^ 32 - 1) (sha256BenchInputs n) fixed ((List.range 8).map fun i => (oIdx (s2Base 0) i, (out[i]!).toNat))

def sha512Vec (n : Nat) : ByteArray :=
  let out := Dsig.Curves.Sha512.compress Dsig.Curves.Sha512.IV abc512
  let fixed := (s5Regs 0).zip ((Dsig.Curves.Sha512.IV ++ abc512).map BitVec.toNat)
  vecBytes (2 ^ 64 - 1) (sha512BenchInputs n) fixed ((List.range 8).map fun i => (s5Out 0 i, (out.getD i 0).toNat))

def main (args : List String) : IO UInt32 := do
  let some dir := args.head? | IO.eprintln "usage: panzk-hash-cost-emit OUT_DIR [N ...]"; return 2
  let sizes := match args.tail with
    | [] => [16, 64, 256]
    | ns => ns.map String.toNat!
  IO.FS.createDirAll dir
  for n in sizes do
    write dir "blake3" n (blake3Bench n) (blake3Vec n)
    write dir "sha256" n (sha256Bench n) (sha256Vec n)
    write dir "sha512" n (sha512Bench n) (sha512Vec n)
  return 0
