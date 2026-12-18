import Dsig.Spine.UniformZkByteVerify
import Dsig.Spine.UniformZkByteVerifyKatData

/-!
# `Dsig.Spine.UniformZkByteVerifyKat` — Real Rust ↔ Lean Compiled KAT Lock for `ZKU1` `Slab` Proofs

Executes `Dsig.Spine.UniformZkByteVerify.verifyUniformSlabZkBytes` (and `verifyUniformSlabZkWith`)
compiled via `lake exe dsig-kats` on real hiding `ZKU1` `SlabCircuitProof` wire bytes produced by
Rust `dsig-slab` (`crates/dsig-slab/tests/uniform_zk_byte_verify_kat.rs`) for the Lean-authored
32-row `SLBC` v2 circuit `kat32Circuit` (`Everyday80` at its own hiding rows of
the `chain` destination, since `ZKU1` is the proof the EVM's `Zku1` verifier checks, 32-byte digests; `Standard128` at `Qrom128`, 48-byte digests):

* `encodeSlabCircuitSlbc kat32Circuit` matches Rust's `kat32SlbcHex` byte-for-byte;
* `verifyUniformSlabZkBytes` returns **`true`** on both honest Rust hiding `ZKU1` proof byte vectors;
* `verifyUniformSlabZkBytes` returns **`false`** on 1-bit corruptions of:
  1. `pubIo` (word 0 bit 0),
  2. `"ZKU1"` wire magic tag,
  3. `WordAndCo` outer degree-3 sumcheck polynomial coefficient,
  4. `WordAndCo` inner degree-2 sumcheck polynomial coefficient,
  5. `Wiring` `pubIo` sumcheck polynomial coefficient,
  6. `ClaimBatch` degree-2 sumcheck polynomial coefficient,
  7. `BinPcs` stage-0 base query fiber, and
  8. security-profile downgrade (`Everyday80` proof checked under `Standard128`).
-/

namespace Dsig.Spine.UniformZkByteVerifyKat

set_option compiler.extract_closed false
set_option autoImplicit false

open Dsig.Compiler.SlabCircuit Dsig.Spine.BinPcsVerify Dsig.Spine.UniformZkByteCodec
open Dsig.Spine.UniformZkByteVerify
open Dsig.ConcreteSecurity.BinPcsPlan (Destination)

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def unhexByteArray (s : String) : ByteArray :=
  let rec go : List Char → Array UInt8 → Array UInt8
    | a :: b :: rest, acc => go rest (acc.push (16 * hexVal a + hexVal b).toUInt8)
    | _, acc => acc
  ByteArray.mk (go s.toList #[])

/-- Exact Lean-authored 32-row `SLBC` v2 circuit matching `uniform_zk_byte_verify_kat.rs`:
64 words, `pubIoWords = [0, 1, 63]`, one 16-instance `UniformRowBlock` (with `.affine` + `.index`)
and 16 flat `andRows` (with `rotr64 7` + nonzero constants). -/
def kat32Block : UniformRowBlock where
  count := 16
  idxBase := 1
  refs := [.affine 0 1, .affine 1 1, .affine 32 1, .index]
  templateAndRows := [⟨SlabLin.word 0, SlabLin.word 1, SlabLin.xor (SlabLin.word 2) (SlabLin.word 3)⟩]
  templateShoutReads := []

def kat32FlatRows : List SlabAndRow :=
  (List.range 16).map fun i =>
    ⟨SlabLin.shift (32 + i) (.rotr64 7),
     SlabLin.word (16 + i),
     ⟨0xA5A5000000000000#64 ^^^ BitVec.ofNat 64 i, [(48 + i, .id)]⟩⟩

def kat32Circuit : SlabCircuit where
  numWords := 64
  pubIoWords := [0, 1, 63]
  andRows := kat32FlatRows
  mulRows := []
  shoutTables := []
  shoutReads := []
  blocks := [kat32Block]

def flipBitAt (bs : ByteArray) (off : Nat) : ByteArray :=
  if off < bs.size then bs.set! off (bs.get! off ^^^ 1) else bs

def flipPubIo0 (pubIo : Array UInt64) : Array UInt64 :=
  if 0 < pubIo.size then pubIo.set! 0 (pubIo.getD 0 0 ^^^ 1) else pubIo

def checkCase (kc : Zku1KatCase) : Bool :=
  let proof := unhexByteArray kc.proofHex
  let honestOk := verifyUniformSlabZkBytes kat32Circuit kat32PubIoWords Destination.chain proof
  let badPub := !verifyUniformSlabZkBytes kat32Circuit (flipPubIo0 kat32PubIoWords) Destination.chain proof
  let badMagic := !verifyUniformSlabZkBytes kat32Circuit kat32PubIoWords Destination.chain (flipBitAt proof kc.offZku1Magic)
  let badOuter := !verifyUniformSlabZkBytes kat32Circuit kat32PubIoWords Destination.chain (flipBitAt proof kc.offOuterSc)
  let badInner := !verifyUniformSlabZkBytes kat32Circuit kat32PubIoWords Destination.chain (flipBitAt proof kc.offInnerSc)
  let badWiring := !verifyUniformSlabZkBytes kat32Circuit kat32PubIoWords Destination.chain (flipBitAt proof kc.offWiringSc)
  let badBatch := !verifyUniformSlabZkBytes kat32Circuit kat32PubIoWords Destination.chain (flipBitAt proof kc.offBatchSc)
  let badFiber := !verifyUniformSlabZkBytes kat32Circuit kat32PubIoWords Destination.chain (flipBitAt proof kc.offPcsFiber)
  let otherProf := if kc.profileId == 0 then BinZkProfile.standard128 else BinZkProfile.everyday80
  let badProf := !(verifyUniformSlabZkWith kat32Circuit kat32PubIoWords ByteArray.empty (some otherProf) Destination.chain proof).isOk
  honestOk && badPub && badMagic && badOuter && badInner && badWiring && badBatch && badFiber && badProf

def kat_UniformZkByteVerifyKat_slbc_match : Unit → Bool := fun _ =>
  encodeSlabCircuitSlbc kat32Circuit == unhexByteArray kat32SlbcHex

def kat_UniformZkByteVerifyKat_e80 : Unit → Bool := fun _ =>
  checkCase katCase_e80

def kat_UniformZkByteVerifyKat_s128 : Unit → Bool := fun _ =>
  checkCase katCase_s128

def kats_UniformZkByteVerifyKat : List (String × (Unit → Bool)) := [
  ("kat_UniformZkByteVerifyKat_slbc_match", kat_UniformZkByteVerifyKat_slbc_match),
  ("kat_UniformZkByteVerifyKat_e80", kat_UniformZkByteVerifyKat_e80),
  ("kat_UniformZkByteVerifyKat_s128", kat_UniformZkByteVerifyKat_s128)
]

end Dsig.Spine.UniformZkByteVerifyKat
