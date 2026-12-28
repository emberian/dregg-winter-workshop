-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Program
import PanZk.Zkvm.DirectoryWebAttestedChild.Statement
import PanZk.Zkvm.PublicHttpsCore
import PanZk.Zkvm.PublicHttpsRecords

/-! # Interfaces of the directory response readers

These are contracts to prove for the shared public HTTPS regions. The
entry uses a response close, a tree and a pair of readers. The tree
contract supplies both the root and a check against an early close.
Together with the close position and the sentinel checked by the entry,
`PublicHttps.same_records` identifies the opened and signed lists.

Both readers must use one interpretation of the response bytes. The
definition of `Reading` alone asserts no agreement with `strictReading`.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp Asked recAt chain ChainIn w64)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (Reading)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.WitnessedCall (Bytes PathSeg toU8 ByteRange leWords appStream realPrimitives)
open PanZk.WitnessedCall.Text (streamBytes)
open PanZk.WitnessedCall.RecordBook (RecordsAt Secret32 adviceWord)
open PanZk.Zkvm.SolanaSquared.PublicHttps (recordsEnd)

set_option autoImplicit false

/-! ## Region `19`: the last opened record -/

/-- Region `19` (the relocated record root), `arg0` the root advice, `arg1` the direction (bit 0 clear: the
response), carried `[base]`: over the heap from `base`, whatever records laid from the advice's record
pointer (word 14) open under the advice's secret to a stream ended by `close_notify`, the advice entry of
the last of them (six cells a record from the advice's word 17, the cell's second word) is `21`. -/
def recordCloseC : RegionContract := fun mem a0 a1 cs _ =>
  (cs.getD 0 0#64).getLsbD 0 = false → a1.getLsbD 0 = false →
    ∀ (s : Bytes) (recs : List Bytes) (plain : Bytes),
      Secret32 s →
      (List.range 4).map (adviceWord (shifted mem (cs.getD 0 0#64)) a0) = leWords 4 s →
      RecordsAt (shifted mem (cs.getD 0 0#64)) (adviceWord (shifted mem (cs.getD 0 0#64)) a0 14) recs →
      appStream realPrimitives true s 0 recs = some plain →
      (shifted mem (cs.getD 0 0#64)
        (adviceWord (shifted mem (cs.getD 0 0#64)) a0 17 + w64 (6 * (recs.length - 1)))).2 = 21#64

/-! ## Region `24`: the response records' tree -/

/-- Region `24` (`pqtlsn_tree`), `arg0 = p`, `arg1 = n`, carried `[level, i, location, bound, outPtr]`, called
with `level = 0`, `i = 0` and `bound = n` for `1 ≤ n < 2 ^ 16`: `n` records are laid from `p`
(`RecordBook.RecordsAt`, the layout region `19` opens), each is a protected application-data record with a
pqtlsn record root, the returned cell holds the hash record of `MTH` of those roots and, in the cell its
second word names, the cell after the last record, and no record before the last has `21` (`close_notify`)
in its advice entry (six cells a record from `location`, the cell's second word). -/
def treeTopC : RegionContract := fun mem p n cs ret =>
  cs.getD 0 0#64 = 0#64 → cs.getD 1 0#64 = 0#64 → cs.getD 3 0#64 = n → 1 ≤ n.toNat → n.toNat < 2 ^ 16 →
    ∃ (recs : List Bytes) (roots : List (List UInt8)),
      recs.length = n.toNat ∧ RecordsAt mem p recs ∧
      ((List.range recs.length).zip recs).mapM
        (fun x => PqTlsn.Spec.Records.recordRoot x.1 (toU8 x.2)) = some roots ∧
      toU8 ((recAt mem (mem ret).1).words.flatMap PanZk.WitnessedCall.wordBytes) = PqTlsn.Spec.Records.mth roots ∧
      (mem (mem ret).2).1 = recordsEnd p recs ∧
      (∀ i, i + 1 < n.toNat → (mem (cs.getD 2 0#64 + w64 (6 * i))).2 ≠ 21#64)

/-! ## Regions `27` and `28`: the head and the value -/

/-- Region `27` (`http_head`), `arg0 = pos`, `arg1 = rlen`, carried `[rbase, phase, linePos, clMatch,
clVal, sawCL, teMatch]`, called at `pos = 0` with every carried word after the first zero: `R` reads the
`rlen` stream bytes at `rbase` as a `200` whose body starts at the returned byte. -/
def httpHeadC (R : Reading) : RegionContract := fun mem pos rlen cs ret =>
  pos = 0#64 → (∀ i, 1 ≤ i → i < 7 → cs.getD i 0#64 = 0#64) →
    ret.toNat ≤ rlen.toNat ∧ R.head (streamBytes mem (cs.getD 0 0#64) 0 rlen.toNat) ret.toNat

/-- One path segment as region `28` reads it at cell `p`: `(1, length)` and the key's bytes in the next two
cells, zero after them; or `(2, index)`. -/
def SegAt (mem : Heap) (p : BitVec 64) : PathSeg → Prop
  | .key k => k.length ≤ 32 ∧ ByteRange k ∧ mem p = (1#64, BitVec.ofNat 64 k.length) ∧
      streamBytes mem (p + 1#64) 0 32 = k ++ List.replicate (32 - k.length) 0
  | .idx i => i < 2 ^ 32 ∧ mem p = (2#64, BitVec.ofNat 64 i)

/-- The path laid from cell `p`, three cells a segment. -/
def PathAt (mem : Heap) : BitVec 64 → List PathSeg → Prop
  | _, [] => True
  | p, s :: rest => SegAt mem p s ∧ PathAt mem (p + 3#64) rest

/-- The words of a value's text after its length: eight little-endian bytes each, the last zero above the
text, at most `room` of them. -/
def valueWords (raw : Bytes) (room : Nat) : List (BitVec 64) :=
  (leWords ((raw.length + 7) / 8) raw).take room

/-- Region `28` (`json_extract`), `arg0 = pos`, `arg1 = rlen`, carried the 22 words of its header, called
at the body's start with an empty stack, nothing found, one word counted (the length `cs 16`, already in
the carried digest `cs 17 .. 20 = H 0 ⟨cs 16, 0, 0, 0⟩`) and room for `cs 15 ≥ 1` words: the path laid at
`cs 5` has `cs 6` segments, `R` finds a text `raw` of `cs 16` bytes as the value at that path in the stream
bytes from `pos` to `rlen`, and the hash record in cells `38, 39` is the chain of the length and `raw`'s
words, every block of it asked. -/
def jsonValueC (R : Reading) (H : Comp) (Q : Asked) : RegionContract := fun mem pos rlen cs _ =>
  (∀ i, 1 ≤ i → i < 5 → cs.getD i 0#64 = 0#64) → (∀ i, 7 ≤ i → i < 14 → cs.getD i 0#64 = 0#64) →
  cs.getD 14 0#64 = 1#64 → 1 ≤ (cs.getD 15 0#64).toNat → cs.getD 21 0#64 = 0#64 →
  (⟨cs.getD 17 0#64, cs.getD 18 0#64, cs.getD 19 0#64, cs.getD 20 0#64⟩ : Dg) =
    H Dg.zero ⟨cs.getD 16 0#64, 0#64, 0#64, 0#64⟩ →
    ∃ (path : List PathSeg) (raw : Bytes),
      path.length = (cs.getD 6 0#64).toNat ∧ PathAt mem (cs.getD 5 0#64) path ∧
      raw.length = (cs.getD 16 0#64).toNat ∧ ByteRange raw ∧
      R.value (streamBytes mem (cs.getD 0 0#64) pos.toNat (rlen.toNat - pos.toNat)) path raw ∧
      (let blocks : List Dg := ⟨cs.getD 16 0#64, 0#64, 0#64, 0#64⟩ ::
          (valueWords raw ((cs.getD 15 0#64).toNat - 1)).map fun w => (⟨w, 0#64, 0#64, 0#64⟩ : Dg)
       recAt mem (BitVec.ofNat 64 cWebWords) = chain H blocks ∧ ChainIn H Q Dg.zero blocks)

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
