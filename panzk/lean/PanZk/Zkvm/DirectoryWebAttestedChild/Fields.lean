-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Facts
import PanZk.Zkvm.DirectoryWebAttestedChild.Policy

/-! # The fixed offsets in the quorum message

The arena message includes a 21-byte prefix. Read the unaligned fields
from the 387 bytes following it. In particular the statement's release
commitment comes from the fourth sponge call, not from the tree root
alone. -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (leBytesN bytesNat bytesNat_leBytesN)
open PanZk.Zkvm.MlDsaBook (arrBytes arrBytes_length wordByte wd wd_shift w64_add)
open PanZk.Zkvm.FpPcsLink (shifted)

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem shifted_message (mem : Heap) (base : Word) :
    arenaStatement (shifted mem base) = (arrBytes mem (base + 128#64) 408).drop 21 := by
  simp only [arenaStatement, arrBytes, wd, shifted, BitVec.add_assoc]

private theorem field {mem : Heap} {base p : Word} (offset len : Nat)
    (bound : 21 + offset + len ≤ 408)
    (h : webBytesC mem (w64 len) 0#64 [base + 128#64, w64 (21 + offset), p, 0#64] 0#64) :
    PqTlsn.Spec.Wire.slice (arenaStatement (shifted mem base)) offset len = arrBytes mem p len := by
  rw [shifted_message, PqTlsn.Spec.Wire.slice, List.drop_drop]
  apply List.ext_getElem (by simp only [List.length_take, List.length_drop, arrBytes_length]; omega)
  intro i _ hi
  have il : i < len := by simpa [arrBytes_length] using hi
  have eq := (h i (by rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact il)).1
  simp only [List.getD_cons_zero, List.getD_cons_succ, BitVec.zero_add, ← w64_add] at eq
  simp only [byteW, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 21 + offset + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show i < 2^64 by omega)] at eq
  simp only [List.getElem_take, List.getElem_drop, arrBytes, List.getElem_map, List.getElem_range]
  exact eq

private theorem unle_bytes (xs : List UInt8) : PqTlsn.Spec.Wire.unle xs = bytesNat xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [PqTlsn.Spec.Wire.unle, bytesNat, ih]

private theorem first_word (m : Heap) (p : Word) : arrBytes m p 8 = leBytesN 8 (wd m p 0) := by
  apply List.ext_getElem (by simp [arrBytes_length, DirectoryEditChild.leBytesN_length])
  intro i hi _
  have lt : i < 8 := by simpa [arrBytes_length] using hi
  simp only [arrBytes, leBytesN, List.getElem_map, List.getElem_range, Nat.div_eq_of_lt lt,
    Nat.mod_eq_of_lt lt, wordByte, Nat.shiftRight_eq_div_pow]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', Nat.mod_mod]

variable {mem : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

/-- The signed fields are the outputs at the four actual digest addresses.
The proof uses the quorum's own relocated heap. -/
theorem WebEntryFacts.fields (f : WebEntryFacts sp H Q mem pre cfg ret v) :
    let stmt := arenaStatement (shifted mem (v.x 68))
    let core := PqTlsn.Spec.Wire.Core.parse stmt
    core.timeUnix = (v.x 88).toNat ∧
    core.serverId = arrBytes mem v.srvDig 32 ∧
    core.template = arrBytes mem v.tplDig 32 ∧
    core.satsCommit = arrBytes mem (v.x 80 + 189#64) 32 ∧
    PqTlsn.Spec.Wire.slice stmt 355 32 = arrBytes mem (v.x 80 + 200#64) 32 := by
  refine ⟨?_, field 94 32 (by decide) f.stmA.2.2.2.1, field 126 32 (by decide) f.stmA.2.2.2.2.1,
    field 190 32 (by decide) f.stmB.1, field 355 32 (by decide) f.stmD.1⟩
  change PqTlsn.Spec.Wire.unle (PqTlsn.Spec.Wire.slice (arenaStatement (shifted mem (v.x 68))) 82 8) = _
  have e := field (mem := mem) (base := v.x 68) (p := 44#64) 82 8 (by decide) f.stmA.1
  have h : wd mem 44#64 0 = v.x 88 := by rw [f.hdr _ (by decide)]; rfl
  rw [e, first_word, h, unle_bytes, bytesNat_leBytesN]
  exact Nat.mod_eq_of_lt (v.x 88).isLt

#assert_std_axioms WebEntryFacts.fields
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
