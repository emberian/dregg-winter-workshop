import SolanaLift.Decode
import SolanaLift.CheckedTransfer

/-!
# Reading the TransferChecked step's words out of a serialized input

`checkedDecode b` reads the 90 given words of a TransferChecked step out of a
serialized four-account input buffer, at the offsets `CheckedSerialized`
names. `checked_decode_serialized` shows that the byte checks
`checkedChecks` are all `CheckedSerialized` asks beyond the words being read
from the buffer, so for a concrete buffer the hypothesis of
`checked_executes` is discharged by evaluating `checkedChecks`.

What stays assumed is that the buffer is the one the runtime built for the
transaction from the bank's accounts.
-/

namespace SolanaLift.Checked
open Trjitt Trjitt.Sbpf Trjitt.Decompile
open Transfer (read imageWord image_at)

set_option autoImplicit false

/-- Word `j` of the mint image whose account record starts at `h`. -/
def mintWord (b : ByteArray) (h j : Nat) : Word :=
  if j = 0 then read b (h + 72)
  else if j < 11 then read b (h + 88 + 8 * (j - 1))
  else if j = 11 then read b (h + 168) &&& 0xffff#64
  else if j = 12 then (b.get! (h + 3)).toUInt64.toBitVec
  else if j < 17 then read b (h + 40 + 8 * (j - 13))
  else read b (h + 8 + 8 * (j - 17))

def checkedAuthLength (b : ByteArray) : UInt64 := readU64LE b 31520

/-- The 90 given words: the three images, the amount, the decimals, the
    authority's address and its data length. -/
def checkedDecode (b : ByteArray) (i : Nat) : Word :=
  if i < 31 then imageWord b 8 i
  else if i < 52 then mintWord b 10512 (i - 31)
  else if i < 83 then imageWord b 20936 (i - 52)
  else if i = 83 then read b (checkedIx (checkedAuthLength b) + 1)
  else if i = 84 then (b.get! (checkedIx (checkedAuthLength b) + 9)).toUInt64.toBitVec
  else if i < 89 then read b (31448 + 8 * (i - 85))
  else if i = 89 then read b 31520
  else 0

/-- The byte checks that remain once the words are read from the buffer. -/
def checkedChecks (b : ByteArray) : Bool :=
  let n := checkedAuthLength b
  decide (checkedIx n + 10 ≤ b.size) && decide (base.toNat + b.size < UInt64.size) &&
  b.get! 0 == 4 && readU64LE b 88 == 165 && b.get! 10512 == 255 &&
  readU64LE b 10592 == 82 && b.get! 20936 == 255 && readU64LE b 21016 == 165 &&
  b.get! 31440 == 255 && b.get! 31441 == 1 &&
  decide (10 ≤ readU64LE b (checkedIx n - 8)) && b.get! (checkedIx n) == 12

/-- Words read from a mint record are that record's image. -/
theorem mint_at {w : Nat → Word} (b : ByteArray) (h o : Nat)
    (same : ∀ j, j < 21 → w (o + j) = mintWord b h j) : MintAt b h w o where
  lamports := by
    have := same 0 (by decide)
    rw [Nat.add_zero] at this
    rw [this, mintWord, ite_eq_left rfl]
    rfl
  data i hi := by
    rw [show o + 1 + i = o + (1 + i) by omega, same (1 + i) (by omega), mintWord,
      ite_eq_right (by omega), ite_eq_left (by omega), show 1 + i - 1 = i by omega]
    rfl
  tail := by
    rw [same 11 (by decide), mintWord, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl]
    rfl
  executable := by
    rw [same 12 (by decide), mintWord, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left rfl]
    rfl
  owner i hi := by
    rw [show o + 13 + i = o + (13 + i) by omega, same (13 + i) (by omega), mintWord,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), show 13 + i - 13 = i by omega]
    rfl
  key i hi := by
    rw [show o + 17 + i = o + (17 + i) by omega, same (17 + i) (by omega), mintWord,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), show 17 + i - 17 = i by omega]
    rfl

/-- **A buffer that passes `checkedChecks` is a `CheckedSerialized` input for
    its own words.** -/
theorem checked_decode_serialized {b : ByteArray} (h : checkedChecks b = true) :
    CheckedSerialized (checkedAuthLength b) b (checkedDecode b) srcW mintW dstW := by
  simp only [checkedChecks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨size, bounded⟩, count⟩, srcLen⟩, mintMark⟩, mintLen⟩, dstMark⟩, dstLen⟩,
    authMark⟩, signer⟩, ixLen⟩, tag⟩ := h
  exact {
    size, bounded, count, srcLen, mintMark, mintLen, dstMark, dstLen, authMark, signer, ixLen, tag
    authLen := rfl
    authLenWord := by
      show readU64LE b 31520 = U (checkedDecode b 89)
      rw [checkedDecode, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      rfl
    amount := by
      show readU64LE b (checkedIx (checkedAuthLength b) + 1) = U (checkedDecode b 83)
      rw [checkedDecode, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl]
      rfl
    decimals := by
      show (b.get! (checkedIx (checkedAuthLength b) + 9)).toUInt64 = U (checkedDecode b 84)
      rw [checkedDecode, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left rfl]
      rfl
    authKey := fun i hi => by
      show readU64LE b (31448 + 8 * i) = U (checkedDecode b (85 + i))
      rw [checkedDecode, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show 85 + i - 85 = i by omega]
      rfl
    src := image_at b 8 0 fun j hj => by rw [Nat.zero_add, checkedDecode, ite_eq_left hj]
    mint := mint_at b 10512 31 fun j hj => by
      rw [checkedDecode, ite_eq_right (by omega), ite_eq_left (by omega),
        show 31 + j - 31 = j by omega]
    dst := image_at b 20936 52 fun j hj => by
      rw [checkedDecode, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show 52 + j - 52 = j by omega] }

#assert_std_axioms checked_decode_serialized

end SolanaLift.Checked
