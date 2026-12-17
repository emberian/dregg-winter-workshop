import SolanaLift.Transfer

/-!
# Reading the step's words out of a serialized input

`decode b` reads the 68 given words of a step out of a serialized input
buffer, at the offsets `Serialized` names. `decode_serialized` shows that a
few byte checks (`checks`) are all that `Serialized` asks beyond the words
being read from the buffer, so for a concrete buffer the hypothesis of
`executes` is discharged by evaluating `checks`.

What stays assumed is that the buffer is the one the runtime built for the
transaction from the bank's accounts.
-/

namespace SolanaLift.Transfer
open Trjitt Trjitt.Sbpf Trjitt.Decompile

set_option autoImplicit false

def read (b : ByteArray) (i : Nat) : Word := (readU64LE b i).toBitVec

/-- Word `j` of the image whose account record starts at `h`. -/
def imageWord (b : ByteArray) (h j : Nat) : Word :=
  if j = 0 then read b (h + 72)
  else if j < 21 then read b (h + 88 + 8 * (j - 1))
  else if j = 21 then read b (h + 248) &&& 0xffffffffff#64
  else if j = 22 then (b.get! (h + 3)).toUInt64.toBitVec
  else if j < 27 then read b (h + 40 + 8 * (j - 23))
  else read b (h + 8 + 8 * (j - 27))

def authLength (b : ByteArray) : UInt64 := readU64LE b 21096

/-- The 68 given words: both images, the amount, the authority's address and
    its data length. -/
def decode (b : ByteArray) (i : Nat) : Word :=
  if i < 31 then imageWord b 8 i
  else if i < 62 then imageWord b 10512 (i - 31)
  else if i = 62 then read b (ixAt (authLength b) + 1)
  else if i < 67 then read b (21024 + 8 * (i - 63))
  else if i = 67 then read b 21096
  else 0

/-- The byte checks that remain once the words are read from the buffer. -/
def checks (b : ByteArray) : Bool :=
  let n := authLength b
  decide (ixAt n + 9 ≤ b.size) && decide (base.toNat + b.size < UInt64.size) &&
  b.get! 0 == 3 && readU64LE b 88 == 165 && b.get! 10512 == 255 &&
  readU64LE b 10592 == 165 && b.get! 21016 == 255 && b.get! 21017 == 1 &&
  decide (9 ≤ readU64LE b (ixAt n - 8)) && b.get! (ixAt n) == 3

/-- Words read from a token account record are that record's image. -/
theorem image_at {w : Nat → Word} (b : ByteArray) (h o : Nat)
    (same : ∀ j, j < 31 → w (o + j) = imageWord b h j) : ImageAt b h w o where
  lamports := by
    have := same 0 (by decide)
    rw [Nat.add_zero] at this
    rw [this, imageWord, ite_eq_left rfl]
    rfl
  data i hi := by
    rw [show o + 1 + i = o + (1 + i) by omega, same (1 + i) (by omega), imageWord,
      ite_eq_right (by omega), ite_eq_left (by omega), show 1 + i - 1 = i by omega]
    rfl
  tail := by
    rw [same 21 (by decide), imageWord, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    rfl
  executable := by
    rw [same 22 (by decide), imageWord, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left rfl]
    rfl
  owner i hi := by
    rw [show o + 23 + i = o + (23 + i) by omega, same (23 + i) (by omega), imageWord,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show 23 + i - 23 = i by omega]
    rfl
  key i hi := by
    rw [show o + 27 + i = o + (27 + i) by omega, same (27 + i) (by omega), imageWord,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show 27 + i - 27 = i by omega]
    rfl

/-- **A buffer that passes `checks` is a `Serialized` input for its own words.** -/
theorem decode_serialized {b : ByteArray} (h : checks b = true) :
    Serialized (authLength b) b (decode b) srcW dstW := by
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨size, bounded⟩, count⟩, srcLen⟩, dstMark⟩, dstLen⟩, authMark⟩, signer⟩, ixLen⟩,
    tag⟩ := h
  exact {
    size, bounded, count, srcLen, dstMark, dstLen, authMark, signer, ixLen, tag
    authLen := rfl
    authLenWord := by
      show readU64LE b 21096 = U (decode b 67)
      rw [decode, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl]
      rfl
    amount := by
      show readU64LE b (ixAt (authLength b) + 1) = U (decode b 62)
      rw [decode, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      rfl
    authKey := fun i hi => by
      show readU64LE b (21024 + 8 * i) = U (decode b (63 + i))
      rw [decode, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show 63 + i - 63 = i by omega]
      rfl
    src := image_at b 8 0 fun j hj => by rw [Nat.zero_add, decode, ite_eq_left hj]
    dst := image_at b 10512 31 fun j hj => by
      rw [decode, ite_eq_right (by omega), ite_eq_left (by omega), show 31 + j - 31 = j by omega] }

#assert_std_axioms decode_serialized

end SolanaLift.Transfer
