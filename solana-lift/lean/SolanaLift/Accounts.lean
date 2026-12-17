import SolanaLift.Transfer

/-!
# The step's accounts are the accounts in the serialized buffers

`relation_effect` states a step as `PanZk.Solana.Change`s decoded from the
circuit's words. `ImageAt.account` says what those decoded accounts are in a
serialized input buffer: the address is the 32 bytes at record offset 8,
the owner the 32 at 40, the lamports the word at 72, the data the 165 bytes
at 88 and the executable flag the byte at 3, which is where Agave's
serializer puts them. With `relation_executes`, the changes of a step are
the accounts of the input buffer the program received and of the buffer it
left.
-/

namespace SolanaLift.Transfer
open Trjitt Trjitt.Sbpf PanZk.Solana

set_option autoImplicit false

/-- `n` bytes of `b` from `p`. -/
def bytesAt (b : ByteArray) (p n : Nat) : Bytes := (List.range n).map fun k => b.get! (p + k)

theorem leBytes_eq_map (k n : Nat) :
    leBytes k n = (List.range k).map fun i => UInt8.ofNat (n / 256 ^ i % 256) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [leBytes, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- Byte `k` of a little-endian word read is the `k`-th byte read. -/
theorem byte_of_read (b : ByteArray) (p k : Nat) (hk : k < 8) :
    UInt8.ofNat ((readU64LE b p).toNat / 256 ^ k % 256) = b.get! (p + k) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [← read_bit b p k j hk hj]
  have small : (UInt8.ofNat ((readU64LE b p).toNat / 256 ^ k % 256)).toBitVec.toNat =
      (readU64LE b p).toNat / 256 ^ k % 256 := by
    show (UInt8.ofNat _).toNat = _
    rw [UInt8.toNat_ofNat', Nat.mod_mod]
  simp only [BitVec.getLsbD, small]
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  simp only [hj, decide_true, Bool.true_and]
  show (readU64LE b p).toBitVec.toNat.testBit (j + 8 * k) = _
  rw [Nat.add_comm]

theorem wordBytes_read (b : ByteArray) (p : Nat) :
    wordBytes (readU64LE b p).toBitVec = bytesAt b p 8 := by
  unfold wordBytes bytesAt
  rw [leBytes_eq_map]
  apply List.map_congr_left
  intro k hk
  exact byte_of_read b p k (List.mem_range.1 hk)

theorem bytesAt_append (b : ByteArray) (p m n : Nat) :
    bytesAt b p m ++ bytesAt b (p + m) n = bytesAt b p (m + n) := by
  unfold bytesAt
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [Nat.add_assoc]

theorem wordsBytes_read {b : ByteArray} {w : Nat → Word} {a p n : Nat}
    (h : ∀ i, i < n → readU64LE b (p + 8 * i) = U (w (a + i))) :
    wordsBytes w a n = bytesAt b p (8 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wordsBytes, List.range_succ, List.flatMap_append, ← wordsBytes,
      ih (fun i hi => h i (by omega))]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have e := h n (by omega)
    rw [show w (a + n) = (readU64LE b (p + 8 * n)).toBitVec by rw [e]; rfl, wordBytes_read,
      bytesAt_append, Nat.mul_succ]

/-- The five tail bytes: the masked word keeps the five bytes it was read with. -/
theorem tail_read (b : ByteArray) (p : Nat) (x : Word)
    (h : (readU64LE b p).toBitVec &&& 0xffffffffff#64 = x) :
    leBytes 5 x.toNat = bytesAt b p 5 := by
  unfold bytesAt
  rw [leBytes_eq_map]
  apply List.map_congr_left
  intro k hk
  have hk := List.mem_range.1 hk
  rw [← byte_of_read b p k (by omega)]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, ← h]
  by_cases hj : j < 8
  · simp only [hj, decide_true, Bool.true_and]
    have lt : j + 8 * k < 40 := by omega
    rw [show (readU64LE b p).toNat = (readU64LE b p).toBitVec.toNat from rfl]
    have mask : ∀ i, i < 40 → (0xffffffffff#64).getLsbD i = true := by decide
    rw [← BitVec.getLsbD, ← BitVec.getLsbD, BitVec.getLsbD_and, mask _ lt, Bool.and_true]
  · simp [hj]

/-- **The decoded accounts are the serialized account fields.** -/
theorem ImageAt.account {b : ByteArray} {h : Nat} {w : Nat → Word} {o : Nat}
    (img : ImageAt b h w o) :
    imageKey w o = bytesAt b (h + 8) 32 ∧
    (imageAccount w o).owner = bytesAt b (h + 40) 32 ∧
    (imageAccount w o).lamports = readU64LE b (h + 72) ∧
    (imageAccount w o).data = bytesAt b (h + 88) 165 ∧
    (imageAccount w o).executable = (b.get! (h + 3) != 0) := by
  refine ⟨wordsBytes_read img.key, wordsBytes_read img.owner, img.lamports.symm, ?_, ?_⟩
  · show imageData w o = _
    unfold imageData
    have d := img.data
    rw [wordsBytes_read (p := h + 88) (n := 8) (fun i hi => d i (by omega)),
      show w (o + 9) = (readU64LE b (h + 88 + 8 * 8)).toBitVec by
        rw [d 8 (by decide)]; rfl,
      wordBytes_read,
      wordsBytes_read (p := h + 88 + 8 * 9) (n := 11) (fun i hi => by
        rw [show h + 88 + 8 * 9 + 8 * i = h + 88 + 8 * (9 + i) by omega, d (9 + i) (by omega)]
        congr 2; omega),
      tail_read b (h + 248) _ img.tail, bytesAt_append, bytesAt_append,
      show h + 248 = h + 88 + (8 * 8 + 8 + 8 * 11) by omega, bytesAt_append]
  · show (w (o + 22) != 0#64) = (b.get! (h + 3) != 0)
    have e := img.executable
    rw [show w (o + 22) = (b.get! (h + 3)).toUInt64.toBitVec by rw [e]; rfl]
    cases hb : b.get! (h + 3) using UInt8.casesOn with
    | ofBitVec v =>
      simp only [bne]
      constructor <;> intro _ <;> simp_all [UInt8.toUInt64, BitVec.setWidth] <;> bv_omega

#assert_std_axioms ImageAt.account

end SolanaLift.Transfer
