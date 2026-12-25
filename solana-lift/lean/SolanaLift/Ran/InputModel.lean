-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Input
import SolanaLift.Ran.World

/-!
# The input of the vault's proofs is the runtime's

`Vault.inputOf` is the memory that the theorems about who sends a transaction begin with. `start_is`: for a program with a heap of 32 KiB and no read-only data, the memory that the specification makes is this one, byte for byte,
with what the runtime writes behind the program's address after it. That is nothing, and the two are one (`start_model`), unless the feature `direct_account_pointers_in_program_input` (SIMD-0449) is active: then it is the address
of each account's record, which the program does not read.
-/

namespace SolanaLift.Ran
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Layout SolanaLift.Path SolanaLift.Refine PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt Named Fresh

set_option autoImplicit false

/-- What the instruction names in place `i`: a new account, with its flags, or the one in an earlier place. -/
def passedAt (T : Svm.TxnCtx) (instr : Svm.InstrInfo) (i : Nat) : Passed :=
  match Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
  | some j => .again j
  | none => .new (dgK (T.keys[idxOf instr i]?.getD default)) (instr.accounts.getD i default).isSigner (instr.accounts.getD i default).isWritable

/-- The accounts of a course's instruction, as a transaction names them. -/
def passedOf (c : Course) : List Passed := (List.range c.instr.accounts.size).map (passedAt c.table c.instr)

/-! ## Bytes as lists -/

/-- The bytes of `b`. -/
def listOf (b : ByteArray) : List UInt8 := b.data.toList

theorem list_append (a b : ByteArray) : listOf (a ++ b) = listOf a ++ listOf b := by simp [listOf]
theorem list_length (b : ByteArray) : (listOf b).length = b.size := by simp [listOf]
theorem list_zeros (n : Nat) : listOf (Svm.Bytes.zeros n) = List.replicate n 0 := by simp [listOf, Svm.Bytes.zeros]
theorem list_key (k : Svm.Pubkey) : listOf k.bytes = dgB (dgK k) := by
  have : keyB (dgK k) = k.bytes := congrArg Svm.Pubkey.bytes (keyOf_dgK k)
  rw [← this]; simp [listOf, keyB]

theorem list_get (b : ByteArray) {i : Nat} (h : i < b.size) : (listOf b)[i]'(by rw [list_length]; exact h) = b.get! i := by
  show b.data.toList[i]'_ = b.data[i]!
  rw [getElem!_pos b.data i h]
  exact Array.getElem_toList _

theorem list_word (n : Nat) : listOf (Svm.Bytes.u64le n) = leB 8 (.ofNat n) := by
  refine List.ext_getElem (by rw [list_length, Refine.u64le_size, leB_length]) fun i h1 h2 => ?_
  have hi : i < 8 := by rwa [leB_length] at h2
  rw [list_get _ (by rw [Refine.u64le_size]; exact hi), u64le_get n i hi]
  simp only [leB, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals simp only [Nat.reduceMul, Nat.reduceMod, Nat.reducePow, Nat.div_one]; omega

/-! ## One account -/

/-- **The record that the runtime writes** is the one of the model. -/
theorem record_model {a : Svm.Account} (h1 : a.lamports < 2 ^ 64) (h2 : a.data.size ≤ Svm.maxPermittedDataLength) (k : Svm.Pubkey) (s w : Bool) : listOf (fullRecord s w k a) = accBytes (accOf a) (dgK k) s w := by
  have m : Svm.maxPermittedDataLength = 10485760 := rfl
  have short : (headed a).length < 2 ^ 31 := by rw [headed_length]; omega
  have len : (accOf a).len = a.data.size := (accOf_shows h1 h2).len_eq
  have e : accOf a = ⟨memWith (headed a), input⟩ := by unfold accOf; rw [ite_eq_left h2]
  have ow : (listOf a.owner.bytes).length = 32 := by rw [list_length]; exact a.owner.size_eq
  have ff : leB 8 (.ofNat (2 ^ 64 - 1)) = List.replicate 8 0xff := by decide
  have fl : ∀ b, listOf (Svm.Serialize.flag b) = [Vault.flag b] := fun b => by cases b <;> rfl
  -- The flag, and the header from the owner on, in the account's own memory.
  have x3 : (memOf (memWith (headed a))).byte (.ofNat (input + 3)) = Vault.flag a.executable := (mem_byte short (i := 3) (by rw [headed_length]; omega)).1
  have rest : Vault.bytesAt (memWith (headed a)) (.ofNat (input + aOwner)) (48 + a.data.size) = listOf a.owner.bytes ++ (leB 8 (.ofNat a.lamports) ++ (leB 8 (.ofNat a.data.size) ++ listOf a.data)) := by
    have := (mem_part (a := front a.executable) (b := listOf a.owner.bytes ++ (leB 8 (.ofNat a.lamports) ++ (leB 8 (.ofNat a.data.size) ++ listOf a.data))) (c := []) (by rw [List.append_nil]; exact short)).1
    rw [List.append_nil, front_length] at this
    simp only [List.length_append, ow, leB_length, list_length] at this
    rwa [show 32 + (8 + (8 + a.data.size)) = 48 + a.data.size by omega] at this
  have room : Svm.maxPermittedDataIncrease + (Svm.Bytes.alignUp a.data.size Svm.bpfAlignOfU128 - a.data.size) = stride a.data.size - 96 - a.data.size := by
    unfold Svm.maxPermittedDataIncrease Svm.Bytes.alignUp Svm.bpfAlignOfU128 stride; omega
  unfold accBytes
  rw [len, e]
  dsimp only
  rw [x3, rest]
  unfold fullRecord Svm.AlignedRecord.header
  simp only [list_append, list_zeros, list_word, list_key, fl, ff, room, show listOf (ByteArray.mk #[0xff]) = [0xff] from rfl, show List.replicate 4 (0 : UInt8) = [0, 0, 0, 0] from rfl, List.append_assoc, List.cons_append, List.nil_append]

/-! ## All of it -/

section
variable {c : Course} {B : Svm.Pubkey → Svm.Account}

private theorem look_at (l : c.Clean) {i : Nat} {k : Svm.Pubkey} {a : Svm.Account} (hk : c.table.keys[i]? = some k) (ha : c.table.accounts[i]? = some a) : look c.table B k = a := by
  unfold look
  cases h : c.table.keys.findIdx? (· = k) with
  | none =>
    have := Array.findIdx?_eq_none_iff.1 h k (Array.mem_of_getElem? hk)
    simp at this
  | some j =>
    obtain ⟨b, e, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 h
    obtain rfl := l.once j i k (by rw [Array.getElem?_eq_getElem b, of_decide_eq_true e]) hk
    dsimp only; rw [ha]; rfl

/-- What is written for the account in place `i`. -/
theorem slot_model (l : c.Clean) {i : Nat} (hi : i < c.instr.accounts.size) : listOf (legacyRecord c.table c.instr i) = slotBytes (worldOf (look c.table B)) (passedAt c.table c.instr i) := by
  unfold passedAt
  cases h : Svm.Serialize.duplicateOf c.instr.accounts i (c.instr.accounts.getD i default) with
  | some j =>
    simp only [legacyRecord, h, list_append, list_zeros]; rfl
  | none =>
    obtain ⟨a, k, ha, hk, -, -⟩ := account_there l hi
    obtain ⟨f1, f2⟩ := l.fits _ _ ha
    have r : legacyRecord c.table c.instr i = fullRecord (c.instr.accounts.getD i default).isSigner (c.instr.accounts.getD i default).isWritable k a := by
      unfold idxOf at ha hk
      simp only [legacyRecord, h, ha, hk, Option.getD_some]; rfl
    dsimp only
    rw [r, record_model f1 f2, hk]
    show _ = accBytes (accOf (look c.table B (keyOfDg (dgK k)))) (dgK k) _ _
    rw [keyOf_dgK, look_at l hk ha]

theorem slots_model (l : c.Clean) : ∀ n, n ≤ c.instr.accounts.size → listOf (legacyRecords c.table c.instr n) = ((List.range n).map (passedAt c.table c.instr)).flatMap (slotBytes (worldOf (look c.table B)))
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.flatMap_append, legacyRecords, list_append, slots_model l n (by omega), slot_model (B := B) l (by omega)]
    simp

/-- What the runtime writes behind the program's address. -/
def behind (c : Course) : List UInt8 := listOf (legacyTail (c.env.features.active .direct_account_pointers_in_program_input) c.table c.instr)

/-- **The buffer** is the model's bytes, and what is behind them. -/
theorem buffer_model {k : Svm.Pubkey} (b : c.Buffer k) (l : c.Clean) : listOf c.sr.buffer = inputBytes (worldOf (look c.table B)) (dgK k) (passedOf c) (listOf c.instr.data) ++ behind c := by
  rw [b.buffer]
  unfold legacyBuf inputBytes behind passedOf
  simp only [list_append, list_word, list_key, list_length, slots_model (B := B) l _ (Nat.le_refl _), List.length_map, List.length_range, List.append_assoc]
  rfl

/-- **The memory that the specification gives the program** has the model's bytes for its input, and behind them what `behind` is. -/
theorem start_is (o : c.Older) (l : c.Clean) (heap : c.env.heapSize = 32768) (ro : c.rp.loaded.image.extract 0 c.rp.loaded.rodataSz = .empty) (buf : inputOf_ c.start.mem = c.sr.buffer) {k : Svm.Pubkey} (hk : c.table.programKey? c.instr = some k) :
    guest c.start.mem = memWith (inputBytes (worldOf (look c.table B)) (dgK k) (passedOf c) c.instr.data.data.toList ++ behind c) := by
  obtain ⟨k', b⟩ := c.buffer_is o l
  obtain rfl : k' = k := Option.some.inj (b.program.symm.trans hk)
  have i : inputOf_ c.start.mem = ⟨(inputBytes (worldOf (look c.table B)) (dgK k') (passedOf c) c.instr.data.data.toList ++ behind c).toArray⟩ := by
    rw [buf]
    refine ByteArray.ext (Array.toList_inj.mp ?_)
    exact buffer_model b l
  have r : c.start.mem.rodata = .empty := ro
  have h : c.start.mem.heap = ⟨Array.replicate 32768 0⟩ := by show Svm.Bytes.zeros c.env.heapSize = _; rw [heap]; rfl
  have s : c.start.mem.stack = ⟨Array.replicate 262144 0⟩ := rfl
  unfold guest memWith
  rw [i, r, h, s]

/-- **It is the memory of the vault's proofs**, when the runtime writes no addresses of accounts behind the program's. -/
theorem start_model (o : c.Older) (l : c.Clean) (heap : c.env.heapSize = 32768) (ro : c.rp.loaded.image.extract 0 c.rp.loaded.rodataSz = .empty) (buf : inputOf_ c.start.mem = c.sr.buffer)
    (plain : c.env.features.active .direct_account_pointers_in_program_input = false) {k : Svm.Pubkey} (hk : c.table.programKey? c.instr = some k) :
    guest c.start.mem = Vault.inputOf (worldOf (look c.table B)) (dgK k) (passedOf c) c.instr.data.data.toList := by
  have e : behind c = [] := by unfold behind; rw [plain]; rfl
  rw [start_is (B := B) o l heap ro buf hk, e, List.append_nil]; rfl
end

#assert_std_axioms start_is start_model
end SolanaLift.Ran
