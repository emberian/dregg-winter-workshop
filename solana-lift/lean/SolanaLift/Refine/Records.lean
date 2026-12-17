import SolanaLift.Refine.Return
import SolanaLift.Refine.Input

/-!
# Account records of any instruction whose accounts are first references

`transfer_input` and `transfer_deserialize` treat the three records of an
owner `Transfer`. This file does the same for any number of account
positions, none repeating an earlier one, under the aligned layout with
copied data:

* `recOff a i`: where record `i` starts, from the data lengths of the
  accounts before it.
* `records_at`: the buffer `Svm.serializeParameters` builds holds, at
  `recOff a i`, the full record of account `i` (`RecordAt`).
* `deserialize_fresh`: when every record in the buffer a program leaves
  still carries its account's lamports, data length and owner, the runtime's
  read-back writes each account's data bytes back and nothing else
  (`writeBack`).
* `deserialize_frame`: the same, given only that the program changed no byte
  outside the accounts' data bytes. This is the form a leaf of a program that
  changes account data and nothing else (token transfers, mints, burns)
  discharges.
-/

namespace SolanaLift.Refine
open Trjitt Trjitt.Sbpf Trjitt.Decompile

set_option autoImplicit false

/-! ## Pieces of pieces -/

theorem Seg.trans {b y x : ByteArray} {off o : Nat} (h₁ : Seg b off y) (h₂ : Seg y o x) :
    Seg b (off + o) x :=
  ⟨by have := h₁.fits; have := h₂.fits; omega, fun i hi => by
    rw [Nat.add_assoc, h₁.get (o + i) (by have := h₂.fits; omega)]
    exact h₂.get i hi⟩

/-- A piece of a buffer stays a piece of any buffer that agrees with it on
    the piece's bytes and has the same size. -/
theorem Seg.frame {b b' x : ByteArray} {off : Nat} (h : Seg b off x) (size : b'.size = b.size)
    (same : ∀ i, i < x.size → b'.get! (off + i) = b.get! (off + i)) : Seg b' off x :=
  ⟨by rw [size]; exact h.fits, fun i hi => by rw [same i hi]; exact h.get i hi⟩

theorem getD_get? {α : Type} [Inhabited α] (xs : Array α) (j : Nat) (h : j < xs.size) :
    xs[j]? = some (xs.getD j default) := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  rfl

/-! ## Indices, offsets, the write-back -/

/-- The transaction index of account position `i`. -/
def idxOf (instr : Svm.InstrInfo) (i : Nat) : Nat := (instr.accounts.getD i default).indexInTxn

/-- Where record `i` starts: after the account count and the records of
    positions `0 ..< i`, each its header, data, growth space padded to eight
    bytes, and `rent_epoch`. -/
def recOff (a : Nat → Svm.Account) : Nat → Nat
  | 0 => 8
  | i + 1 => recOff a i + (Layout.aligned (a i).data.size + 10336)

theorem recOff_mono (a : Nat → Svm.Account) : ∀ m i, m ≤ i → recOff a m ≤ recOff a i := by
  intro m i h
  induction i with
  | zero => rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | succ i ih =>
    rcases Nat.lt_or_ge m (i + 1) with lt | ge
    · have := ih (by omega); simp only [recOff]; omega
    · rw [Nat.le_antisymm h ge]; exact Nat.le_refl _

theorem recOff_succ_ge (a : Nat → Svm.Account) (i : Nat) :
    recOff a i + 88 + (a i).data.size ≤ recOff a (i + 1) := by
  simp only [recOff, Layout.aligned]
  omega

/-- The bytes of record `i`'s header lie in no record's data bytes. -/
theorem header_outside (a : Nat → Svm.Account) (i j m : Nat) (lo : recOff a i ≤ j)
    (hi : j < recOff a i + 88) :
    ¬ (recOff a m + 88 ≤ j ∧ j < recOff a m + 88 + (a m).data.size) := by
  rintro ⟨l, r⟩
  rcases Nat.lt_trichotomy m i with lt | eq | gt
  · have := recOff_succ_ge a m
    have := recOff_mono a (m + 1) i lt
    omega
  · subst eq; omega
  · have := recOff_mono a (i + 1) m gt
    have := recOff_succ_ge a i
    omega

/-- The accounts after the read-back of positions `0 ..< i`: each one's data
    replaced by its record's data bytes in `buf`. -/
def writeBack (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (buf : ByteArray) (a : Nat → Svm.Account) :
    Nat → Svm.TxnCtx
  | 0 => t
  | i + 1 => (writeBack t instr buf a i).setAccount (idxOf instr i)
      { a i with data := recordData buf (recOff a i) (a i).data.size }

/-- The transaction indices the read-back has seen after `i` positions. -/
def seenUpTo (instr : Svm.InstrInfo) : Nat → Array Nat
  | 0 => #[]
  | i + 1 => (seenUpTo instr i).push (idxOf instr i)

theorem seenUpTo_not (instr : Svm.InstrInfo) (x : Nat) :
    ∀ i, (∀ j, j < i → idxOf instr j ≠ x) → (seenUpTo instr i).contains x = false := by
  intro i
  induction i with
  | zero => intro _; simp [seenUpTo]
  | succ i ih =>
    intro h
    simp only [seenUpTo, Array.contains_push, ih (fun j hj => h j (by omega)), Bool.false_or,
      beq_eq_false_iff_ne]
    exact fun e => h i (by omega) e.symm

theorem writeBack_keys (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (buf : ByteArray)
    (a : Nat → Svm.Account) : ∀ i, (writeBack t instr buf a i).keys = t.keys ∧
      (writeBack t instr buf a i).resizeDelta = t.resizeDelta
  | 0 => ⟨rfl, rfl⟩
  | i + 1 => writeBack_keys t instr buf a i

/-- Positions not yet written still hold their accounts. -/
theorem writeBack_get {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {buf : ByteArray}
    {a : Nat → Svm.Account} {n : Nat}
    (hacc : ∀ i, i < n → t.accounts[idxOf instr i]? = some (a i))
    (distinct : ∀ j m, j < m → m < n → idxOf instr j ≠ idxOf instr m) :
    ∀ i m, i ≤ m → m < n → (writeBack t instr buf a i).accounts[idxOf instr m]? = some (a m) := by
  intro i
  induction i with
  | zero => intro m _ hm; exact hacc m hm
  | succ i ih =>
    intro m hle hm
    show (Svm.TxnCtx.setAccount _ _ _).accounts[_]? = _
    rw [setAccount_get _ (ih i (Nat.le_refl i) (by omega)), ite_eq_right (distinct i m (by omega) hm)]
    exact ih m (by omega) hm

/-! ## The loop of the read-back -/

theorem forIn_M {β : Type} (Inv : Nat → β → Svm.TxnCtx → Prop)
    (f : Nat → β → Svm.Deserialize.M (ForInStep β)) (stop : Nat)
    (step : ∀ i b t, i < stop → Inv i b t →
      ∃ b' t', (f i b).run.run t = (.ok (.yield b'), t') ∧ Inv (i + 1) b' t') :
    ∀ k a b t, a + k ≤ stop → Inv a b t →
      ∃ b' t', (forIn (List.range' a k) b f).run.run t = (.ok b', t') ∧ Inv (a + k) b' t' := by
  intro k
  induction k with
  | zero => intro a b t _ h; exact ⟨b, t, rfl, h⟩
  | succ k ih =>
    intro a b t le h
    obtain ⟨b₁, t₁, e₁, h₁⟩ := step a b t (by omega) h
    obtain ⟨b₂, t₂, e₂, h₂⟩ := ih (a + 1) b₁ t₁ (by omega) h₁
    refine ⟨b₂, t₂, ?_, by rw [show a + (k + 1) = a + 1 + k by omega]; exact h₂⟩
    rw [List.range'_succ, List.forIn_cons, M_bind_ok _ _ e₁]
    exact e₂

/-- What the read-back needs of each record of the buffer the program left:
    its lamports, data length and owner are the account's, its data fits, and
    the data length is within the runtime's limit. -/
structure RecordKept (b : ByteArray) (off : Nat) (a : Svm.Account) : Prop where
  lamports : Svm.loadLE b (off + Svm.AlignedRecord.lamportsOff) 8 = a.lamports
  len : Svm.loadLE b (off + Svm.AlignedRecord.dataLenOff) 8 = a.data.size
  fits : off + Svm.AlignedRecord.dataOff + a.data.size ≤ b.size
  owner : b.extract (off + Svm.AlignedRecord.ownerOff) (off + Svm.AlignedRecord.ownerOff + 32) =
    a.owner.bytes
  big : a.data.size ≤ Svm.maxPermittedDataLength

/-- Distinct positions name distinct accounts when every position is a first
    reference. -/
theorem fresh_distinct {instr : Svm.InstrInfo}
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none) :
    ∀ j m, j < m → m < instr.accounts.size → idxOf instr j ≠ idxOf instr m :=
  fun j m hj hm => fresh_ne instr.accounts m j hj hm (fresh m hm)

set_option maxHeartbeats 1000000 in
/-- **The read-back of an instruction whose accounts are first references.**
    Each account position `i` names a distinct account `a i`. If every record
    of the buffer `b'` the program left keeps its account's lamports, data
    length and owner, and each account either may be changed by the program
    (writable and owned by it) or keeps its data bytes, then
    `Svm.deserializeParameters` succeeds and writes each account's record data
    back: `writeBack`. -/
theorem deserialize_fresh (cfg : Svm.SerializeCfg) (hc : cfg.vasAdjust = false) (t : Svm.TxnCtx)
    (instr : Svm.InstrInfo) (preLens : Array Nat) (b' : ByteArray) (a : Nat → Svm.Account)
    {pk : Svm.Pubkey} (prog : t.programKey? instr = some pk)
    (growth : t.resizeDelta ≤ Svm.maxAccountDataAllocsPerTxn)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (a i))
    (hpre : ∀ i, i < instr.accounts.size → preLens.getD i 0 = (a i).data.size)
    (kept : ∀ i, i < instr.accounts.size → RecordKept b' (recOff a i) (a i))
    (mayWrite : ∀ i, i < instr.accounts.size →
      ((instr.accounts.getD i default).isWritable = true ∧ (a i).owner = pk) ∨
        recordData b' (recOff a i) (a i).data.size = (a i).data) :
    Svm.deserializeParameters cfg t instr false preLens b' =
      (.ok (), writeBack t instr b' a instr.accounts.size) := by
  have distinct := fresh_distinct fresh
  obtain ⟨st, t', loop, ⟨hst, ht'⟩⟩ := forIn_M
    (fun i (st : Nat × Array Nat) s =>
      st = (recOff a i, seenUpTo instr i) ∧ s = writeBack t instr b' a i)
    (Svm.Deserialize.abiV1Step cfg instr preLens b') instr.accounts.size
    (by
      rintro i st s hi ⟨rfl, rfl⟩
      have hia := getD_get? instr.accounts i hi
      have cur := writeBack_get (buf := b') hacc distinct i i (Nat.le_refl i) hi
      obtain ⟨keys, resize⟩ := writeBack_keys t instr b' a i
      have k := kept i hi
      have prog' : (writeBack t instr b' a i).programKey? instr = some pk := by
        rw [show (writeBack t instr b' a i).programKey? instr =
          (writeBack t instr b' a i).keys[instr.programIdx]? from rfl, keys]
        exact prog
      have step := abiV1Step_data cfg hc instr preLens b' i (recOff a i) (seenUpTo instr i)
        (writeBack t instr b' a i) (instr.accounts.getD i default) (a i) hia cur
        (seenUpTo_not instr _ i (fun j hj => distinct j i hj hi)) (hpre i hi) k.lamports k.len
        k.big k.fits k.owner
        (by
          rcases mayWrite i hi with ⟨wr, own⟩ | same
          · exact .inl (canResize_ok hia cur prog' wr own k.big (by rw [resize]; exact growth))
          · exact .inr same)
      refine ⟨_, _, step, ?_, rfl⟩
      simp only [recOff, seenUpTo, idxOf, Prod.mk.injEq, and_true]
      simp only [Svm.AlignedRecord.dataOff, Svm.AlignedRecord.rentEpochSize,
        Svm.AlignedRecord.dataLenOff, Svm.AlignedRecord.lamportsOff, Svm.AlignedRecord.ownerOff,
        Svm.AlignedRecord.keyOff, Svm.maxPermittedDataIncrease, Svm.Bytes.alignUp,
        Svm.bpfAlignOfU128, Layout.aligned]
      omega)
    instr.accounts.size 0 (8, #[]) t (by omega) ⟨rfl, rfl⟩
  unfold Svm.deserializeParameters
  simp only [Bool.false_eq_true, ite_false]
  unfold Svm.Deserialize.abiV1
  rw [Std.Legacy.Range.forIn_eq_forIn_range',
    show List.range' ([0:instr.accounts.size] : Std.Legacy.Range).start
        ([0:instr.accounts.size] : Std.Legacy.Range).size ([0:instr.accounts.size] : Std.Legacy.Range).step =
        List.range' 0 instr.accounts.size 1 by simp [Std.Legacy.Range.size],
    M_bind_ok _ _ loop, ht', Nat.zero_add]
  rfl

/-! ## The records the runtime serializes -/

theorem legacyRecord_fresh {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {i : Nat} {a : Svm.Account}
    {k : Svm.Pubkey}
    (fresh : Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : t.accounts[idxOf instr i]? = some a) (hkey : t.keys[idxOf instr i]? = some k) :
    legacyRecord t instr i = fullRecord (instr.accounts.getD i default).isSigner
      (instr.accounts.getD i default).isWritable k a := by
  simp only [idxOf] at hacc hkey
  simp only [legacyRecord, fresh, hacc, hkey, Option.getD_some, fullRecord]

theorem legacyRecords_seg (t : Svm.TxnCtx) (instr : Svm.InstrInfo) :
    ∀ n i, i < n → Seg (legacyRecords t instr n) (legacyRecords t instr i).size (legacyRecord t instr i)
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, i, h => by
    have whole : Seg (legacyRecords t instr n ++ legacyRecord t instr n) 0
        (legacyRecords t instr n ++ legacyRecord t instr n) := Seg.refl _
    show Seg (legacyRecords t instr n ++ legacyRecord t instr n) _ _
    by_cases e : i = n
    · subst e
      exact whole.inr.at (Nat.zero_add _)
    · exact (whole.inl.trans (legacyRecords_seg t instr n i (by omega))).at (Nat.zero_add _)

/-- With every position a first reference resolving to `a i`, record `i`
    starts at `recOff a i`. -/
theorem legacyRecords_size {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {a : Nat → Svm.Account}
    {k : Nat → Svm.Pubkey}
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (a i))
    (hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (k i)) :
    ∀ i, i ≤ instr.accounts.size → 8 + (legacyRecords t instr i).size = recOff a i
  | 0, _ => rfl
  | i + 1, h => by
    show 8 + (legacyRecords t instr i ++ legacyRecord t instr i).size = _
    rw [ByteArray.size_append, legacyRecord_fresh (fresh i (by omega)) (hacc i (by omega))
      (hkey i (by omega)), fullRecord_size, ← Nat.add_assoc,
      legacyRecords_size fresh hacc hkey i (by omega)]
    rfl

/-- **The runtime's buffer holds every account's record.** For an
    instruction whose positions are all first references resolving to the
    accounts `a i` at the addresses `k i`, a buffer that begins with the
    account count and the records `Svm.serializeParameters` writes
    (`serialize_legacy`) holds the full record of account `i` at
    `recOff a i`. -/
theorem records_at {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {a : Nat → Svm.Account}
    {k : Nat → Svm.Pubkey} {b : ByteArray}
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (a i))
    (hkey : ∀ i, i < instr.accounts.size → t.keys[idxOf instr i]? = some (k i))
    (seg : Seg b 0 (Svm.Bytes.u64le instr.accounts.size ++ legacyRecords t instr instr.accounts.size))
    (i : Nat) (hi : i < instr.accounts.size) :
    RecordAt b (recOff a i) (instr.accounts.getD i default).isSigner (k i) (a i) := by
  have r := seg.inr.trans (legacyRecords_seg t instr _ i hi)
  rw [legacyRecord_fresh (fresh i hi) (hacc i hi) (hkey i hi), u64le_size] at r
  exact recordAt (r.at (by rw [← legacyRecords_size fresh hacc hkey i (by omega)]))

/-! ## The read-back, from the frame of the run -/

/-- **The read-back after a run that changed only account data.** Each
    account's record was in the input `b` (`records_at`). If the buffer `b'`
    the program left has the same size and agrees with `b` outside every
    account's data bytes, and each account the program wrote is writable and
    owned by it (or kept its data), then `Svm.deserializeParameters` writes
    each account's new data bytes back and nothing else. -/
theorem deserialize_frame (cfg : Svm.SerializeCfg) (hc : cfg.vasAdjust = false) (t : Svm.TxnCtx)
    (instr : Svm.InstrInfo) (preLens : Array Nat) (b b' : ByteArray) (a : Nat → Svm.Account)
    {pk : Svm.Pubkey} (prog : t.programKey? instr = some pk)
    (growth : t.resizeDelta ≤ Svm.maxAccountDataAllocsPerTxn)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (a i))
    (hpre : ∀ i, i < instr.accounts.size → preLens.getD i 0 = (a i).data.size)
    (R : ∀ i, i < instr.accounts.size → ∃ s k, RecordAt b (recOff a i) s k (a i))
    (lam : ∀ i, i < instr.accounts.size → (a i).lamports < 2 ^ 64)
    (big : ∀ i, i < instr.accounts.size → (a i).data.size ≤ Svm.maxPermittedDataLength)
    (size : b'.size = b.size)
    (frame : ∀ j, (∀ i, i < instr.accounts.size →
      ¬ (recOff a i + 88 ≤ j ∧ j < recOff a i + 88 + (a i).data.size)) → b'.get! j = b.get! j)
    (mayWrite : ∀ i, i < instr.accounts.size →
      ((instr.accounts.getD i default).isWritable = true ∧ (a i).owner = pk) ∨
        recordData b' (recOff a i) (a i).data.size = (a i).data) :
    Svm.deserializeParameters cfg t instr false preLens b' =
      (.ok (), writeBack t instr b' a instr.accounts.size) := by
  refine deserialize_fresh cfg hc t instr preLens b' a prog growth fresh hacc hpre (fun i hi => ?_)
    mayWrite
  obtain ⟨sg, k, r⟩ := R i hi
  have hdr : ∀ x, x < 88 → b'.get! (recOff a i + x) = b.get! (recOff a i + x) := fun x hx =>
    frame _ fun m _ => header_outside a i _ m (by omega) (by omega)
  have read : ∀ o, o + 8 ≤ 88 → readU64LE b' (recOff a i + o) = readU64LE b (recOff a i + o) :=
    fun o ho => read64_congr fun x hx => by
      rw [Nat.add_assoc]; exact hdr (o + x) (by omega)
  have bg := big i hi
  unfold Svm.maxPermittedDataLength at bg
  refine ⟨?_, ?_, ?_, ?_, big i hi⟩
  · show Svm.loadLE b' (recOff a i + 72) 8 = _
    rw [loadLE8, read 72 (by omega), r.lamports, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (lam i hi)]
  · show Svm.loadLE b' (recOff a i + 80) 8 = _
    rw [loadLE8, read 80 (by omega), r.len, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · show recOff a i + 88 + _ ≤ _
    rw [size]; have := r.fits; omega
  · have o := (r.ownerSeg.frame size fun x hx => by
      rw [Svm.Pubkey.size_eq] at hx
      rw [Nat.add_assoc]; exact hdr (40 + x) (by omega)).extract
    rw [Svm.Pubkey.size_eq] at o
    exact o

end SolanaLift.Refine
