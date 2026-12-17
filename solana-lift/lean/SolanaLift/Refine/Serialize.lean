import Svm.Spec.Runtime.Serialize

/-!
# The runtime's input buffer, without the loop

`Svm.serializeParameters` builds the program's input with a loop over the
instruction's accounts and mutable serializer state. For the layout mainnet
uses (ABI v1, `virtual_address_space_adjustments` off) this file proves what
that loop produces:

* `legacyRecord` is the record of one account position: a duplicate marker,
  or header, data, 10 KiB of growth space with alignment, and `rent_epoch`;
  `legacyRecords` concatenates them.
* `serialize_legacy`: when every first reference resolves to an account and
  a key, serialization succeeds; the buffer is the account count, the
  records, the instruction data with its length, the program id, and a tail
  (empty, or the SIMD-0449 pointers, at most 7 + 8n bytes); the address space is one writable
  region at offset 0 holding exactly the buffer; the instruction-data address
  and the recorded data lengths are the ones the layout gives.

Nothing here is specific to a program or to an account count.
-/

namespace SolanaLift.Refine
open Svm

set_option autoImplicit false

/-! ## Loops over a range, in `Except` -/

/-- A loop whose body never fails or stops early under an invariant runs to
    the end and keeps the invariant. -/
theorem forIn_range'_inv {ε β : Type} (Inv : Nat → β → Prop)
    (f : Nat → β → Except ε (ForInStep β)) (stop : Nat)
    (step : ∀ i b, i < stop → Inv i b → ∃ b', f i b = .ok (.yield b') ∧ Inv (i + 1) b') :
    ∀ (k a : Nat) (b : β), a + k ≤ stop → Inv a b →
      ∃ b', forIn (List.range' a k) b f = .ok b' ∧ Inv (a + k) b' := by
  intro k
  induction k with
  | zero => intro a b _ h; exact ⟨b, rfl, h⟩
  | succ k ih =>
    intro a b le h
    obtain ⟨b₁, e₁, h₁⟩ := step a b (by omega) h
    obtain ⟨b₂, e₂, h₂⟩ := ih (a + 1) b₁ (by omega) h₁
    refine ⟨b₂, ?_, by rw [show a + (k + 1) = a + 1 + k by omega]; exact h₂⟩
    rw [List.range'_succ, List.forIn_cons, e₁]
    exact e₂

/-- The same for a loop over `[:n]` followed by the rest of a `do` block. -/
theorem forIn_range_bind {ε β γ : Type} (Inv : Nat → β → Prop)
    (f : Nat → β → Except ε (ForInStep β)) (n : Nat) (b : β) (k : β → Except ε γ) (Q : γ → Prop)
    (step : ∀ i b, i < n → Inv i b → ∃ b', f i b = .ok (.yield b') ∧ Inv (i + 1) b')
    (h : Inv 0 b) (cont : ∀ b', Inv n b' → ∃ c, k b' = .ok c ∧ Q c) :
    ∃ c, (forIn [:n] b f >>= k) = .ok c ∧ Q c := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  obtain ⟨b', e, inv⟩ := forIn_range'_inv Inv f n step n 0 b (by omega) h
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Nat.zero_add] at e inv ⊢
  rw [e]
  exact cont b' inv

/-! ## The records -/

/-- The record of account position `i` in the aligned layout with copied
    data: a repeated reference is its first position and seven bytes of
    padding; a first reference is the header, the data, the growth space
    padded to eight bytes, and `rent_epoch` as `u64::MAX`. -/
def legacyRecord (t : TxnCtx) (instr : InstrInfo) (i : Nat) : ByteArray :=
  let ia := instr.accounts.getD i default
  match Serialize.duplicateOf instr.accounts i ia with
  | some first => ByteArray.mk #[UInt8.ofNat first] ++ Bytes.zeros (AlignedRecord.duplicateSize - 1)
  | none =>
    let acc := t.accounts[ia.indexInTxn]?.getD default
    let k := t.keys[ia.indexInTxn]?.getD default
    AlignedRecord.header ia.isSigner ia.isWritable acc.executable k acc.owner acc.lamports
        acc.data.size ++ acc.data ++
      Bytes.zeros (maxPermittedDataIncrease +
        (Bytes.alignUp acc.data.size bpfAlignOfU128 - acc.data.size)) ++
      Bytes.u64le (2 ^ 64 - 1)

/-- The records of positions `0 ..< n`. -/
def legacyRecords (t : TxnCtx) (instr : InstrInfo) : Nat → ByteArray
  | 0 => ByteArray.empty
  | n + 1 => legacyRecords t instr n ++ legacyRecord t instr n

/-- The data length the serializer records for position `i`: zero for a
    repeated reference. -/
def legacyPreLen (t : TxnCtx) (instr : InstrInfo) (i : Nat) : Nat :=
  let ia := instr.accounts.getD i default
  match Serialize.duplicateOf instr.accounts i ia with
  | some _ => 0
  | none => (t.accounts[ia.indexInTxn]?.getD default).data.size

/-- The address the serializer records for position `i` (`AccMeta.vmAddr`):
    where the record of the position's first reference starts. -/
def legacyAddr (t : TxnCtx) (instr : InstrInfo) (i : Nat) : Nat :=
  inputRegionStart.toNat + 8 + (legacyRecords t instr
    ((Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default)).getD i)).size

/-- The record addresses of positions `0 ..< n`, as SIMD-0449 appends them. -/
def legacyPtrs (t : TxnCtx) (instr : InstrInfo) : Nat → ByteArray
  | 0 => ByteArray.empty
  | n + 1 => legacyPtrs t instr n ++ Bytes.u64le (legacyAddr t instr n)

/-- What the serializer writes after the program id: nothing, or, with
    account pointers (`ptrs`, SIMD-0449), zeros up to an eight-byte boundary
    of the address space and each position's record address. -/
def legacyTail (ptrs : Bool) (t : TxnCtx) (instr : InstrInfo) : ByteArray :=
  let cur := inputRegionStart.toNat +
    (8 + (legacyRecords t instr instr.accounts.size).size + 8 + instr.data.size + 32)
  if ptrs then
    Bytes.zeros (Bytes.alignUp cur bpfAlignOfU128 - cur) ++ legacyPtrs t instr instr.accounts.size
  else ByteArray.empty

/-- A repeated reference names an earlier position, and that position is a
    first reference. -/
theorem duplicateOf_first (accounts : Array InstrAccount) (i f : Nat)
    (h : Serialize.duplicateOf accounts i (accounts.getD i default) = some f) :
    f < i ∧ f < accounts.size ∧
      Serialize.duplicateOf accounts f (accounts.getD f default) = none := by
  unfold Serialize.duplicateOf at h ⊢
  obtain ⟨hf, hp, hmin⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  have hlen := hf
  rw [List.length_take, Array.length_toList] at hlen
  have hfi : f < i := by omega
  have hfs : f < accounts.size := by omega
  have gf : accounts.getD f default = (accounts.toList.take i)[f] := by
    rw [List.getElem_take, Array.getElem_toList, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hfs]
    rfl
  refine ⟨hfi, hfs, List.findIdx?_eq_none_iff.2 fun x hx => ?_⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_iff_getElem.1 hx
  rw [List.length_take, Array.length_toList] at hg
  have := hmin g (by omega)
  rw [beq_iff_eq] at hp this
  rw [gf, hp, beq_eq_false_iff_ne, List.getElem_take]
  rw [List.getElem_take] at this
  exact this

private theorem u64le_size (v : Nat) : (Bytes.u64le v).size = 8 := by
  simp [Bytes.le, Bytes.zeros, Bytes.size_mk]

theorem legacyPtrs_size (t : TxnCtx) (instr : InstrInfo) :
    ∀ n, (legacyPtrs t instr n).size = 8 * n
  | 0 => rfl
  | n + 1 => by
    rw [legacyPtrs, ByteArray.size_append, legacyPtrs_size t instr n, u64le_size]
    omega

theorem legacyTail_size_le (ptrs : Bool) (t : TxnCtx) (instr : InstrInfo) :
    (legacyTail ptrs t instr).size ≤ 7 + 8 * instr.accounts.size := by
  unfold legacyTail
  split
  · simp only [ByteArray.size_append, legacyPtrs_size, Bytes.zeros, Bytes.size_mk,
      Array.size_replicate, Bytes.alignUp, bpfAlignOfU128]
    omega
  · exact Nat.zero_le _

/-- Every first reference of the instruction names an account and a key of
    the transaction. Discharged by transaction loading: instruction account
    indices are below the number of loaded accounts. -/
def Resolves (t : TxnCtx) (instr : InstrInfo) : Prop :=
  ∀ i, i < instr.accounts.size →
    Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none →
      (t.accounts[(instr.accounts.getD i default).indexInTxn]?).isSome ∧
      (t.keys[(instr.accounts.getD i default).indexInTxn]?).isSome

/-- The single region of a legacy serialization. -/
def wholeRegion (size : Nat) : RegionDesc :=
  { bufOff := 0, regionSz := size, addressSpaceReserved := size, writable := true, vaddrOffset := 0,
    account := none, direct := false }

/-- The input region that maps a whole buffer, writable, at offset 0. -/
def wholeInput (b : ByteArray) : InputRegion :=
  { vaddrOffset := 0, data := b, addressSpaceReserved := b.size, writable := true, hostBase := 0 }

private structure Inv₁ (t : TxnCtx) (instr : InstrInfo) (i : Nat)
    (st : Serialize.St × Array AccMeta × Array Nat) : Prop where
  regions : st.1.regions = #[]
  start : st.1.regionStart = 0
  buf : st.1.buf = Bytes.u64le instr.accounts.size ++ legacyRecords t instr i
  size : st.2.2.size = instr.accounts.size
  pre : ∀ j, j < i → st.2.2.getD j 0 = legacyPreLen t instr j
  rest : ∀ j, i ≤ j → st.2.2.getD j 0 = 0
  msize : st.2.1.size = instr.accounts.size
  addr : ∀ j, j < i → (st.2.1.getD j default).vmAddr = legacyAddr t instr j

private theorem getD_set! {α : Type} (xs : Array α) (i j : Nat) (v d : α) (hi : i < xs.size) :
    (xs.set! i v).getD j d = if i = j then v else xs.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    hi, ite_true]
  split <;> rfl

private theorem vaddr_flat (s : Serialize.St) (h₁ : s.regions = #[]) (h₂ : s.regionStart = 0) :
    s.vaddr = inputRegionStart.toNat + s.buf.size := by
  simp [Serialize.St.vaddr, Serialize.St.regionsEnd, h₁, h₂]

private structure Inv₂ (base : ByteArray) (t : TxnCtx) (instr : InstrInfo) (i : Nat)
    (st : Serialize.St) : Prop where
  regions : st.regions = #[]
  start : st.regionStart = 0
  buf : st.buf = base ++ legacyPtrs t instr i

/-- **Legacy serialization, in closed form.** -/
theorem writeParameters_legacy (cfg : SerializeCfg) (hc : cfg.vasAdjust = false) (t : TxnCtx)
    (instr : InstrInfo) (pk : Pubkey) (res : Resolves t instr) :
    ∃ sr, Serialize.writeParameters cfg t instr false pk = .ok sr ∧
      sr.regions = #[wholeRegion sr.buffer.size] ∧
      sr.buffer = Bytes.u64le instr.accounts.size ++
        legacyRecords t instr instr.accounts.size ++ Bytes.u64le instr.data.size ++ instr.data ++
        pk.bytes ++ legacyTail cfg.directAccountPointers t instr ∧
      sr.instrDataAddr = inputRegionStart.toNat +
        (8 + (legacyRecords t instr instr.accounts.size).size + 8) ∧
      sr.preLens.size = instr.accounts.size ∧
      ∀ j, j < instr.accounts.size → sr.preLens.getD j 0 = legacyPreLen t instr j := by
  unfold Serialize.writeParameters
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, hc, Serialize.writeAccount,
    ite_true]
  refine forIn_range_bind (Inv₁ t instr) _ _ _ _ _ ?step ?init ?cont
  case step =>
      rintro i ⟨s, metas, pre⟩ hi inv
      have hrec : legacyRecords t instr (i + 1) = legacyRecords t instr i ++ legacyRecord t instr i :=
        rfl
      have hms : i < metas.size := by have := inv.msize; simp only at this; omega
      cases hd : Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
      | some first =>
        obtain ⟨hfi, -, hff⟩ := duplicateOf_first instr.accounts i first hd
        refine ⟨_, rfl, inv.regions, inv.start, ?_, inv.size, ?_, fun j hj => inv.rest j (by omega),
          ?_, ?_⟩
        · show s.buf ++ _ = _
          rw [inv.buf, hrec, ByteArray.append_assoc]
          simp only [legacyRecord, hd]
        · intro j hj
          by_cases e : j = i
          · subst e
            rw [inv.rest j (Nat.le_refl j)]
            simp only [legacyPreLen, hd]
          · exact inv.pre j (by omega)
        · show (metas.set! i _).size = _
          rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
          exact inv.msize
        · intro j hj
          show ((metas.set! i (metas.getD first default)).getD j default).vmAddr = _
          rw [getD_set! _ _ _ _ _ hms]
          by_cases e : i = j
          · subst e
            rw [ite_eq_left rfl]
            have := inv.addr first hfi
            simp only at this
            rw [this]
            simp only [legacyAddr, hd, hff, Option.getD_some, Option.getD_none]
          · rw [ite_eq_right e]
            exact inv.addr j (by omega)
      | none =>
        obtain ⟨ha, hk⟩ := res i hi hd
        obtain ⟨acc, ha⟩ := Option.isSome_iff_exists.1 ha
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
        simp only [ha, hk]
        refine ⟨_, rfl, inv.regions, inv.start, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · show s.buf ++ _ ++ _ ++ _ ++ _ = _
          rw [inv.buf, hrec]
          simp only [legacyRecord, hd, ha, hk, Option.getD_some, ByteArray.append_assoc]
        · show (pre.set! i _).size = _
          rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
          exact inv.size
        · intro j hj
          show (pre.set! i _).getD j 0 = _
          have hsz : i < pre.size := by have := inv.size; simp only at this; omega
          rw [getD_set! _ _ _ _ _ hsz]
          by_cases e : i = j
          · subst e
            simp only [ite_true, legacyPreLen, hd, ha, Option.getD_some]
          · rw [ite_eq_right e]
            exact inv.pre j (by omega)
        · intro j hj
          show (pre.set! i _).getD j 0 = _
          have hsz : i < pre.size := by have := inv.size; simp only at this; omega
          rw [getD_set! _ _ _ _ _ hsz, ite_eq_right (by omega)]
          exact inv.rest j (by omega)
        · show (metas.set! i _).size = _
          rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
          exact inv.msize
        · intro j hj
          show ((metas.set! i _).getD j default).vmAddr = _
          rw [getD_set! _ _ _ _ _ hms]
          by_cases e : i = j
          · subst e
            rw [ite_eq_left rfl]
            show s.vaddr = _
            rw [vaddr_flat s inv.regions inv.start, inv.buf]
            simp only [legacyAddr, hd, Option.getD_none, ByteArray.size_append, u64le_size]
            omega
          · rw [ite_eq_right e]
            exact inv.addr j (by omega)
  case init =>
    exact ⟨rfl, rfl, by simp [Serialize.St.push, legacyRecords], by simp,
      fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ => by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl,
      by simp, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  rintro ⟨s, metas, pre⟩ inv
  have hreg := inv.regions
  have hstart := inv.start
  have hbuf := inv.buf
  have haddr := inv.addr
  simp only at hreg hstart hbuf haddr
  have whole : ∀ s' : Serialize.St, s'.regions = #[] → s'.regionStart = 0 →
      (s'.pushRegion s'.regionStart (s'.buf.size - s'.regionStart)
        (s'.buf.size - s'.regionStart) true none false).regions = #[wholeRegion s'.buf.size] := by
    intro s' h₁ h₂
    simp [Serialize.St.pushRegion, Serialize.St.regionsEnd, h₁, h₂, wholeRegion]
  have addr : (s.push (Bytes.u64le instr.data.size)).vaddr =
      inputRegionStart.toNat + (8 + (legacyRecords t instr instr.accounts.size).size + 8) := by
    rw [vaddr_flat (s.push (Bytes.u64le instr.data.size)) hreg hstart]
    show _ + (s.buf ++ _).size = _
    rw [hbuf]
    simp [ByteArray.size_append, u64le_size]
  have base : (((s.push (Bytes.u64le instr.data.size)).push instr.data).push pk.bytes).buf =
      Bytes.u64le instr.accounts.size ++ legacyRecords t instr instr.accounts.size ++
        Bytes.u64le instr.data.size ++ instr.data ++ pk.bytes := by
    show s.buf ++ _ ++ _ ++ _ = _
    rw [hbuf]
  have cur : (((s.push (Bytes.u64le instr.data.size)).push instr.data).push pk.bytes).vaddr =
      inputRegionStart.toNat +
        (8 + (legacyRecords t instr instr.accounts.size).size + 8 + instr.data.size + 32) := by
    rw [vaddr_flat (((s.push (Bytes.u64le instr.data.size)).push instr.data).push pk.bytes) hreg hstart,
      base]
    simp only [ByteArray.size_append, u64le_size, Pubkey.size_eq]
  by_cases hp : cfg.directAccountPointers = true
  · simp only [hp, ite_true, cur]
    refine forIn_range_bind (Inv₂ (Bytes.u64le instr.accounts.size ++
      legacyRecords t instr instr.accounts.size ++ Bytes.u64le instr.data.size ++ instr.data ++
      pk.bytes ++ Bytes.zeros (Bytes.alignUp (inputRegionStart.toNat +
        (8 + (legacyRecords t instr instr.accounts.size).size + 8 + instr.data.size + 32))
        bpfAlignOfU128 - (inputRegionStart.toNat +
        (8 + (legacyRecords t instr instr.accounts.size).size + 8 + instr.data.size + 32))))
      t instr) _ _ _ _ _ ?_ ?_ ?_
    · rintro i s' hi ⟨h₁, h₂, h₃⟩
      refine ⟨_, rfl, h₁, h₂, ?_⟩
      show s'.buf ++ _ = _
      rw [h₃, haddr i hi]
      simp only [legacyPtrs, ByteArray.append_assoc]
    · refine ⟨hreg, hstart, ?_⟩
      show (((s.push (Bytes.u64le instr.data.size)).push instr.data).push pk.bytes).buf ++ _ = _
      rw [base]
      simp only [legacyPtrs, ByteArray.append_empty]
    rintro s₂ ⟨h₁, h₂, h₃⟩
    refine ⟨_, rfl, whole s₂ h₁ h₂, ?_, addr, inv.size, inv.pre⟩
    show s₂.buf = _
    rw [h₃]
    simp only [legacyTail, ite_true, ByteArray.append_assoc]
  · simp only [hp]
    refine ⟨_, rfl, whole _ hreg hstart, ?_, addr, inv.size, inv.pre⟩
    show (((s.push (Bytes.u64le instr.data.size)).push instr.data).push pk.bytes).buf = _
    rw [base]
    simp only [legacyTail, Bool.false_eq_true, ite_false, ByteArray.append_empty]

/-- **The runtime's input for the aligned layout with copied data.** When
    the instruction has at most 255 accounts, its program key exists and
    every first reference resolves, `serializeParameters` succeeds with one
    writable input region at offset 0 that holds the whole buffer, and the
    buffer is the closed form above, its tail determined by the feature set
    (`legacyTail`, at most `7 + 8n` bytes by `legacyTail_size_le`). -/
theorem serialize_legacy (cfg : SerializeCfg) (hc : cfg.vasAdjust = false) (t : TxnCtx)
    (instr : InstrInfo) (pk : Pubkey) (count : instr.accounts.size ≤ maxInstrAccounts)
    (prog : t.programKey? instr = some pk) (res : Resolves t instr) :
    ∃ sr, serializeParameters cfg t instr false = .ok sr ∧
      sr.inputRegions t instr = #[wholeInput sr.buffer] ∧
      sr.regions = #[wholeRegion sr.buffer.size] ∧
      sr.buffer = Bytes.u64le instr.accounts.size ++
        legacyRecords t instr instr.accounts.size ++ Bytes.u64le instr.data.size ++ instr.data ++
        pk.bytes ++ legacyTail cfg.directAccountPointers t instr ∧
      sr.instrDataAddr = inputRegionStart.toNat +
        (8 + (legacyRecords t instr instr.accounts.size).size + 8) ∧
      sr.preLens.size = instr.accounts.size ∧
      ∀ j, j < instr.accounts.size → sr.preLens.getD j 0 = legacyPreLen t instr j := by
  obtain ⟨sr, ok, regions, rest⟩ := writeParameters_legacy cfg hc t instr pk res
  refine ⟨sr, ?_, ?_, regions, rest⟩
  · simp only [serializeParameters, Serialize.run, prog, Nat.not_lt.2 count, ite_false]
    exact ok
  · simp [Serialized.inputRegions, regions, wholeRegion, wholeInput, ByteArray.extract_zero_size]

end SolanaLift.Refine
