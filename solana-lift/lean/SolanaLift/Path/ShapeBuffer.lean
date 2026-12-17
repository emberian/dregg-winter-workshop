import SolanaLift.Path.Shape

/-!
# The buffer the runtime serializes is its shape's

For every instruction the runtime serializes in the aligned layout with copied data
(`serialize_legacy`), with `s := Shape.of cfg t instr`:

* `shape_size`: the buffer has `s.size` bytes.
* `shape_known`: it holds every byte of `s.known`.
* `shape_bytes`, `shape_at`: byte `j` is what `s.at j` names: the constant, or
  `Field.eval` of the field, or zero past the end. This is the address
  translation from input offsets to account fields.
* `shape_growth`: the growth space after each account's data is zero.
* `shape_records`, `shape_words`, `shape_ix`: the 64-bit input reads at a first
  reference's field offsets are its key, owner, lamports, data length and data
  words, and those at the instruction data's offsets are its words.

The hypotheses are those of `serialize_legacy`; each statement is about the
`sr` of any successful `Svm.serializeParameters`.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile SolanaLift.Refine

set_option autoImplicit false

/-! ## Bytes of pieces -/

/-- A byte inside a piece is the piece's byte. -/
theorem _root_.SolanaLift.Refine.Seg.byte {b x : ByteArray} {off : Nat} (h : Seg b off x) (j : Nat) (h₁ : off ≤ j)
    (h₂ : j < off + x.size) : b.get! j = x.get! (j - off) := by
  have := h.get (j - off) (by omega)
  rwa [Nat.add_sub_cancel' h₁] at this

theorem max_byte (d : Nat) (hd : d < 8) : le8 (2 ^ 64 - 1) d = 255 := by
  match d, hd with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide

theorem alignUp_eq (n : Nat) : Svm.Bytes.alignUp n Svm.bpfAlignOfU128 = Layout.aligned n := by
  unfold Svm.Bytes.alignUp Svm.bpfAlignOfU128 Layout.aligned
  rw [show n + 8 - 1 = n + 7 by omega]

/-- The zeros the serializer pads to an eight-byte boundary: the input region starts aligned. -/
theorem pad_eq (x : Nat) :
    Svm.Bytes.alignUp (Svm.inputRegionStart.toNat + x) Svm.bpfAlignOfU128 -
      (Svm.inputRegionStart.toNat + x) = (8 - x % 8) % 8 := by
  rw [show Svm.inputRegionStart.toNat = 17179869184 from rfl]
  unfold Svm.Bytes.alignUp Svm.bpfAlignOfU128
  omega

/-! ## One record -/

/-- Every byte of a first reference's record is what `Pos.byte` names, for any reading `F`
of the fields that reads the record's account `a` at key `k`. -/
theorem fullRecord_get (sg wr : Bool) (k : Svm.Pubkey) (a : Svm.Account) (i r : Nat)
    (F : Field → UInt8) (hk : ∀ d, F (.key i d) = k.bytes.get! d)
    (ho : ∀ d, F (.owner i d) = a.owner.bytes.get! d)
    (hl : ∀ d, F (.lamports i d) = le8 a.lamports d) (hd : ∀ d, F (.data i d) = a.data.get! d)
    (hr : r < Layout.aligned a.data.size + 10336) :
    (fullRecord sg wr k a).get! r = val F ((Pos.acct sg wr a.executable a.data.size).byte i r) := by
  suffices ∀ b : ByteArray, Seg b 0 (fullRecord sg wr k a) →
      b.get! r = val F ((Pos.acct sg wr a.executable a.data.size).byte i r) from
    this _ (Seg.refl _)
  intro b seg
  have ag := aligned_ge a.data.size
  unfold fullRecord at seg
  rw [ByteArray.append_assoc (b := a.data)] at seg
  have zsize : (a.data ++ Svm.Bytes.zeros (Svm.maxPermittedDataIncrease +
      (Svm.Bytes.alignUp a.data.size Svm.bpfAlignOfU128 - a.data.size))).size =
      Layout.aligned a.data.size + 10240 - 88 + 88 := by
    simp only [ByteArray.size_append, Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate,
      Svm.maxPermittedDataIncrease, alignUp_eq]
    omega
  have rent : Seg b (Layout.aligned a.data.size + 10328) (Svm.Bytes.u64le (2 ^ 64 - 1)) :=
    seg.inr.at (by
      rw [ByteArray.size_append, Svm.AlignedRecord.header_size, zsize]
      simp only [Svm.AlignedRecord.dataOff, Svm.AlignedRecord.dataLenOff,
        Svm.AlignedRecord.lamportsOff, Svm.AlignedRecord.ownerOff, Svm.AlignedRecord.keyOff]
      omega)
  have dat := seg.inl.inr
  rw [Svm.AlignedRecord.header_size, show Svm.AlignedRecord.dataOff = 88 from rfl] at dat
  have hdr := seg.inl.inl
  unfold Svm.AlignedRecord.header at hdr
  have lenS := hdr.inr
  have lamS := hdr.inl.inr
  have ownS := hdr.inl.inl.inr
  have keyS := hdr.inl.inl.inl.inr
  have zS := hdr.inl.inl.inl.inl.inr
  have exeS := hdr.inl.inl.inl.inl.inl.inr
  have wrS := hdr.inl.inl.inl.inl.inl.inl.inr
  have sigS := hdr.inl.inl.inl.inl.inl.inl.inl.inr
  have markS := hdr.inl.inl.inl.inl.inl.inl.inl.inl
  simp only [ByteArray.size_append, flag_size, u64le_size, Svm.Pubkey.size_eq,
    show (ByteArray.mk #[0xff]).size = 1 from rfl, show (Svm.Bytes.zeros 4).size = 4 from rfl,
    Nat.zero_add] at lenS lamS ownS keyS zS exeS wrS sigS markS
  simp only [Pos.byte]
  by_cases h0 : r = 0
  · rw [ite_eq_left h0]
    subst h0
    rw [markS.byte 0 (by omega) (by decide)]
    rfl
  rw [ite_eq_right h0]
  by_cases h1 : r = 1
  · rw [ite_eq_left h1]
    subst h1
    rw [sigS.byte 1 (by omega) (by rw [flag_size]; omega), flag_get]
    rfl
  rw [ite_eq_right h1]
  by_cases h2 : r = 2
  · rw [ite_eq_left h2]
    subst h2
    rw [wrS.byte 2 (by omega) (by rw [flag_size]; omega), flag_get]
    rfl
  rw [ite_eq_right h2]
  by_cases h3 : r = 3
  · rw [ite_eq_left h3]
    subst h3
    rw [exeS.byte 3 (by omega) (by rw [flag_size]; omega), flag_get]
    rfl
  rw [ite_eq_right h3]
  by_cases h4 : r < 8
  · rw [ite_eq_left h4]
    rw [zS.byte r (by omega) (by rw [show (Svm.Bytes.zeros 4).size = 4 from rfl]; omega), zeros_get]
    rfl
  rw [ite_eq_right h4]
  by_cases h5 : r < 40
  · rw [ite_eq_left h5, keyS.byte r (by omega) (by rw [Svm.Pubkey.size_eq]; omega)]
    exact (hk _).symm
  rw [ite_eq_right h5]
  by_cases h6 : r < 72
  · rw [ite_eq_left h6, ownS.byte r (by omega) (by rw [Svm.Pubkey.size_eq]; omega)]
    exact (ho _).symm
  rw [ite_eq_right h6]
  by_cases h7 : r < 80
  · rw [ite_eq_left h7, lamS.byte r (by omega) (by rw [u64le_size]; omega),
      u64le_get _ _ (by omega)]
    exact (hl _).symm
  rw [ite_eq_right h7]
  by_cases h8 : r < 88
  · rw [ite_eq_left h8, lenS.byte r (by omega) (by rw [u64le_size]; omega),
      u64le_get _ _ (by omega)]
    rfl
  rw [ite_eq_right h8]
  by_cases h9 : r < 88 + a.data.size
  · rw [ite_eq_left h9, dat.byte r (by omega) (by rw [zsize]; omega), get!_append,
      ite_eq_left (by omega)]
    exact (hd _).symm
  rw [ite_eq_right h9]
  by_cases h10 : r < Layout.aligned a.data.size + 10328
  · rw [ite_eq_left h10, dat.byte r (by omega) (by rw [zsize]; omega), get!_append_zeros,
      get!_oob _ _ (by omega)]
    rfl
  rw [ite_eq_right h10, rent.byte r (by omega) (by rw [u64le_size]; omega), u64le_get _ _ (by omega)]
  exact max_byte _ (by omega)

theorem legacyRecord_eq (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (i : Nat)
    (hd : Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none) :
    legacyRecord t instr i = fullRecord (instr.accounts.getD i default).isSigner
      (instr.accounts.getD i default).isWritable (keyOf t instr i) (acctOf t instr i) := by
  simp only [legacyRecord, hd]
  rfl

theorem legacyRecord_size (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (i : Nat) :
    (legacyRecord t instr i).size = (posOf t instr i).size := by
  cases hd : Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
  | some f =>
    simp only [legacyRecord, posOf, hd, Pos.size, ByteArray.size_append, Svm.Bytes.zeros,
      Svm.Bytes.size_mk, Array.size_replicate]
    rfl
  | none =>
    rw [legacyRecord_eq t instr i hd, fullRecord_size]
    simp only [posOf, hd, Pos.size]

theorem legacyRecord_get (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (pk : Svm.Pubkey) (i r : Nat)
    (hr : r < (posOf t instr i).size) :
    (legacyRecord t instr i).get! r = val (Field.eval t instr pk) ((posOf t instr i).byte i r) := by
  cases hd : Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
  | some f =>
    simp only [posOf, hd, Pos.size] at hr
    simp only [legacyRecord, posOf, hd, Pos.byte, val]
    have h1 : (ByteArray.mk #[UInt8.ofNat f]).size = 1 := rfl
    rw [get!_append, h1]
    by_cases h : r < 1
    · rw [ite_eq_left h, show r = 0 by omega]
      rfl
    · rw [ite_eq_right h, zeros_get, ite_eq_right (by omega)]
  | none =>
    simp only [posOf, hd, Pos.size] at hr ⊢
    rw [legacyRecord_eq t instr i hd]
    exact fullRecord_get _ _ _ _ i r _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hr

/-! ## The records -/

theorem posList_succ (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (n : Nat) :
    posList t instr (n + 1) = posList t instr n ++ [posOf t instr n] := by
  simp [posList, List.range_succ]

theorem posList_length (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (n : Nat) :
    (posList t instr n).length = n := by
  simp [posList]

theorem posList_take (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (n m : Nat) (h : m ≤ n) :
    (posList t instr n).take m = posList t instr m := by
  simp only [posList, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem legacyRecords_get (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (pk : Svm.Pubkey) :
    ∀ n, (legacyRecords t instr n).size = recsSize (posList t instr n) ∧
      ∀ r, r < recsSize (posList t instr n) →
        (legacyRecords t instr n).get! r = val (Field.eval t instr pk) (recsAt (posList t instr n) 0 r)
  | 0 => ⟨rfl, fun r h => absurd h (by simp [posList, recsSize])⟩
  | n + 1 => by
    obtain ⟨hs, hg⟩ := legacyRecords_get t instr pk n
    have hp := posList_succ t instr n
    have hsz : recsSize (posList t instr (n + 1)) =
        recsSize (posList t instr n) + (posOf t instr n).size := by
      rw [hp, recsSize_append]
      simp [recsSize]
    refine ⟨?_, fun r hr => ?_⟩
    · show (legacyRecords t instr n ++ legacyRecord t instr n).size = _
      rw [ByteArray.size_append, hs, legacyRecord_size, hsz]
    · show (legacyRecords t instr n ++ legacyRecord t instr n).get! r = _
      rw [hp, recsAt_snoc _ _ _ _ (by rw [← hsz]; exact hr), get!_append, hs,
        posList_length, Nat.zero_add]
      by_cases hc : r < recsSize (posList t instr n)
      · simp only [hc, ite_true]
        exact hg r hc
      · simp only [hc, ite_false]
        exact legacyRecord_get t instr pk n _ (by omega)

theorem legacyRecords_size' (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (n : Nat) :
    (legacyRecords t instr n).size = recsSize (posList t instr n) :=
  (legacyRecords_get t instr default n).1

theorem recStart_of (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (m : Nat)
    (h : m ≤ instr.accounts.size) :
    (Shape.of cfg t instr).recStart m = 8 + (legacyRecords t instr m).size := by
  show 8 + recsSize ((posList t instr instr.accounts.size).take m) = _
  rw [posList_take _ _ _ _ h, legacyRecords_size']

/-! ## The tail -/

theorem legacyPtrs_get (t : Svm.TxnCtx) (instr : Svm.InstrInfo) :
    ∀ n r, r < 8 * n → (legacyPtrs t instr n).get! r = le8 (legacyAddr t instr (r / 8)) (r % 8)
  | 0, r, h => absurd h (by omega)
  | n + 1, r, h => by
    show (legacyPtrs t instr n ++ Svm.Bytes.u64le (legacyAddr t instr n)).get! r = _
    rw [get!_append, legacyPtrs_size]
    by_cases hc : r < 8 * n
    · rw [ite_eq_left hc]
      exact legacyPtrs_get t instr n r hc
    · rw [ite_eq_right hc, u64le_get _ _ (by omega), show r / 8 = n by omega,
        show r % 8 = r - 8 * n by omega]
      rfl

theorem legacyAddr_ptr (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (q : Nat)
    (hq : q < instr.accounts.size) :
    legacyAddr t instr q = (Shape.of cfg t instr).ptr q := by
  have hget : (Shape.of cfg t instr).accounts[q]? = some (posOf t instr q) := by
    simp [Shape.of, posList, hq]
  unfold legacyAddr Shape.ptr Shape.firstOf
  rw [hget]
  cases hd : Svm.Serialize.duplicateOf instr.accounts q (instr.accounts.getD q default) with
  | none =>
    simp only [posOf, hd, Option.getD_none]
    rw [recStart_of cfg t instr q (by omega)]
    omega
  | some f =>
    obtain ⟨hf, -, -⟩ := duplicateOf_first instr.accounts q f hd
    simp only [posOf, hd, Option.getD_some]
    rw [recStart_of cfg t instr f (by omega)]
    omega

theorem baseSize_of (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) :
    (Shape.of cfg t instr).baseSize =
      8 + (legacyRecords t instr instr.accounts.size).size + 8 + instr.data.size + 32 := by
  show 16 + recsSize (posList t instr instr.accounts.size) + instr.data.size + 32 = _
  rw [legacyRecords_size']
  omega

theorem legacyTail_of (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) :
    legacyTail cfg.directAccountPointers t instr =
      if cfg.directAccountPointers then
        Svm.Bytes.zeros (Shape.of cfg t instr).pad ++ legacyPtrs t instr instr.accounts.size
      else ByteArray.empty := by
  cases hp : cfg.directAccountPointers
  · simp only [legacyTail, Bool.false_eq_true, ↓reduceIte]
  · simp only [legacyTail, ↓reduceIte]
    rw [pad_eq, Shape.pad, baseSize_of]

theorem legacyTail_size (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) :
    (legacyTail cfg.directAccountPointers t instr).size = (Shape.of cfg t instr).tailSize := by
  have hl : (Shape.of cfg t instr).accounts.length = instr.accounts.size := posList_length _ _ _
  have hp : (Shape.of cfg t instr).pointers = cfg.directAccountPointers := rfl
  rw [legacyTail_of, Shape.tailSize, hl, hp]
  split
  · simp only [ByteArray.size_append, legacyPtrs_size, Svm.Bytes.zeros, Svm.Bytes.size_mk,
      Array.size_replicate]
  · rfl

theorem legacyTail_get (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (q : Nat)
    (hq : q < (Shape.of cfg t instr).tailSize) :
    (legacyTail cfg.directAccountPointers t instr).get! q =
      if q < (Shape.of cfg t instr).pad then 0
      else le8 ((Shape.of cfg t instr).ptr ((q - (Shape.of cfg t instr).pad) / 8))
        ((q - (Shape.of cfg t instr).pad) % 8) := by
  have hl : (Shape.of cfg t instr).accounts.length = instr.accounts.size := posList_length _ _ _
  have hp : (Shape.of cfg t instr).pointers = cfg.directAccountPointers := rfl
  rw [Shape.tailSize, hl, hp] at hq
  rw [legacyTail_of]
  split
  · rename_i hpt
    rw [ite_eq_left hpt] at hq
    rw [get!_append]
    simp only [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate]
    by_cases hc : q < (Shape.of cfg t instr).pad
    · simp only [hc, ↓reduceIte]
      exact zeros_get _ _
    · simp only [hc, ↓reduceIte]
      rw [legacyPtrs_get _ _ _ _ (by omega), legacyAddr_ptr cfg t instr _ (by omega)]
  · rename_i hpt
    rw [ite_eq_right hpt] at hq
    omega

/-! ## The buffer -/

/-- The closed form of the buffer of any successful serialization (`serialize_legacy`). -/
theorem legacy_buffer {cfg : Svm.SerializeCfg} (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (count : instr.accounts.size ≤ Svm.maxInstrAccounts)
    (hpk : t.programKey? instr = some pk) (res : Resolves t instr) {sr : Svm.Serialized}
    (ok : Svm.serializeParameters cfg t instr false = .ok sr) :
    sr.buffer = Svm.Bytes.u64le instr.accounts.size ++ legacyRecords t instr instr.accounts.size ++
      Svm.Bytes.u64le instr.data.size ++ instr.data ++ pk.bytes ++
      legacyTail cfg.directAccountPointers t instr := by
  obtain ⟨sr', ok', -, -, buf, -⟩ := serialize_legacy cfg hc t instr pk count hpk res
  rw [ok] at ok'
  cases ok'
  exact buf

/-- **The buffer's size is the shape's.** Hypotheses as `serialize_legacy`: `hc`, the
layout (the feature set); `count`, `hpk` and `res`, transaction loading (at most 255
accounts, the program key and every first reference resolve). -/
theorem shape_size {cfg : Svm.SerializeCfg} (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (count : instr.accounts.size ≤ Svm.maxInstrAccounts)
    (hpk : t.programKey? instr = some pk) (res : Resolves t instr) {sr : Svm.Serialized}
    (ok : Svm.serializeParameters cfg t instr false = .ok sr) :
    sr.buffer.size = (Shape.of cfg t instr).size := by
  rw [legacy_buffer hc count hpk res ok, Shape.size, baseSize_of, ← legacyTail_size cfg t instr]
  simp only [ByteArray.size_append, u64le_size, Svm.Pubkey.size_eq]

/-- **The address translation.** Every byte of the buffer the runtime serializes is what
`Shape.at` names for the instruction's shape: the shape's constant, or the field's byte as
`Field.eval` reads it from the transaction context, the instruction and the program id, or
zero past the end. Hypotheses as `shape_size`. -/
theorem shape_bytes {cfg : Svm.SerializeCfg} (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (count : instr.accounts.size ≤ Svm.maxInstrAccounts)
    (hpk : t.programKey? instr = some pk) (res : Resolves t instr) {sr : Svm.Serialized}
    (ok : Svm.serializeParameters cfg t instr false = .ok sr) (j : Nat) :
    sr.buffer.get! j = readAt (Field.eval t instr pk) ((Shape.of cfg t instr).at j) := by
  have buf := legacy_buffer hc count hpk res ok
  have size := shape_size hc count hpk res ok
  obtain ⟨hs, hg⟩ := legacyRecords_get t instr pk instr.accounts.size
  have hacc : (Shape.of cfg t instr).accounts = posList t instr instr.accounts.size := rfl
  have hix : (Shape.of cfg t instr).ixLen = instr.data.size := rfl
  have hl : (Shape.of cfg t instr).accounts.length = instr.accounts.size := posList_length _ _ _
  rw [← hacc] at hs hg
  have hsz : (Shape.of cfg t instr).size = 8 + recsSize (Shape.of cfg t instr).accounts + 8 +
      instr.data.size + 32 + (Shape.of cfg t instr).tailSize := by
    rw [Shape.size, baseSize_of, hs]
  have whole := Seg.refl sr.buffer
  rw [buf] at whole
  have tS := whole.inr
  have pS := whole.inl.inr
  have dS := whole.inl.inl.inr
  have lS := whole.inl.inl.inl.inr
  have rS := whole.inl.inl.inl.inl.inr
  have cS := whole.inl.inl.inl.inl.inl
  simp only [ByteArray.size_append, u64le_size, Svm.Pubkey.size_eq, Nat.zero_add, hs] at tS pS dS lS rS
  rw [← buf] at tS pS dS lS rS cS
  by_cases c1 : j < 8
  · unfold Shape.at
    rw [ite_eq_left c1, cS.byte j (by omega) (by rw [u64le_size]; omega), Nat.sub_zero,
      u64le_get _ _ c1, hl]
    rfl
  by_cases c2 : j < 8 + recsSize (Shape.of cfg t instr).accounts
  · unfold Shape.at
    rw [ite_eq_right c1, ite_eq_left c2, rS.byte j (by omega) (by rw [hs]; omega), hg _ (by omega)]
    rfl
  rw [at_trailer _ j (by omega)]
  unfold Shape.trailerAt
  rw [hix]
  by_cases c3 : j - (8 + recsSize (Shape.of cfg t instr).accounts) < 8
  · rw [ite_eq_left c3, lS.byte j (by omega) (by rw [u64le_size]; omega), u64le_get _ _ (by omega)]
    rfl
  rw [ite_eq_right c3]
  by_cases c4 : j - (8 + recsSize (Shape.of cfg t instr).accounts) < 8 + instr.data.size
  · rw [ite_eq_left c4, dS.byte j (by omega) (by omega)]
    show instr.data.get! _ = instr.data.get! _
    congr 1 <;> omega
  rw [ite_eq_right c4]
  by_cases c5 : j - (8 + recsSize (Shape.of cfg t instr).accounts) < 40 + instr.data.size
  · rw [ite_eq_left c5, pS.byte j (by omega) (by rw [Svm.Pubkey.size_eq]; omega)]
    show pk.bytes.get! _ = pk.bytes.get! _
    congr 1 <;> omega
  rw [ite_eq_right c5]
  by_cases c6 : j - (8 + recsSize (Shape.of cfg t instr).accounts) <
      40 + instr.data.size + (Shape.of cfg t instr).tailSize
  · rw [ite_eq_left c6, tS.byte j (by omega) (by rw [legacyTail_size]; omega),
      legacyTail_get cfg t instr _ (by omega),
      show j - (8 + recsSize (Shape.of cfg t instr).accounts) - (40 + instr.data.size) =
        j - (8 + recsSize (Shape.of cfg t instr).accounts + 8 + instr.data.size + 32) by omega]
    by_cases c7 : j - (8 + recsSize (Shape.of cfg t instr).accounts + 8 + instr.data.size + 32) <
        (Shape.of cfg t instr).pad
    · rw [ite_eq_left c7, ite_eq_left c7]
      rfl
    · rw [ite_eq_right c7, ite_eq_right c7]
      rfl
  rw [ite_eq_right c6, get!_oob _ _ (by omega)]
  rfl

/-- **Byte by byte.** Every byte `Shape.at` names is that byte of the buffer. -/
theorem shape_at {cfg : Svm.SerializeCfg} (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (count : instr.accounts.size ≤ Svm.maxInstrAccounts)
    (hpk : t.programKey? instr = some pk) (res : Resolves t instr) {sr : Svm.Serialized}
    (ok : Svm.serializeParameters cfg t instr false = .ok sr) (j : Nat) (x : UInt8 ⊕ Field)
    (h : (Shape.of cfg t instr).at j = some x) :
    sr.buffer.get! j = val (Field.eval t instr pk) x := by
  rw [shape_bytes hc count hpk res ok j, h]
  rfl

/-- **The buffer holds the shape's bytes**: `path_run`'s `hknown` for `Shape.of cfg t instr`.
Hypotheses as `shape_size`. -/
theorem shape_known {cfg : Svm.SerializeCfg} (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (count : instr.accounts.size ≤ Svm.maxInstrAccounts)
    (hpk : t.programKey? instr = some pk) (res : Resolves t instr) {sr : Svm.Serialized}
    (ok : Svm.serializeParameters cfg t instr false = .ok sr) :
    ∀ j v, Sym.lookup (Shape.of cfg t instr).known j = some v → sr.buffer.get! j = v :=
  fun j v h => shape_at hc count hpk res ok j _ (known_at _ j v h)

theorem posOf_get (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (i : Nat)
    (hi : i < (Shape.of cfg t instr).accounts.length) :
    (Shape.of cfg t instr).accounts[i] = posOf t instr i := by
  simp [Shape.of, posList]

/-- **The growth space is zero**: after the data of every first reference `i`, up to the
record's `rent_epoch`. The executor's `known` holds no ranges, so these bytes stay out of
`Shape.known`. Hypotheses as `shape_size`; `first`: position `i` is a first reference. -/
theorem shape_growth {cfg : Svm.SerializeCfg} (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (count : instr.accounts.size ≤ Svm.maxInstrAccounts)
    (hpk : t.programKey? instr = some pk) (res : Resolves t instr) {sr : Svm.Serialized}
    (ok : Svm.serializeParameters cfg t instr false = .ok sr) (i : Nat) (hi : i < instr.accounts.size)
    (first : Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (d : Nat) (lo : (acctOf t instr i).data.size ≤ d)
    (up : d < Layout.aligned (acctOf t instr i).data.size + 10240) :
    sr.buffer.get! ((Shape.of cfg t instr).recStart i + 88 + d) = 0 := by
  have hlen : i < (Shape.of cfg t instr).accounts.length := by
    rw [show (Shape.of cfg t instr).accounts.length = instr.accounts.size from posList_length _ _ _]
    exact hi
  have hget := posOf_get cfg t instr i hlen
  have e := at_rec (Shape.of cfg t instr) i (88 + d) hlen (by
    rw [hget]; simp only [posOf, first, Pos.size]; omega)
  rw [Nat.add_assoc, shape_at hc count hpk res ok _ _ e, hget]
  simp only [posOf, first, Pos.byte]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  rfl

/-! ## Account words -/

/-- **The record of every first reference, field by field** (`RecordAt`): marker, signer
and executable flags, key, owner, lamports, data length, data and zero growth space, at the
shape's `recStart i`. Hypotheses as `shape_growth`. -/
theorem shape_records {cfg : Svm.SerializeCfg} (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (count : instr.accounts.size ≤ Svm.maxInstrAccounts)
    (hpk : t.programKey? instr = some pk) (res : Resolves t instr) {sr : Svm.Serialized}
    (ok : Svm.serializeParameters cfg t instr false = .ok sr) (i : Nat) (hi : i < instr.accounts.size)
    (first : Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none) :
    RecordAt sr.buffer ((Shape.of cfg t instr).recStart i) (instr.accounts.getD i default).isSigner
      (keyOf t instr i) (acctOf t instr i) := by
  have buf := legacy_buffer hc count hpk res ok
  have whole := Seg.refl sr.buffer
  rw [buf] at whole
  have rS := whole.inl.inl.inl.inl
  rw [← buf] at rS
  have r := rS.inr.trans (legacyRecords_seg t instr _ i hi)
  rw [legacyRecord_eq t instr i first, u64le_size] at r
  exact recordAt (r.at (by rw [recStart_of cfg t instr i (by omega)] <;> omega))

/-- The 64-bit input reads of a record at `h`, as the executor's atoms `rd .b8 o` evaluate
them: the words of key `k` and account `a`. -/
structure RecordWords (ρ : Sym.Env) (h : Nat) (k : Svm.Pubkey) (a : Svm.Account) : Prop where
  key : ∀ q, q < 4 → (Sym.E.rd .b8 (h + 8 + 8 * q)).eval ρ = readU64LE k.bytes (8 * q)
  owner : ∀ q, q < 4 → (Sym.E.rd .b8 (h + 40 + 8 * q)).eval ρ = readU64LE a.owner.bytes (8 * q)
  lamports : (Sym.E.rd .b8 (h + 72)).eval ρ = UInt64.ofNat a.lamports
  len : (Sym.E.rd .b8 (h + 80)).eval ρ = UInt64.ofNat a.data.size
  data : ∀ q, 8 * q + 8 ≤ a.data.size + 10240 →
    (Sym.E.rd .b8 (h + 88 + 8 * q)).eval ρ = readU64LE a.data (8 * q)

theorem rd8_eval (ρ : Sym.Env) (o : Nat) : (Sym.E.rd .b8 o).eval ρ = readU64LE ρ.input o := by
  simp only [Sym.E.eval, readInput]

theorem byte_eval (ρ : Sym.Env) (j : Nat) : (Sym.E.byte j).eval ρ = (ρ.input.get! j).toUInt64 := by
  simp only [Sym.E.eval]

theorem _root_.SolanaLift.Refine.RecordAt.words {b : ByteArray} {h : Nat} {sg : Bool} {k : Svm.Pubkey} {a : Svm.Account}
    (r : RecordAt b h sg k a) (ρ : Sym.Env) (hρ : ρ.input = b) : RecordWords ρ h k a where
  key q hq := by
    rw [rd8_eval, hρ]
    exact r.key (8 * q) (by omega)
  owner q hq := by
    rw [rd8_eval, hρ]
    exact r.owner (8 * q) (by omega)
  lamports := by
    rw [rd8_eval, hρ]
    exact r.lamports
  len := by
    rw [rd8_eval, hρ]
    exact r.len
  data q hq := by
    rw [rd8_eval, hρ]
    exact r.data (8 * q) hq

/-- **A path's input atoms are account words.** In any environment whose input is the
buffer the runtime serializes (`envOf prog sr.buffer r2` for a path), the reads `rd .b8` at
the offsets of a first reference's fields are its key, owner, lamports, data length and data
words. Hypotheses as `shape_growth`. -/
theorem shape_words {cfg : Svm.SerializeCfg} (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (count : instr.accounts.size ≤ Svm.maxInstrAccounts)
    (hpk : t.programKey? instr = some pk) (res : Resolves t instr) {sr : Svm.Serialized}
    (ok : Svm.serializeParameters cfg t instr false = .ok sr) (i : Nat) (hi : i < instr.accounts.size)
    (first : Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (ρ : Sym.Env) (hρ : ρ.input = sr.buffer) :
    RecordWords ρ ((Shape.of cfg t instr).recStart i) (keyOf t instr i) (acctOf t instr i) :=
  (shape_records hc count hpk res ok i hi first).words ρ hρ

/-- **The instruction data's atoms, and every byte atom.** In any environment whose input is
the serialized buffer, `rd .b8` at the instruction data's offset `d` is its word at `d`, and
`byte j` is what `Shape.at` names. Hypotheses as `shape_size`. -/
theorem shape_ix {cfg : Svm.SerializeCfg} (hc : cfg.vasAdjust = false) {t : Svm.TxnCtx}
    {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (count : instr.accounts.size ≤ Svm.maxInstrAccounts)
    (hpk : t.programKey? instr = some pk) (res : Resolves t instr) {sr : Svm.Serialized}
    (ok : Svm.serializeParameters cfg t instr false = .ok sr) (ρ : Sym.Env) (hρ : ρ.input = sr.buffer) :
    (∀ d, d + 8 ≤ instr.data.size →
      (Sym.E.rd .b8 ((Shape.of cfg t instr).ixOff + d)).eval ρ = readU64LE instr.data d) ∧
    ∀ j, (Sym.E.byte j).eval ρ =
      (readAt (Field.eval t instr pk) ((Shape.of cfg t instr).at j)).toUInt64 := by
  refine ⟨fun d hd => ?_, fun j => ?_⟩
  · have buf := legacy_buffer hc count hpk res ok
    have whole := Seg.refl sr.buffer
    rw [buf] at whole
    have dS := whole.inl.inl.inr
    simp only [ByteArray.size_append, u64le_size, Nat.zero_add] at dS
    rw [← buf] at dS
    rw [rd8_eval, hρ, ← dS.read64 d hd]
    congr 1
    show 16 + recsSize (posList t instr instr.accounts.size) + d = _
    rw [legacyRecords_size']
    omega
  · rw [byte_eval, hρ, shape_bytes hc count hpk res ok j]

end SolanaLift.Path
