-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Defs
import SolanaLift.Vault.Carried

/-!
# The input that the specification lays out

`serializeParameters` writes the accounts of an instruction one after another, each once, and one that is named again as the number of the place that named it. `laid_out`: this is an input as the program walks it (`Laid`). So what
the walk finds are these accounts (`found`): the header of the account in place `i` is at `input + placeOf i`, two are at one place if they are one account, and there the memory has its address, its owner, its lamports and
its bytes, zeros as far as it may grow, and the two flags that the instruction gives it where it is named first. `Holds` says that a memory has a buffer for its input; it is used of the buffer that a program leaves, too.
-/

namespace SolanaLift.Ran
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Layout SolanaLift.Path SolanaLift.Refine PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt Named Fresh

set_option autoImplicit false

theorem input_is : Svm.inputRegionStart.toNat = input := rfl

/-! ## A buffer in the memory -/

/-- The input of the memory `g` is the buffer `b`. -/
def Holds (g : GuestMem) (b : ByteArray) : Prop := ∀ x, x < b.size → (memOf g).byte (.ofNat (input + x)) = b.get! x ∧ (memOf g).rd (.ofNat (input + x))

theorem guest_holds {m : Svm.Memory} (o : One m) : Holds (guest m) (inputOf_ m) := fun x hx => by
  have b : m.bytes (.input 0) = inputOf_ m := rfl
  have := byte_there o (q := ⟨.input 0, x⟩) (n := 1) nofun (fun i e => by cases e; rfl) (by rw [b]; show x + 1 ≤ _; omega) (i := 0) (by decide)
  rw [b] at this
  exact ⟨this.1, this.2.1⟩

/-- What the program writes before a handler begins is no part of it. -/
theorem Holds.keeps {g m : GuestMem} {b : ByteArray} (h : Holds g b) (K : Keeps own_ g m) (s : b.size ≤ 2 ^ 32) : Holds m b := fun x hx => by
  obtain ⟨h1, h2⟩ := h x hx
  have i0 : input = 17179869184 := rfl
  have hh : Vault.heap = 12884901888 := rfl
  refine ⟨(K.byte _ fun ⟨y, hy, q1, q2⟩ => ?_).trans h1, by rw [K.rd]; exact h2⟩
  cases List.mem_singleton.1 hy
  rw [lit_toNat (by omega)] at q1 q2; simp only at q2; omega

section
variable {g : GuestMem} {b : ByteArray}

theorem Holds.readable (h : Holds g b) {x n : Nat} (s : x + n ≤ b.size) : Readable g (.ofNat (input + x)) n := fun i hi => by
  rw [ofNat_add, Nat.add_assoc]; exact (h (x + i) (by omega)).2

theorem word_bytes {f : UInt64 → UInt8} {p x : Nat} (h : ∀ i, i < 8 → f (.ofNat (p + i)) = b.get! (x + i)) : wordOf f (.ofNat p) .b8 = readU64LE b x := by
  have n : ∀ i : Nat, UInt64.ofNat p + UInt64.ofNat i = .ofNat (p + i) := fun i => ofNat_add _ _
  have h0 : f (.ofNat p) = b.get! x := h 0 (by decide)
  have h1 : f (.ofNat p + 1) = b.get! (x + 1) := (congrArg f (n 1)).trans (h 1 (by decide))
  have h2 : f (.ofNat p + 2) = b.get! (x + 2) := (congrArg f (n 2)).trans (h 2 (by decide))
  have h3 : f (.ofNat p + 3) = b.get! (x + 3) := (congrArg f (n 3)).trans (h 3 (by decide))
  have h4 : f (.ofNat p + 4) = b.get! (x + 4) := (congrArg f (n 4)).trans (h 4 (by decide))
  have h5 : f (.ofNat p + 5) = b.get! (x + 5) := (congrArg f (n 5)).trans (h 5 (by decide))
  have h6 : f (.ofNat p + 6) = b.get! (x + 6) := (congrArg f (n 6)).trans (h 6 (by decide))
  have h7 : f (.ofNat p + 7) = b.get! (x + 7) := (congrArg f (n 7)).trans (h 7 (by decide))
  simp only [wordOf, readU64LE, readU32LE, h0, h1, h2, h3, h4, h5, h6, h7, Nat.add_assoc, Nat.reduceAdd]

theorem Holds.word (h : Holds g b) (F : Flat g) {x : Nat} (s : x + 8 ≤ b.size) : wd g (input + x) = some (readU64LE b x) :=
  (load_word F (w := .b8) (h.readable s)).trans (congrArg some (word_bytes fun i hi => by rw [Nat.add_assoc]; exact (h (x + i) (by omega)).1))

theorem Holds.byte (h : Holds g b) (F : Flat g) {x : Nat} (s : x < b.size) : g.load .b1 (.ofNat (input + x)) = some (b.get! x).toUInt64 :=
  (load_word F (w := .b1) (h.readable (n := 1) s)).trans (by simp only [wordOf, (h x s).1])

theorem Holds.bytes (h : Holds g b) {x : Nat} {d : ByteArray} (s : Seg b x d) : Vault.bytesAt g (.ofNat (input + x)) d.size = d.data.toList := by
  have f := s.fits
  refine List.ext_getElem (by simp [Vault.bytesAt]) fun i h1 h2 => ?_
  have hi : i < d.size := by simpa [Vault.bytesAt] using h1
  simp only [Vault.bytesAt, List.getElem_map, List.getElem_range, ofNat_add]
  rw [Nat.add_assoc, (h (x + i) (by omega)).1, s.get i hi]
  simp only [ByteArray.get!, Array.getElem_toList]
  exact getElem!_pos d.data i hi

/-- A word of an address, as the specification's words are. -/
theorem word_at (b : ByteArray) (j : Nat) : wordAt b j = readU64LE b (8 * j) := by
  unfold wordAt; rw [Svm.loadLE64_eq_ofNat, loadLE8, UInt64.ofNat_toNat]

theorem Holds.digest (h : Holds g b) (F : Flat g) {x : Nat} {k : Svm.Pubkey} (s : x + 32 ≤ b.size) (w : ∀ i, i + 8 ≤ 32 → readU64LE b (x + i) = readU64LE k.bytes i) : dgOf g (.ofNat (input + x)) = dgK k :=
  dgOf_load F fun i hi => by
    rw [ofNat_add, Nat.add_assoc]
    exact (h.word F (x := x + 8 * i) (by omega)).trans (by rw [w (8 * i) (by omega), word_at])
end

theorem seg_mid (a x c : ByteArray) : Seg (a ++ (x ++ c)) a.size x := by
  have := (Seg.refl (a ++ (x ++ c))).inr.inl
  rwa [Nat.zero_add] at this

/-! ## Where the accounts are -/

/-- The place of the instruction that names the account in place `i` first. -/
def firstOf (instr : Svm.InstrInfo) (i : Nat) : Nat := (Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default)).getD i
/-- Where the header of the account in place `i` is, in the input. -/
def placeOf (T : Svm.TxnCtx) (instr : Svm.InstrInfo) (i : Nat) : Nat := near T instr (firstOf instr i)

section
variable {T : Svm.TxnCtx} {instr : Svm.InstrInfo}

theorem first_is {i : Nat} (hi : i < instr.accounts.size) (few : ∀ j, j < instr.accounts.size → idxOf instr j < 256) :
    firstOf instr i ≤ i ∧ Fresh instr (firstOf instr i) ∧ idxOf instr (firstOf instr i) = idxOf instr i := by
  unfold firstOf
  cases h : Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
  | none => exact ⟨Nat.le_refl _, h, rfl⟩
  | some f =>
    obtain ⟨h1, h2, h3⟩ := duplicateOf_first _ _ _ h
    refine ⟨Nat.le_of_lt h1, h3, ?_⟩
    unfold Svm.Serialize.duplicateOf at h
    obtain ⟨hf, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
    have e : (instr.accounts.toList.take i)[f] = instr.accounts.getD f default := by
      rw [List.getElem_take, Array.getElem_toList, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2]; rfl
    rw [e] at hp
    have := congrArg Fin.val (beq_iff_eq.1 hp)
    simp only [Svm.Serialize.indexByte, Fin.ofNat] at this
    have a := few f h2
    have b := few i hi
    unfold idxOf at a b ⊢
    dsimp only [Option.getD_some]
    omega

theorem first_fresh {i : Nat} (f : Fresh instr i) : firstOf instr i = i := by unfold firstOf; rw [show Svm.Serialize.duplicateOf _ _ _ = none from f]; rfl

theorem near_step {i : Nat} (res : Resolves T instr) (hi : i < instr.accounts.size) : near T instr i + 8 ≤ near T instr (i + 1) := by
  cases h : Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
  | none => rw [near_next hi h res]; omega
  | some f => rw [near_again h]; exact Nat.le_refl _

theorem near_lt (res : Resolves T instr) {i j : Nat} (h : i < j) (hj : j ≤ instr.accounts.size) : near T instr i < near T instr j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := near_step (T := T) res (i := j) (by omega)
    rcases Nat.lt_or_ge i j with c | c
    · have := ih c (by omega); omega
    · obtain rfl : i = j := by omega
      omega

theorem place_one (res : Resolves T instr) (few : ∀ j, j < instr.accounts.size → idxOf instr j < 256) {i j : Nat} (hi : i < instr.accounts.size) (hj : j < instr.accounts.size) :
    placeOf T instr i = placeOf T instr j ↔ idxOf instr i = idxOf instr j := by
  obtain ⟨a1, a2, a3⟩ := first_is hi few
  obtain ⟨b1, b2, b3⟩ := first_is hj few
  constructor
  · intro e
    unfold placeOf at e
    rcases Nat.lt_trichotomy (firstOf instr i) (firstOf instr j) with c | c | c
    · have := near_lt (T := T) res c (by omega); omega
    · rw [← a3, ← b3, c]
    · have := near_lt (T := T) res c (by omega); omega
  · intro e
    unfold placeOf
    rw [fresh_one few (by omega) (by omega) a2 b2 (a3.trans (e.trans b3.symm))]

/-- **The record of an account** is in the buffer where it is named first. -/
theorem record_there {cfg : Svm.SerializeCfg} {pk : Svm.Pubkey} {j : Nat} (hj : j < instr.accounts.size) (f : Fresh instr j) {a : Svm.Account} {k : Svm.Pubkey} (ha : T.accounts[idxOf instr j]? = some a) (hk : T.keys[idxOf instr j]? = some k) :
    Seg (legacyBuf cfg T instr pk) (near T instr j) (fullRecord (instr.accounts.getD j default).isSigner (instr.accounts.getD j default).isWritable k a) := by
  obtain ⟨x, hx⟩ := buf_prefix (t := T) cfg pk (i := j + 1) hj
  have r : legacyRecord T instr j = fullRecord (instr.accounts.getD j default).isSigner (instr.accounts.getD j default).isWritable k a := by
    unfold idxOf at ha hk
    simp only [legacyRecord, show Svm.Serialize.duplicateOf _ _ _ = none from f, ha, hk, Option.getD_some]; rfl
  rw [hx, legacyPre_succ, r, ByteArray.append_assoc]
  exact seg_mid _ _ _

/-- One that is named again is a byte that says where it was. -/
theorem again_there {cfg : Svm.SerializeCfg} {pk : Svm.Pubkey} {j e : Nat} (hj : j < instr.accounts.size) (h : Svm.Serialize.duplicateOf instr.accounts j (instr.accounts.getD j default) = some e) :
    (legacyBuf cfg T instr pk).get! (near T instr j) = .ofNat e ∧ near T instr j < (legacyBuf cfg T instr pk).size := by
  obtain ⟨x, hx⟩ := buf_prefix (t := T) cfg pk (i := j + 1) hj
  have r : legacyRecord T instr j = ByteArray.mk #[UInt8.ofNat e] ++ Svm.Bytes.zeros (Svm.AlignedRecord.duplicateSize - 1) := by simp only [legacyRecord, h]
  rw [hx, legacyPre_succ, r, ByteArray.append_assoc, ByteArray.append_assoc]
  have s := seg_mid (legacyPre T instr j) (ByteArray.mk #[UInt8.ofNat e]) (Svm.Bytes.zeros (Svm.AlignedRecord.duplicateSize - 1) ++ x)
  have one : (ByteArray.mk #[UInt8.ofNat e]).size = 1 := rfl
  have g := s.get 0 (by rw [one]; decide)
  have f := s.fits
  have z : (ByteArray.mk #[UInt8.ofNat e]).get! 0 = .ofNat e := rfl
  rw [Nat.add_zero, z] at g
  rw [one] at f
  unfold near
  exact ⟨g, by omega⟩

theorem writable_at {b : ByteArray} {h : Nat} {s w : Bool} {k : Svm.Pubkey} {a : Svm.Account} (seg : Seg b h (fullRecord s w k a)) : b.get! (h + 2) = if w then 1 else 0 := by
  unfold fullRecord Svm.AlignedRecord.header at seg
  have := seg.inl.inl.inl.inl.inl.inl.inl.inl.inl.inr
  have g := this.get 0 (by rw [flag_size]; decide)
  rw [flag_get] at g
  simp only [ByteArray.size_append, flag_size, show (ByteArray.mk #[0xff]).size = 1 from rfl] at g
  exact g
end

/-! ## The course's own input -/

namespace Course
variable (c : Course)

/-- What is known of the input of a course. -/
structure Buffer (pk : Svm.Pubkey) : Prop where
  program : c.table.programKey? c.instr = some pk
  buffer : c.sr.buffer = legacyBuf (.ofFeatures c.env.features) c.table c.instr pk
  regions : c.sr.regions = #[wholeRegion c.sr.buffer.size]
  pre : ∀ j, j < c.instr.accounts.size → c.sr.preLens.getD j 0 = legacyPreLen c.table c.instr j
  preSize : c.sr.preLens.size = c.instr.accounts.size
  metas : ∀ j, j < c.instr.accounts.size → c.sr.metas.getD j default = noted c.table c.instr (firstOf c.instr j) none

theorem buffer_is (o : c.Older) (l : c.Clean) : ∃ pk, c.Buffer pk := by
  obtain ⟨count, pk, prog⟩ := Layout.began o.laid
  have hc : (Svm.SerializeCfg.ofFeatures c.env.features).vasAdjust = false := o.vas
  obtain ⟨sr, ok, -, regs, buf, -, sz, pre⟩ := serialize_legacy _ hc c.table c.instr pk count prog l.named.there
  obtain rfl : c.sr = sr := Except.ok.inj (o.laid.symm.trans ok)
  obtain ⟨sr, ok, -, nt, ag⟩ := older_notes hc pk count prog l.named.there
  obtain rfl : c.sr = sr := Except.ok.inj (o.laid.symm.trans ok)
  refine ⟨pk, prog, buf, regs, pre, sz, fun j hj => ?_⟩
  unfold firstOf
  cases h : Svm.Serialize.duplicateOf c.instr.accounts j (c.instr.accounts.getD j default) with
  | none => exact nt j hj h
  | some e => obtain ⟨-, h2, h3⟩ := duplicateOf_first _ _ _ h; rw [ag j e hj h]; exact nt e h2 h3
end Course

section
variable {c : Course}

/-- The end of the buffer: the instruction's data and the program's address. -/
theorem tail_there {pk : Svm.Pubkey} {cfg : Svm.SerializeCfg} {T : Svm.TxnCtx} {instr : Svm.InstrInfo} : Seg (legacyBuf cfg T instr pk) (near T instr instr.accounts.size) (Svm.Bytes.u64le instr.data.size) ∧
    Seg (legacyBuf cfg T instr pk) (near T instr instr.accounts.size + 8) instr.data ∧ Seg (legacyBuf cfg T instr pk) (near T instr instr.accounts.size + 8 + instr.data.size) pk.bytes := by
  have e : legacyBuf cfg T instr pk = legacyPre T instr instr.accounts.size ++ ((Svm.Bytes.u64le instr.data.size ++ instr.data ++ pk.bytes) ++ legacyTail cfg.directAccountPointers T instr) := by
    simp only [legacyBuf, legacyPre, ByteArray.append_assoc]
  have s := seg_mid (legacyPre T instr instr.accounts.size) (Svm.Bytes.u64le instr.data.size ++ instr.data ++ pk.bytes) (legacyTail cfg.directAccountPointers T instr)
  rw [← e] at s
  have s : Seg (legacyBuf cfg T instr pk) (near T instr instr.accounts.size) (Svm.Bytes.u64le instr.data.size ++ instr.data ++ pk.bytes) := s
  refine ⟨s.inl.inl, ?_, ?_⟩
  · have := s.inl.inr; rwa [Refine.u64le_size] at this
  · have := s.inr; rwa [ByteArray.size_append, Refine.u64le_size, ← Nat.add_assoc] at this

/-- The number of bytes from an account to the next is the same for the program and for the runtime. -/
theorem stride_next {T : Svm.TxnCtx} {instr : Svm.InstrInfo} (res : Resolves T instr) {i : Nat} (hi : i < instr.accounts.size) (f : Fresh instr i) : near T instr (i + 1) = near T instr i + stride (acctOf T instr i).data.size := by
  rw [near_next hi f res]
  unfold stride Svm.Bytes.alignUp
  omega

/-- The account in place `i`, and that it is no longer than an account may be. -/
theorem account_there (l : c.Clean) {i : Nat} (hi : i < c.instr.accounts.size) : ∃ a k, c.table.accounts[idxOf c.instr i]? = some a ∧ c.table.keys[idxOf c.instr i]? = some k ∧ a.lamports < 2 ^ 64 ∧ a.data.size ≤ 10485760 := by
  obtain ⟨h1, h2, h3⟩ := first_is hi l.named.few
  obtain ⟨ha, hk⟩ := l.named.there _ (Nat.lt_of_le_of_lt h1 hi) h2
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  have ha : c.table.accounts[idxOf c.instr (firstOf c.instr i)]? = some a := ha
  have hk : c.table.keys[idxOf c.instr (firstOf c.instr i)]? = some k := hk
  rw [h3] at ha hk
  exact ⟨a, k, ha, hk, l.fits _ _ ha⟩

/-- What a record says, for the account in place `i`. -/
theorem record_at {pk : Svm.Pubkey} (B : c.Buffer pk) (l : c.Clean) {i : Nat} (hi : i < c.instr.accounts.size) {a : Svm.Account} {k : Svm.Pubkey} (ha : c.table.accounts[idxOf c.instr i]? = some a) (hk : c.table.keys[idxOf c.instr i]? = some k) :
    Seg c.sr.buffer (placeOf c.table c.instr i) (fullRecord (c.instr.accounts.getD (firstOf c.instr i) default).isSigner (c.instr.accounts.getD (firstOf c.instr i) default).isWritable k a) := by
  obtain ⟨h1, h2, h3⟩ := first_is hi l.named.few
  rw [B.buffer]
  exact record_there (Nat.lt_of_le_of_lt h1 hi) h2 (by rw [h3]; exact ha) (by rw [h3]; exact hk)

theorem small_nat {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := lit_toNat h

/-- **The specification's input is laid out as the program walks it.** -/
theorem laid_out {pk : Svm.Pubkey} (B : c.Buffer pk) (l : c.Clean) {g : GuestMem} (F : Flat g) (h : Holds g c.sr.buffer) (few : c.instr.accounts.size ≤ 32) :
    Laid g c.instr.accounts.size (fun i => input + near c.table c.instr i) (fun i => input + placeOf c.table c.instr i) (fun i => (acctOf c.table c.instr (firstOf c.instr i)).data.size)
      (input + near c.table c.instr c.instr.accounts.size + 8) c.instr.data.size := by
  obtain ⟨t1, t2, t3⟩ := tail_there (pk := pk) (cfg := .ofFeatures c.env.features) (T := c.table) (instr := c.instr)
  rw [← B.buffer] at t1 t2 t3
  have cm : maxLen = 16777216 := rfl
  have ln := l.named.data
  refine ⟨few, ?_, ?_, fun i hi => ?_, rfl, ?_, by omega⟩
  · obtain ⟨x, hx⟩ := buf_prefix (t := c.table) (instr := c.instr) (.ofFeatures c.env.features) pk (Nat.zero_le _)
    have s : Seg c.sr.buffer 0 (Svm.Bytes.u64le c.instr.accounts.size) := by
      rw [B.buffer, hx]; simp only [legacyPre, ByteArray.append_assoc]; exact (Seg.refl _).inl
    have f := s.fits
    rw [Refine.u64le_size] at f
    have r := s.read64 0 (by rw [Refine.u64le_size]; decide)
    rw [read64_u64le] at r
    exact (h.word F (x := 0) f).trans (congrArg some r)
  · show input + near c.table c.instr 0 = _
    unfold near legacyPre legacyRecords
    rw [ByteArray.size_append, Refine.u64le_size]; rfl
  · cases hd : Svm.Serialize.duplicateOf c.instr.accounts i (c.instr.accounts.getD i default) with
    | none =>
      have f : Fresh c.instr i := hd
      have e := first_fresh f
      obtain ⟨a, k, ha, hk, -, sz⟩ := account_there l hi
      have R := recordAt (record_at B l hi ha hk)
      have ea : acctOf c.table c.instr i = a := get_acct ha
      have pl : placeOf c.table c.instr i = near c.table c.instr i := by unfold placeOf; rw [e]
      rw [pl] at R
      have fits := R.fits
      refine .inl ⟨?_, by rw [pl], ?_, by rw [e, ea]; omega, by rw [e, stride_next l.named.there hi f, Nat.add_assoc]⟩
      · rw [h.byte F (by omega), R.mark]; rfl
      · rw [e, ea, Nat.add_assoc, h.word F (by show _ + 80 + 8 ≤ _; omega)]; exact congrArg some R.len
    | some e =>
      obtain ⟨h1, h2, h3⟩ := duplicateOf_first _ _ _ hd
      obtain ⟨g1, g2⟩ := again_there (T := c.table) (cfg := .ofFeatures c.env.features) (pk := pk) hi hd
      rw [← B.buffer] at g1 g2
      have fe : firstOf c.instr i = firstOf c.instr e := by rw [first_fresh h3]; unfold firstOf; rw [hd]; rfl
      refine .inr ⟨e, h1, ?_, by unfold placeOf; rw [fe], by rw [fe], by rw [near_again hd, Nat.add_assoc]⟩
      rw [h.byte F g2, g1]
      refine congrArg some (UInt64.toNat_inj.mp ?_)
      rw [UInt8.toNat_toUInt64, UInt8.toNat_ofNat', lit_toNat (by omega)]; omega
  · have f := t1.fits
    rw [Refine.u64le_size] at f
    have r := t1.read64 0 (by rw [Refine.u64le_size]; decide)
    rw [read64_u64le, Nat.add_zero] at r
    exact (h.word F f).trans (congrArg some r)

/-! ## What the walk finds -/

/-- What a walk over the input finds. -/
structure Found (c : Course) (m : Sbpf.GuestMem) (n : Nat) (A : Nat → Nat) (D l : Nat) : Prop where
  count : n = c.instr.accounts.size
  long : l = c.instr.data.size
  whole : Whole m D l
  data : Vault.bytesAt m (.ofNat D) l = c.instr.data.data.toList
  prog : ∀ k, c.table.programKey? c.instr = some k → progOf m D l = dgK k
  low : ∀ i, i < n → input ≤ A i ∧ A i < 2 ^ 40
  one : ∀ i j, i < n → j < n → (A i = A j ↔ idxOf c.instr i = idxOf c.instr j)
  key : ∀ i k, i < n → c.table.keys[idxOf c.instr i]? = some k → keyOf_ m A i = dgK k
  shows_ : ∀ i a, i < n → c.table.accounts[idxOf c.instr i]? = some a → ShowsA ⟨m, A i⟩ a
  /-- Behind an account's bytes there are zeros, as far as it may grow. -/
  zeros : ∀ i a, i < n → c.table.accounts[idxOf c.instr i]? = some a → ∀ q, a.data.size ≤ q → q < a.data.size + growth → (memOf m).byte (.ofNat (A i + (aData + q))) = 0
  /-- The flags are those of the place that names the account first. -/
  flags : ∀ i, i < n → ∃ (j : Nat) (ia : Svm.InstrAccount), j ≤ i ∧ c.instr.accounts[j]? = some ia ∧ ia.indexInTxn = idxOf c.instr i ∧ m.load .b1 (.ofNat (A i + aSigner)) = some (if ia.isSigner then 1 else 0) ∧
    m.load .b1 (.ofNat (A i + aWritable)) = some (if ia.isWritable then 1 else 0)
  /-- The runtime has noted these places. -/
  metas : ∀ i, i < n → (c.sr.metas.getD i default).vmKeyAddr = A i + 8 ∧ (c.sr.metas.getD i default).vmOwnerAddr = A i + 40 ∧ (c.sr.metas.getD i default).vmLamportsAddr = A i + 72 ∧ (c.sr.metas.getD i default).vmDataAddr = A i + 88

/-- **A record in a buffer that the memory holds is the account.** -/
theorem record_shows {g : GuestMem} {b : ByteArray} (F : Flat g) (h : Holds g b) {x : Nat} {s : Bool} {k : Svm.Pubkey} {a : Svm.Account} (R : RecordAt b x s k a) (la : a.lamports < 2 ^ 64) (sz : a.data.size ≤ 10485760) : ShowsA ⟨g, input + x⟩ a := by
  have fits := R.fits
  refine ⟨fun j hj => ?_, ⟨_, ?_, small_nat la⟩, ⟨_, ?_, small_nat (by omega)⟩, fun o ho => ?_⟩
  · have := h.word F (x := x + 40 + 8 * j) (by omega)
    rw [R.owner (8 * j) (by omega), ← word_at] at this
    simpa only [Acc.hw, aOwner, Nat.add_assoc] using this
  · have := h.word F (x := x + 72) (by omega)
    rw [R.lamports] at this
    simpa only [Acc.hw, aLamports, Nat.add_assoc] using this
  · have := h.word F (x := x + 80) (by omega)
    rw [R.len] at this
    simpa only [Acc.hw, aLen, Nat.add_assoc] using this
  · have := h (x + 88 + o) (by omega)
    rw [R.dataSeg.get o ho] at this
    simpa only [aData, Nat.add_assoc] using this

theorem flag_word' (b : Bool) : (if b then (1 : UInt8) else 0).toUInt64 = if b then 1 else 0 := by cases b <;> rfl

theorem found_at {pk : Svm.Pubkey} (B : c.Buffer pk) (o : c.Older) (l : c.Clean) {g : GuestMem} (F : Flat g) (h : Holds g c.sr.buffer) (R : SolanaLift.Vault.Roomy 32768 g) :
    Found c g c.instr.accounts.size (fun i => input + placeOf c.table c.instr i) (input + near c.table c.instr c.instr.accounts.size + 8) c.instr.data.size := by
  obtain ⟨-, t2, t3⟩ := tail_there (pk := pk) (cfg := .ofFeatures c.env.features) (T := c.table) (instr := c.instr)
  rw [← B.buffer] at t2 t3
  have i0 : input = 17179869184 := rfl
  have short := o.short
  have e3 := t3.fits
  rw [Svm.Pubkey.size_eq] at e3
  refine ⟨rfl, rfl, ⟨R.word F (by omega) (by omega), ?_⟩, ?_, fun k hk => ?_, fun i hi => ?_, fun i j hi hj => ?_, fun i k hi hk => ?_, fun i a hi ha => ?_, fun i a hi ha q h1 h2 => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have := h.word F (x := near c.table c.instr c.instr.accounts.size + 8 + c.instr.data.size + 24) (by omega)
    exact ⟨_, by simpa only [Nat.add_assoc] using this⟩
  · rw [Nat.add_assoc]; exact h.bytes t2
  · obtain rfl : pk = k := Option.some.inj (B.program.symm.trans hk)
    have := h.digest F (x := near c.table c.instr c.instr.accounts.size + 8 + c.instr.data.size) (k := pk) e3 fun i hi => t3.read64 i (by rw [Svm.Pubkey.size_eq]; omega)
    simpa only [progOf, Nat.add_assoc] using this
  all_goals try obtain ⟨a', k', ha', hk', la, sz⟩ := account_there l hi
  all_goals try have R' := recordAt (record_at B l hi ha' hk')
  all_goals try have fits := R'.fits
  · omega
  · rw [← place_one l.named.there l.named.few hi hj]; omega
  · cases hk'.symm.trans hk
    have := h.digest F (x := placeOf c.table c.instr i + 8) (k := k) (by omega) R'.key
    simpa only [keyOf_, aKey, Nat.add_assoc] using this
  · cases ha'.symm.trans ha
    exact record_shows F h R' la sz
  · cases ha'.symm.trans ha
    simp only [growth] at h2
    have := (h (placeOf c.table c.instr i + 88 + q) (by omega)).1
    rw [R'.pad q h1 h2] at this
    simpa only [aData, Nat.add_assoc] using this
  · obtain ⟨h1, h2, h3⟩ := first_is hi l.named.few
    have hj : firstOf c.instr i < c.instr.accounts.size := Nat.lt_of_le_of_lt h1 hi
    have ge : c.instr.accounts.getD (firstOf c.instr i) default = c.instr.accounts[firstOf c.instr i] := by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]; rfl
    have s := h.byte F (x := placeOf c.table c.instr i + 1) (by omega)
    have w := h.byte F (x := placeOf c.table c.instr i + 2) (by omega)
    rw [R'.signer, flag_word'] at s
    rw [writable_at (record_at B l hi ha' hk'), flag_word'] at w
    refine ⟨_, _, h1, by rw [Array.getElem?_eq_getElem hj, ← ge], h3, ?_, ?_⟩
    · simpa only [aSigner, Nat.add_assoc] using s
    · simpa only [aWritable, Nat.add_assoc] using w
  · rw [B.metas i hi]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem Found.congr {m : GuestMem} {n D k : Nat} {A A' : Nat → Nat} (f : Found c m n A D k) (h : ∀ i, i < n → A' i = A i) : Found c m n A' D k where
  count := f.count
  long := f.long
  whole := f.whole
  data := f.data
  prog := f.prog
  low i hi := by rw [h i hi]; exact f.low i hi
  one i j hi hj := by rw [h i hi, h j hj]; exact f.one i j hi hj
  key i k hi hk := by unfold keyOf_; rw [h i hi]; exact f.key i k hi hk
  shows_ i a hi ha := by rw [h i hi]; exact f.shows_ i a hi ha
  zeros i a hi ha := by rw [h i hi]; exact f.zeros i a hi ha
  flags i hi := by rw [h i hi]; exact f.flags i hi
  metas i hi := by rw [h i hi]; exact f.metas i hi

/-- The heap is not shorter than the program takes it to be. -/
theorem start_roomy (o : c.Older) : SolanaLift.Vault.Roomy 32768 (guest c.start.mem) := fun p a b => by
  have hh : Vault.heap = 12884901888 := rfl
  have sz : (guest c.start.mem).heap.data.size = c.env.heapSize := Path.zeros_size _
  have := o.heap.1
  refine .inr (.inr (.inl ?_))
  rw [lit_toNat (by omega)]
  show _ ∧ _ < _ + (guest c.start.mem).heap.data.size
  omega
end

theorem first_word (g : GuestMem) : (Vault.Kit.w8 (lit input)).val g = wd g (input + 0) := by
  show g.load .b8 (.ofNat input + off (.ofNat 0)) = _
  rw [off_zero, UInt64.add_zero]; rfl

/-- **What the program finds in its input** are the accounts that its instruction names, as the table has them, the instruction's data and its own address. -/
theorem found (c : Course) (o : c.Older) (l : c.Clean) {S : Runtime} (_T : Tidy' S) (one : One c.start.mem) (buf : inputOf_ c.start.mem = c.sr.buffer) {m : Sbpf.GuestMem} {n D k : Nat} {A L : Nat → Nat}
    (w : Walks S (guest c.start.mem) m) (b : Began (guest c.start.mem) m n A L D k) : Found c m n A D k := by
  obtain ⟨pk, B⟩ := c.buffer_is o l
  have F := guest_flat one
  have h : Holds (guest c.start.mem) c.sr.buffer := buf ▸ guest_holds one
  have R := start_roomy o
  obtain ⟨n', m0, tag, e, v, K, t⟩ := w
  have hh : Vault.heap = 12884901888 := rfl
  have i0 : input = 17179869184 := rfl
  have short := o.short
  -- The program has seen that there are no more accounts than it takes.
  have few : c.instr.accounts.size ≤ 32 := by
    obtain ⟨_, e1, -⟩ := all_ok (show (Stm.all _).eval S statements (n' + 1) 0 _ = _ from e)
    obtain ⟨x, y, h1, h2, h3⟩ := le_held (must_ok e1).1
    have count := (Layout.began o.laid).1
    obtain ⟨x', hx⟩ := buf_prefix (t := c.table) (instr := c.instr) (.ofFeatures c.env.features) pk (Nat.zero_le _)
    have s : Seg c.sr.buffer 0 (Svm.Bytes.u64le c.instr.accounts.size) := by
      rw [B.buffer, hx]; simp only [legacyPre, ByteArray.append_assoc]; exact (Seg.refl _).inl
    have f := s.fits
    rw [Refine.u64le_size] at f
    have r := s.read64 0 (by rw [Refine.u64le_size]; decide)
    rw [read64_u64le] at r
    have r := (h.word F (x := 0) f).trans (congrArg some r)
    rw [first_word] at h1
    have ex : x = .ofNat c.instr.accounts.size := Option.some.inj (h1.symm.trans r)
    have ey : UInt64.ofNat maxAccounts = y := Option.some.inj h2
    rw [ex, ← ey, lit_toNat (by unfold Svm.maxInstrAccounts at count; omega), lit_toNat (by decide)] at h3
    exact h3
  obtain ⟨m0', th, K0, wk⟩ := accounts_go (S := S) (d := 0) F R (laid_out B l F h few)
  obtain rfl := th.one e
  have t0 : tagAt = Vault.heap + 1176 := rfl
  have B' : Began (guest c.start.mem) m _ _ _ _ _ := ⟨K.flat, wk.keeps K0.flat K (by intro x hx; cases List.mem_singleton.1 hx; simp only; omega), b.kept⟩
  obtain ⟨rfl, rfl, rfl, same⟩ := began_same (.refl K.flat) B' b
  exact (found_at B o l b.flat (h.keeps b.kept (by omega)) (R.keeps b.kept)).congr same

#assert_std_axioms laid_out found
end SolanaLift.Ran
