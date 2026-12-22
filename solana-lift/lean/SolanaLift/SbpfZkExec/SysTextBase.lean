-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.SymStep
import Lean.Elab.Term
import SolanaLift.SbpfZkExec.SysBase

/-!
# Byte-level facts of the text, descriptor and hash syscalls

* `bytesAt`: the bytes of a slice of a buffer.
* `validUtf8_bytesAt`: the two UTF-8 checks agree.
* `sliceDescs_succ`: slice descriptors, as each machine reads them.
* `sha256_stream`: hashing slices in turn is hashing their concatenation.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm
open Trjitt

set_option autoImplicit false

/-- `private_in% d n`: the private definition named `n` that the definition `d` uses. -/
elab "private_in% " d:ident n:ident : term => do
  let env ← Lean.getEnv
  let some info := env.find? d.getId.eraseMacroScopes | throwError "unknown definition {d}"
  let some value := info.value? | throwError "{d} has no value"
  let want := n.getId.eraseMacroScopes
  let used := value.getUsedConstants
  -- A structural recursion keeps its body in an auxiliary definition under its name.
  let aux := used.filterMap fun c =>
    if info.name.isPrefixOf c then (env.find? c).bind (·.value?) else none
  match (used ++ aux.flatMap (·.getUsedConstants)).find? fun c => (Lean.privateToUserName? c).any (want.isSuffixOf ·) with
  | some c => return Lean.mkConst c
  | none => throwError "{d} uses no private definition {n}"

set_option quotPrecheck false
local notation "readU32BE" =>
  private_in% Trjitt.SvmSyscalls.sha256Compress.loadW readU32BE
local notation "pushSliceBytes" =>
  private_in% Trjitt.SvmSyscalls.sha256UpdateSlice pushSliceBytes
local notation "sha256FeedBlocks" =>
  private_in% Trjitt.SvmSyscalls.sha256UpdateSlice sha256FeedBlocks

/-! ## Bytes of a slice -/

theorem get!_eq (b : ByteArray) (i : Nat) (h : i < b.size) : b.get! i = b[i] := by
  exact getElem!_pos b.data i h

theorem get!_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b).get! i = a.get! i := by
  rw [get!_eq _ _ (by rw [ByteArray.size_append]; omega), get!_eq _ _ h,
    ByteArray.getElem_append_left h]

theorem get!_append_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) (h' : i < a.size + b.size) :
    (a ++ b).get! i = b.get! (i - a.size) := by
  rw [get!_eq _ _ (by rw [ByteArray.size_append]; omega), get!_eq _ _ (by omega),
    ByteArray.getElem_append_right h]

theorem get!_extract (a : ByteArray) (b e i : Nat) (h : b + i < e) (h' : e ≤ a.size) :
    (a.extract b e).get! i = a.get! (b + i) := by
  rw [get!_eq _ _ (by rw [ByteArray.size_extract]; omega), get!_eq _ _ (by omega),
    ByteArray.getElem_extract]

theorem ext_get! {a b : ByteArray} (hs : a.size = b.size)
    (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  apply ByteArray.ext_getElem hs
  intro i hi hi'
  rw [← get!_eq, ← get!_eq]
  exact h i hi

/-- The `n` bytes of `buf` from `off`, as the word machine holds them. -/
def bytesAt (buf : ByteArray) (off n : Nat) : SbpfWordSem.ByteList :=
  byteList (buf.extract off (off + n))

theorem bytesAt_zero (buf : ByteArray) (off : Nat) : bytesAt buf off 0 = [] := by
  simp [bytesAt, byteList]

theorem bytesAt_succ (buf : ByteArray) (off n : Nat) (h : off + (n + 1) ≤ buf.size) :
    bytesAt buf off (n + 1) = (buf.get! off).toBitVec :: bytesAt buf (off + 1) n := by
  have e : buf.extract off (off + (n + 1)) =
      ⟨#[buf.get! off]⟩ ++ buf.extract (off + 1) (off + 1 + n) := by
    have hs : (⟨#[buf.get! off]⟩ : ByteArray).size = 1 := rfl
    apply ext_get!
    · simp only [ByteArray.size_extract, ByteArray.size_append, hs]; omega
    · intro i hi
      rw [ByteArray.size_extract] at hi
      rw [get!_extract _ _ _ _ (by omega) h]
      by_cases h0 : i = 0
      · subst h0
        rw [get!_append_left _ _ _ (by rw [hs]; omega)]
        rfl
      · rw [get!_append_right _ _ _ (by rw [hs]; omega)
          (by rw [ByteArray.size_extract, hs]; omega), hs, get!_extract _ _ _ _ (by omega) (by omega)]
        congr 1
        omega
  rw [bytesAt, e, byteList_append]
  simp [byteList, byteArray_toList, bytesAt]

theorem bytesAt_drop (buf : ByteArray) (off n k : Nat) (h : off + (n + k) ≤ buf.size) :
    (bytesAt buf off (n + k)).drop k = bytesAt buf (off + k) n := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, bytesAt_succ _ _ _ (by omega), List.drop_succ_cons, ih _ (by omega)]
    congr 1
    omega

/-! ## Text -/

theorem ite_false_eq_and (c : Prop) [Decidable c] (x : Bool) :
    (if c then x else false) = (decide c && x) := by
  by_cases h : c <;> simp [h]

theorem validUtf8_bytesAt (buf : ByteArray) (rem idx : Nat) (h : idx + rem ≤ buf.size) :
    SvmSyscalls.isValidUtf8Slice.go buf rem idx = SbpfWordSem.validUtf8 (bytesAt buf idx rem) := by
  induction rem using Nat.strongRecOn generalizing idx with
  | _ rem ih =>
  cases rem with
  | zero => rw [bytesAt_zero]; rfl
  | succ r =>
    rw [bytesAt_succ _ _ _ h, SvmSyscalls.isValidUtf8Slice.go.eq_def, SbpfWordSem.validUtf8.eq_def]
    have hb : ∀ x y : UInt8, (x == y) = (x.toBitVec == y.toBitVec) := by
      intro x y
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt8.toBitVec_inj]
    have e1 := ih r (by omega) (idx + 1) (by omega)
    simp only [hb, UInt8.le_iff_toBitVec_le, ge_iff_le, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq, UInt8.toBitVec_and]
    generalize (buf.get! idx).toBitVec = b0
    rcases r with _ | _ | _ | r
    · simp only [e1, bytesAt_zero]
      rfl
    · have e2 := ih 0 (by omega) (idx + 2) (by omega)
      rw [bytesAt_succ _ _ _ (by omega : idx + 1 + (0 + 1) ≤ _)] at e1 ⊢
      simp only [e1, e2, bytesAt_zero]
      simp only [ite_false_eq_and, Bool.beq_eq_decide_eq]
      rfl
    · have e2 := ih 1 (by omega) (idx + 2) (by omega)
      have e3 := ih 0 (by omega) (idx + 3) (by omega)
      rw [bytesAt_succ _ _ _ (by omega : idx + 1 + (1 + 1) ≤ _),
        bytesAt_succ _ _ _ (by omega : idx + 1 + 1 + (0 + 1) ≤ _)] at e1 ⊢
      rw [bytesAt_succ _ _ _ (by omega : idx + 2 + (0 + 1) ≤ _)] at e2
      simp only [e1, e2, e3, bytesAt_zero]
      simp only [Nat.add_assoc, Nat.reduceAdd, ite_false_eq_and, Bool.decide_and, Bool.beq_eq_decide_eq]
      rfl
    · have e2 := ih (r + 2) (by omega) (idx + 2) (by omega)
      have e3 := ih (r + 1) (by omega) (idx + 3) (by omega)
      have e4 := ih r (by omega) (idx + 4) (by omega)
      rw [bytesAt_succ _ _ _ (by omega : idx + 1 + (r + 2 + 1) ≤ _),
        bytesAt_succ _ _ _ (by omega : idx + 1 + 1 + (r + 1 + 1) ≤ _),
        bytesAt_succ _ _ _ (by omega : idx + 1 + 1 + 1 + (r + 1) ≤ _)] at e1 ⊢
      rw [bytesAt_succ _ _ _ (by omega : idx + 2 + (r + 1 + 1) ≤ _),
        bytesAt_succ _ _ _ (by omega : idx + 2 + 1 + (r + 1) ≤ _)] at e2
      rw [bytesAt_succ _ _ _ (by omega : idx + 3 + (r + 1) ≤ _)] at e3
      simp only [e1, e2, e3, e4]
      simp only [Nat.add_assoc, Nat.reduceAdd, ite_false_eq_and, Bool.decide_and, Bool.beq_eq_decide_eq]
      rfl

theorem isValidUtf8Slice_eq (buf : ByteArray) (off len : Nat) (h : off + len ≤ buf.size) :
    SvmSyscalls.isValidUtf8Slice buf off len = SbpfWordSem.validUtf8 (bytesAt buf off len) :=
  validUtf8_bytesAt buf len off h

/-! ## Descriptors -/

theorem le_bits (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((b0.setWidth 32 ||| b1.setWidth 32 <<< 8 ||| b2.setWidth 32 <<< 16 |||
        b3.setWidth 32 <<< 24).setWidth 64 |||
      (b4.setWidth 32 ||| b5.setWidth 32 <<< 8 ||| b6.setWidth 32 <<< 16 |||
        b7.setWidth 32 <<< 24).setWidth 64 <<< 32 : BitVec 64) =
    b0.setWidth 64 ||| ((b1.setWidth 64 ||| ((b2.setWidth 64 ||| ((b3.setWidth 64 |||
      ((b4.setWidth 64 ||| ((b5.setWidth 64 ||| ((b6.setWidth 64 ||| ((b7.setWidth 64 |||
        (0#64 <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8)) <<< 8) := by
  ext j hj
  simp
  grind

theorem leWord_bytesAt (b : ByteArray) (off n : Nat) (h : off + (n + 8) ≤ b.size) :
    SbpfWordSem.leWord (bytesAt b off (n + 8)) = (Sbpf.readU64LE b off).toBitVec := by
  iterate 8 rw [bytesAt_succ _ _ _ (by omega)]
  exact (le_bits _ _ _ _ _ _ _ _).symm

/-- The descriptors from `idx` on: the first, as the reference machine reads it, and the rest. -/
theorem sliceDescs_succ (descs : ByteArray) (dOff idx k : Nat)
    (h : dOff + (idx + (k + 1)) * 16 ≤ descs.size) :
    SbpfWordSem.sliceDescs (bytesAt descs (dOff + idx * 16) ((k + 1) * 16)) (k + 1) =
      ((Sbpf.readU64LE descs (dOff + idx * 16)).toBitVec,
        (Sbpf.readU64LE descs (dOff + idx * 16 + 8)).toBitVec) ::
      SbpfWordSem.sliceDescs (bytesAt descs (dOff + (idx + 1) * 16) (k * 16)) k := by
  have e : (k + 1) * 16 = k * 16 + 8 + 8 := by omega
  rw [SbpfWordSem.sliceDescs, e, leWord_bytesAt _ _ _ (by omega),
    bytesAt_drop _ _ _ _ (by omega), leWord_bytesAt _ _ _ (by omega),
    show k * 16 + 8 + 8 = k * 16 + 16 from rfl, bytesAt_drop _ _ _ _ (by omega)]
  congr 3
  omega

/-! ## SHA-256 over slices -/

theorem pushSliceBytes_eq (src : ByteArray) :
    ∀ (k : Nat) (dst : ByteArray) (idx : Nat), idx + k ≤ src.size →
      pushSliceBytes dst src idx k = dst ++ src.extract idx (idx + k) := by
  intro k
  induction k with
  | zero => intro dst idx _; simp; rfl
  | succ k ih =>
    intro dst idx h
    show pushSliceBytes (dst.push (src.get! idx)) src (idx + 1) k = _
    rw [ih _ _ (by omega)]
    have hs : (dst.push (src.get! idx)) = dst ++ src.extract idx (idx + 1) := by
      rw [ByteArray.extract_add_one (by omega), ← get!_eq _ _ (by omega),
        ByteArray.append_toByteArray_singleton]
    rw [hs, ByteArray.append_assoc, ByteArray.extract_append_extract]
    congr 2 <;> omega

theorem readU32BE_congr {b b' : ByteArray} {o o' : Nat}
    (h : ∀ j, j < 4 → b.get! (o + j) = b'.get! (o' + j)) : readU32BE b o = readU32BE b' o' := by
  show ((b.get! o).toUInt32 <<< 24) ||| ((b.get! (o + 1)).toUInt32 <<< 16) |||
      ((b.get! (o + 2)).toUInt32 <<< 8) ||| (b.get! (o + 3)).toUInt32 =
    ((b'.get! o').toUInt32 <<< 24) ||| ((b'.get! (o' + 1)).toUInt32 <<< 16) |||
      ((b'.get! (o' + 2)).toUInt32 <<< 8) ||| (b'.get! (o' + 3)).toUInt32
  rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), show b.get! o = b'.get! o' from
    h 0 (by decide)]

theorem loadW_congr {b b' : ByteArray} {o o' : Nat} (h : ∀ j, j < 64 → b.get! (o + j) = b'.get! (o' + j)) :
    ∀ (rem i : Nat) (acc : Array UInt32), i + rem ≤ 16 →
      SvmSyscalls.sha256Compress.loadW b o rem i acc =
        SvmSyscalls.sha256Compress.loadW b' o' rem i acc := by
  intro rem
  induction rem with
  | zero => intro i acc _; rfl
  | succ k ih =>
    intro i acc hi
    rw [SvmSyscalls.sha256Compress.loadW, SvmSyscalls.sha256Compress.loadW, ih _ _ (by omega),
      readU32BE_congr (b' := b') (o' := o' + i * 4) (fun j hj => by
        rw [Nat.add_assoc, h _ (by omega), Nat.add_assoc])]

/-- The compression of a block reads its 64 bytes. -/
theorem compress_congr (w : SvmSyscalls.Sha256Words) {b b' : ByteArray} {o o' : Nat}
    (h : ∀ j, j < 64 → b.get! (o + j) = b'.get! (o' + j)) :
    SvmSyscalls.sha256Compress w b o = SvmSyscalls.sha256Compress w b' o' := by
  unfold SvmSyscalls.sha256Compress
  rw [loadW_congr h 16 0 _ (by decide)]

theorem feedBlocks_congr {b b' : ByteArray} :
    ∀ (k : Nat) (w : SvmSyscalls.Sha256Words) (o o' : Nat),
      (∀ j, j < 64 * k → b.get! (o + j) = b'.get! (o' + j)) →
      sha256FeedBlocks w b o k = sha256FeedBlocks w b' o' k := by
  intro k
  induction k with
  | zero => intro w o o' _; rfl
  | succ k ih =>
    intro w o o' h
    show sha256FeedBlocks (SvmSyscalls.sha256Compress w b o) b (o + 64) k =
      sha256FeedBlocks (SvmSyscalls.sha256Compress w b' o') b' (o' + 64) k
    rw [compress_congr w (b' := b') (o' := o') (fun j hj => h j (by omega))]
    exact ih _ _ _ fun j hj => by
      rw [Nat.add_assoc, Nat.add_assoc]; exact h (64 + j) (by omega)

theorem feedBlocks_add (b : ByteArray) :
    ∀ (k l : Nat) (w : SvmSyscalls.Sha256Words) (o : Nat),
      sha256FeedBlocks w b o (k + l) =
        sha256FeedBlocks (sha256FeedBlocks w b o k) b (o + 64 * k) l := by
  intro k
  induction k with
  | zero => intro l w o; rw [Nat.zero_add]; rfl
  | succ k ih =>
    intro l w o
    rw [Nat.add_right_comm]
    show sha256FeedBlocks (SvmSyscalls.sha256Compress w b o) b (o + 64) (k + l) =
      sha256FeedBlocks (sha256FeedBlocks (SvmSyscalls.sha256Compress w b o) b (o + 64) k) b _ l
    rw [ih, show o + 64 + 64 * k = o + 64 * (k + 1) by omega]

/-- `st` is the streaming state after the bytes `msg`: its whole blocks are compressed, the rest
is buffered. -/
structure Streamed (st : SvmSyscalls.Sha256State) (msg : ByteArray) : Prop where
  words : st.words =
    sha256FeedBlocks SvmSyscalls.sha256Init.words msg 0 (msg.size / 64)
  buf : st.buf = msg.extract (64 * (msg.size / 64)) msg.size
  totalLen : st.totalLen = msg.size.toUInt64

theorem Streamed.unique {st st' : SvmSyscalls.Sha256State} {msg : ByteArray}
    (h : Streamed st msg) (h' : Streamed st' msg) : st = st' := by
  cases st; cases st'
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  simp only at h1 h2 h3 h1' h2' h3'
  rw [h1, h2, h3, h1', h2', h3']

theorem Streamed.init : Streamed SvmSyscalls.sha256Init ByteArray.empty := by
  refine ⟨rfl, ?_, rfl⟩
  simp [SvmSyscalls.sha256Init]

theorem Streamed.update {st : SvmSyscalls.Sha256State} {msg : ByteArray} (h : Streamed st msg)
    (src : ByteArray) (off len : Nat) (hl : off + len ≤ src.size) :
    Streamed (SvmSyscalls.sha256UpdateSlice st src off len)
      (msg ++ src.extract off (off + len)) := by
  obtain ⟨hw, hb, ht⟩ := h
  have hxs : (src.extract off (off + len)).size = len := by
    rw [ByteArray.size_extract]; omega
  have hN : (msg ++ src.extract off (off + len)).size = msg.size + len := by
    rw [ByteArray.size_append, hxs]
  have hbs : st.buf.size = msg.size % 64 := by
    rw [hb, ByteArray.size_extract]; omega
  have hL : ∀ i, i < msg.size → (msg ++ src.extract off (off + len)).get! i = msg.get! i :=
    fun i hi => get!_append_left _ _ _ hi
  have hR : ∀ i, i < len → (msg ++ src.extract off (off + len)).get! (msg.size + i) =
      src.get! (off + i) := fun i hi => by
    rw [get!_append_right _ _ _ (by omega) (by rw [hxs]; omega),
      get!_extract _ _ _ _ (by omega) hl]
    congr 1; omega
  have hbg : ∀ i, i < msg.size % 64 → st.buf.get! i = msg.get! (64 * (msg.size / 64) + i) :=
    fun i hi => by rw [hb, get!_extract _ _ _ _ (by omega) (Nat.le_refl _)]
  have hT : st.totalLen + len.toUInt64 = (msg.size + len).toUInt64 := by
    rw [ht]
    apply UInt64.toNat_inj.mp
    simp [Nat.toUInt64]
  generalize hNd : msg ++ src.extract off (off + len) = N at hN hL hR
  have hw' : st.words = sha256FeedBlocks SvmSyscalls.sha256Init.words N 0 (msg.size / 64) := by
    rw [hw]
    exact feedBlocks_congr _ _ _ _ fun j hj => by rw [hL _ (by omega)]
  unfold SvmSyscalls.sha256UpdateSlice
  by_cases h1 : st.buf.size + len < 64
  · simp only [h1, ↓reduceIte]
    refine ⟨?_, ?_, by rw [hN]; exact hT⟩
    · rw [hN, show (msg.size + len) / 64 = msg.size / 64 by omega]
      exact hw'
    · show pushSliceBytes st.buf src off len = _
      rw [pushSliceBytes_eq _ _ _ _ hl]
      apply ext_get!
      · rw [ByteArray.size_append, hxs, ByteArray.size_extract]; omega
      · intro i hi
        rw [ByteArray.size_append, hxs] at hi
        rw [get!_extract _ _ _ _ (by omega) (Nat.le_refl _)]
        by_cases hi' : i < st.buf.size
        · rw [get!_append_left _ _ _ hi', hbg _ (by omega), hL _ (by omega)]
          congr 1; omega
        · rw [get!_append_right _ _ _ (by omega) (by rw [hxs]; omega),
            get!_extract _ _ _ _ (by omega) hl, ← hR _ (by omega)]
          congr 1; omega
  -- The last two cases: the bytes left over after the whole blocks.
  have tail : ∀ o l, o + l = off + len → 64 * ((msg.size + len) / 64) + l = msg.size + len →
      off ≤ o → pushSliceBytes (ByteArray.emptyWithCapacity l) src o l =
        N.extract (64 * (N.size / 64)) N.size := by
    intro o l ho hl' hoff
    rw [pushSliceBytes_eq _ _ _ _ (by omega)]
    have he : (ByteArray.emptyWithCapacity l) = ByteArray.empty := rfl
    rw [he, ByteArray.empty_append]
    apply ext_get!
    · rw [ByteArray.size_extract, ByteArray.size_extract]; omega
    · intro i hi
      rw [ByteArray.size_extract] at hi
      rw [get!_extract _ _ _ _ (by omega) (by omega), get!_extract _ _ _ _ (by omega) (Nat.le_refl _),
        hN, show 64 * ((msg.size + len) / 64) + i = msg.size + (o + i - off) by omega,
        hR _ (by omega)]
      congr 1; omega
  by_cases h2 : st.buf.size > 0
  · simp only [h1, h2, ↓reduceIte]
    refine ⟨?_, ?_, by rw [hN]; exact hT⟩
    · show sha256FeedBlocks (SvmSyscalls.sha256Compress st.words
          (pushSliceBytes st.buf src off (64 - st.buf.size)) 0) src (off + (64 - st.buf.size))
          ((len - (64 - st.buf.size)) / 64) = _
      rw [hN, show (msg.size + len) / 64 =
          msg.size / 64 + (1 + (len - (64 - st.buf.size)) / 64) by omega,
        feedBlocks_add, feedBlocks_add, ← hw']
      have hc : sha256FeedBlocks st.words N (0 + 64 * (msg.size / 64)) 1 =
          SvmSyscalls.sha256Compress st.words
            (pushSliceBytes st.buf src off (64 - st.buf.size)) 0 := by
        show SvmSyscalls.sha256Compress st.words N _ = _
        apply compress_congr
        intro j hj
        rw [pushSliceBytes_eq _ _ _ _ (by omega)]
        by_cases hj' : j < st.buf.size
        · rw [Nat.zero_add, Nat.zero_add, get!_append_left _ _ _ hj', hbg _ (by omega),
            hL _ (by omega)]
        · rw [Nat.zero_add, Nat.zero_add, get!_append_right _ _ _ (by omega)
              (by rw [ByteArray.size_extract]; omega),
            get!_extract _ _ _ _ (by omega) (by omega), ← hR _ (by omega)]
          congr 1; omega
      rw [hc]
      exact feedBlocks_congr _ _ _ _ fun j hj => by
        rw [Nat.add_assoc, ← hR _ (by omega)]
        congr 1; omega
    · exact tail _ _ (by omega) (by omega) (by omega)
  · simp only [h1, h2, ↓reduceIte]
    refine ⟨?_, ?_, by rw [hN]; exact hT⟩
    · show sha256FeedBlocks st.words src off (len / 64) = _
      rw [hN, show (msg.size + len) / 64 = msg.size / 64 + len / 64 by omega, feedBlocks_add, ← hw']
      exact feedBlocks_congr _ _ _ _ fun j hj => by
        rw [← hR _ (by omega)]
        congr 1; omega
    · exact tail _ _ (by omega) (by omega) (by omega)

/-- Finishing the stream of `msg` gives the hash of `msg`. -/
theorem sha256_stream {st : SvmSyscalls.Sha256State} {msg : ByteArray} (h : Streamed st msg) :
    SvmSyscalls.sha256Final st = SvmSyscalls.sha256 msg := by
  have h' := Streamed.init.update msg 0 msg.size (by omega)
  rw [Nat.zero_add, ByteArray.extract_zero_size, ByteArray.empty_append] at h'
  rw [SvmSyscalls.sha256, h.unique h']

end SolanaLift.SbpfZkExec
