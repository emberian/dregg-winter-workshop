-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.SvmSyscalls
import Lean.Elab.Term
import SolanaLift.Consensus.Sha256
import Dsig.Tactics.StdAxioms

/-!
# trjitt's SHA-256

`Trjitt.SvmSyscalls.sha256`, the hash of trjitt's `sol_sha256`, streams its input:
`sha256UpdateSlice` compresses the whole blocks and buffers the rest, `sha256Final` pads.

* `Streamed st msg`: `st` is the streaming state after the bytes `msg` (`Streamed.init`,
  `Streamed.update`); `sha256_stream`: finishing it is hashing `msg`.
* `Sha256Stream.compress_eq`: trjitt's compression of a block is `Dsig.Emit.RealCrypto.sha256Compress`
  of its sixteen big-endian words.
* `Streamed.final_eq`, `trjitt_sha256_eq`: trjitt's SHA-256 is `Dsig.Sha256.sha256`, FIPS 180-4.
-/

namespace SolanaLift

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
local notation "pushZeroBytes" =>
  private_in% Trjitt.SvmSyscalls.sha256Final pushZeroBytes
local notation "pushU32BE" =>
  private_in% Trjitt.SvmSyscalls.sha256Final pushU32BE
local notation "sha256K" =>
  private_in% Trjitt.SvmSyscalls.sha256Compress.rounds sha256K

/-! ## Bytes of a buffer -/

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

/-! ## The compression -/

namespace Sha256Stream

open Dsig.Emit.RealCrypto (sha256Compress shaH0 scheduleList roundState roundStep shaK)
open SolanaLift.Consensus.Sha256 (bytes schedule_next schedule_low getD_chunk iter_eq beBytes_eq)

/-- trjitt's chaining state as the specification's vector. -/
def toV (w : SvmSyscalls.Sha256Words) : Vector UInt32 8 :=
  #v[w.h0, w.h1, w.h2, w.h3, w.h4, w.h5, w.h6, w.h7]

theorem getElem!_push (a : Array UInt32) (x : UInt32) (j : Nat) :
    (a.push x)[j]! = if j = a.size then x else a[j]! := by
  by_cases h : j = a.size <;> simp [getElem!_def, Array.getElem?_push, h]

theorem shl_toNat (x : UInt8) (s : UInt32) (h : s.toNat ≤ 24) :
    (x.toUInt32 <<< s).toNat = x.toNat <<< s.toNat := by
  have hx := x.toNat_lt
  have p : x.toNat <<< s.toNat < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]
    calc x.toNat * 2 ^ s.toNat < 2 ^ 8 * 2 ^ s.toNat := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
      _ = 2 ^ (8 + s.toNat) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (show s.toNat < 32 by omega),
    Nat.mod_eq_of_lt p]

theorem readU32BE_eq (b : ByteArray) (p : Nat) :
    readU32BE b p = Dsig.Sha256.word32 (b.get! p) (b.get! (p + 1)) (b.get! (p + 2)) (b.get! (p + 3)) := by
  show ((b.get! p).toUInt32 <<< 24) ||| ((b.get! (p + 1)).toUInt32 <<< 16) |||
      ((b.get! (p + 2)).toUInt32 <<< 8) ||| (b.get! (p + 3)).toUInt32 = _
  generalize b.get! p = x0
  generalize b.get! (p + 1) = x1
  generalize b.get! (p + 2) = x2
  generalize b.get! (p + 3) = x3
  apply UInt32.toNat_inj.1
  have h0 := x0.toNat_lt; have h1 := x1.toNat_lt; have h2 := x2.toNat_lt; have h3 := x3.toNat_lt
  have e1 := Nat.shiftLeft_add_eq_or_of_lt (show x3.toNat < 2 ^ 8 from h3) x2.toNat
  have e2 := Nat.shiftLeft_add_eq_or_of_lt
    (show x2.toNat <<< 8 + x3.toNat < 2 ^ 16 by rw [Nat.shiftLeft_eq]; omega) x1.toNat
  have e3 := Nat.shiftLeft_add_eq_or_of_lt
    (show x1.toNat <<< 16 + (x2.toNat <<< 8 + x3.toNat) < 2 ^ 24 by simp only [Nat.shiftLeft_eq]; omega)
    x0.toNat
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or, shl_toNat x0 24 (by decide),
    shl_toNat x1 16 (by decide), shl_toNat x2 8 (by decide), UInt8.toNat_toUInt32,
    show (8 : UInt32).toNat = 8 from rfl, show (16 : UInt32).toNat = 16 from rfl,
    show (24 : UInt32).toNat = 24 from rfl, Nat.or_assoc, Nat.or_assoc, ← e1, ← e2, ← e3]
  simp only [Dsig.Sha256.word32, UInt32.toNat_ofNat', Nat.shiftLeft_eq]
  omega

/-- trjitt's first loop: the words of the block, big-endian, from `off`. -/
theorem loadW_eq (blk : ByteArray) (off : Nat) :
    ∀ (rem i : Nat) (acc : Array UInt32), acc.size = i →
      (∀ j, j < i → acc[j]! = readU32BE blk (off + j * 4)) →
      (SvmSyscalls.sha256Compress.loadW blk off rem i acc).size = i + rem ∧
        ∀ j, j < i + rem → (SvmSyscalls.sha256Compress.loadW blk off rem i acc)[j]! =
          readU32BE blk (off + j * 4)
  | 0, i, acc, hs, ha => ⟨hs, ha⟩
  | k + 1, i, acc, hs, ha => by
    rw [SvmSyscalls.sha256Compress.loadW, show i + (k + 1) = i + 1 + k by omega]
    apply loadW_eq blk off k (i + 1) _ (by rw [Array.size_push, hs])
    intro j hj
    rw [getElem!_push, hs]
    by_cases e : j = i
    · rw [ite_eq_left e, e]
    · rw [ite_eq_right e]; exact ha j (by omega)

/-- trjitt's second loop: the schedule's words `16 ..< 64`. -/
theorem expandW_eq (m : Vector UInt32 16) :
    ∀ (rem i : Nat) (w : Array UInt32), w.size = i → 16 ≤ i → i + rem ≤ 64 →
      (∀ j, j < i → w[j]! = (scheduleList m).getD j 0) →
      ∀ j, j < i + rem → (SvmSyscalls.sha256Compress.expandW rem i w)[j]! = (scheduleList m).getD j 0
  | 0, _, _, _, _, _, hw => hw
  | k + 1, i, w, hs, hi, hr, hw => by
    simp only [SvmSyscalls.sha256Compress.expandW]
    rw [show i + (k + 1) = i + 1 + k by omega]
    apply expandW_eq m k (i + 1) _ (by rw [Array.size_push, hs]) (by omega) (by omega)
    intro j hj
    rw [getElem!_push, hs]
    by_cases e : j = i
    · rw [ite_eq_left e, e]
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 16 := ⟨i - 16, by omega⟩
      rw [hw _ (by omega), hw _ (by omega), hw _ (by omega), hw _ (by omega),
        show n + 16 - 16 = n by omega, show n + 16 - 15 = n + 1 by omega,
        show n + 16 - 7 = n + 9 by omega, show n + 16 - 2 = n + 14 by omega,
        schedule_next m n (by omega)]
      rfl
    · rw [ite_eq_right e]; exact hw j (by omega)

theorem sha256K_eq : ∀ i : Fin 64, sha256K[i.val]! = UInt32.ofNat (shaK.getD i.val 0) := by decide

/-- trjitt's rounds, from the working variables entering round `i`. -/
theorem rounds_eq (st : SvmSyscalls.Sha256Words) (w : Array UInt32) (ws : Nat → UInt32)
    (hw : ∀ j, j < 64 → w[j]! = ws j) :
    ∀ (rem i : Nat) (a b c d e f g h : UInt32), i + rem = 64 →
      #v[a, b, c, d, e, f, g, h] = roundState (toV st) ws i →
      toV (SvmSyscalls.sha256Compress.rounds st w rem i a b c d e f g h) =
        Vector.ofFn fun k => (toV st)[k] + (roundState (toV st) ws 64)[k]
  | 0, i, a, b, c, d, e, f, g, h, hi, hs => by
    rw [Nat.add_zero] at hi
    subst hi
    rw [← hs]
    apply Vector.ext
    intro k hk
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | n + 8, h => exact absurd h (by omega)
  | k + 1, i, a, b, c, d, e, f, g, h, hi, hs => by
    simp only [SvmSyscalls.sha256Compress.rounds]
    rw [sha256K_eq ⟨i, by omega⟩, hw i (by omega)]
    apply rounds_eq st w ws hw k (i + 1) _ _ _ _ _ _ _ _ (by omega)
    rw [roundState, ← hs]
    rfl

/-- **One compression.** trjitt's compression of the 64 bytes of `blk` at `off` (zero past its
end) is `sha256Compress` of their sixteen big-endian words. -/
theorem compress_eq (st : SvmSyscalls.Sha256Words) (blk : ByteArray) (off : Nat) :
    toV (SvmSyscalls.sha256Compress st blk off) =
      sha256Compress (toV st) (Dsig.Sha256.blockWords (((bytes blk).drop off).take 64)) := by
  generalize hm : Dsig.Sha256.blockWords (((bytes blk).drop off).take 64) = m
  have hl := loadW_eq blk off 16 0 (Array.emptyWithCapacity 64) rfl (fun j hj => absurd hj (by omega))
  have hx := expandW_eq m 48 16 _ hl.1 (Nat.le_refl _) (by decide) (fun j hj => by
    rw [hl.2 j hj, schedule_low m j hj, readU32BE_eq, ← hm]
    simp only [Dsig.Sha256.blockWords, Vector.getElem_ofFn]
    rw [getD_chunk _ _ _ (by omega), getD_chunk _ _ _ (by omega), getD_chunk _ _ _ (by omega),
      getD_chunk _ _ _ (by omega), show off + j * 4 = off + 4 * j by omega, Nat.add_assoc,
      Nat.add_assoc, Nat.add_assoc])
  unfold SvmSyscalls.sha256Compress
  rw [rounds_eq st _ (fun t => (scheduleList m).getD t 0) (fun j hj => hx j (by omega)) 64 0
    _ _ _ _ _ _ _ _ rfl rfl]
  rfl

theorem feedBlocks_eq (b : ByteArray) (w : SvmSyscalls.Sha256Words) (o : Nat) : ∀ k,
    toV (sha256FeedBlocks w b o k) = (List.range' 0 k).foldl (fun h i =>
      sha256Compress h (Dsig.Sha256.blockWords (((bytes b).drop (o + 64 * i)).take 64))) (toV w)
  | 0 => rfl
  | k + 1 => by
    rw [feedBlocks_add b k 1, List.range'_concat, List.foldl_append, ← feedBlocks_eq b w o k,
      List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul]
    exact compress_eq _ _ _

theorem toV_init : toV SvmSyscalls.sha256Init.words = shaH0 := rfl

/-- trjitt's blocks of a whole number of blocks, from the initial state, are the specification's
iteration. -/
theorem feedBlocks_iter (b : ByteArray) (hb : b.size % 64 = 0) :
    toV (sha256FeedBlocks SvmSyscalls.sha256Init.words b 0 (b.size / 64)) =
      Dsig.Sha256.sha256Iter shaH0 (bytes b) := by
  rw [feedBlocks_eq, iter_eq b hb, toV_init]
  simp only [Nat.zero_add]

/-! ## Padding and the digest -/

theorem byte_shr (w : UInt32) (s : UInt32) (k : Nat) (hs : s.toNat = 8 * k) (hk : k < 4) :
    (w >>> s).toUInt8 = UInt8.ofNat (w.toNat / 256 ^ k % 256) := by
  apply UInt8.toNat_inj.1
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hs, Nat.mod_eq_of_lt (show 8 * k < 32 by omega),
    Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat', Nat.pow_mul, Nat.mod_mod]

theorem byte_low (w : UInt32) : w.toUInt8 = UInt8.ofNat (w.toNat / 256 ^ 0 % 256) := by
  apply UInt8.toNat_inj.1
  rw [UInt32.toNat_toUInt8, UInt8.toNat_ofNat', Nat.pow_zero, Nat.div_one, Nat.mod_mod]

theorem pushU32BE_bytes (dst : ByteArray) (w : UInt32) :
    bytes (pushU32BE dst w) = bytes dst ++ Dsig.Sha256.beBytes 4 w.toNat := by
  show bytes ((((dst.push (w >>> 24).toUInt8).push (w >>> 16).toUInt8).push (w >>> 8).toUInt8).push
    w.toUInt8) = _
  rw [byte_shr w 24 3 rfl (by decide), byte_shr w 16 2 rfl (by decide), byte_shr w 8 1 rfl (by decide),
    byte_low w]
  simp only [bytes, ByteArray.data_push, Array.toList_push, Dsig.Sha256.beBytes, List.append_assoc,
    List.cons_append, List.nil_append]

theorem pushZeroBytes_bytes : ∀ (n : Nat) (dst : ByteArray),
    bytes (pushZeroBytes dst n) = bytes dst ++ List.replicate n 0
  | 0, dst => by show bytes dst = _; simp
  | n + 1, dst => by
    show bytes (pushZeroBytes (dst.push 0) n) = _
    rw [pushZeroBytes_bytes n]
    simp [bytes, ByteArray.data_push, Array.toList_push, List.replicate_succ]

/-- The digest of a chaining state, as trjitt writes it. -/
theorem digest_eq (w : SvmSyscalls.Sha256Words) :
    bytes (pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE
      (ByteArray.emptyWithCapacity 32) w.h0) w.h1) w.h2) w.h3) w.h4) w.h5) w.h6) w.h7) =
      Dsig.Sha256.digestBytes (toV w) := by
  simp only [pushU32BE_bytes, Dsig.Sha256.digestBytes, show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
    List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]
  rfl

theorem bytes_append (a b : ByteArray) : bytes (a ++ b) = bytes a ++ bytes b := by
  simp only [bytes, ByteArray.data_append, Array.toList_append]

/-- `beBytes k n` reads `n` modulo any multiple of `256 ^ k`. -/
theorem beBytes_mod (k n M : Nat) (hM : 256 ^ k ∣ M) :
    Dsig.Sha256.beBytes k (n % M) = Dsig.Sha256.beBytes k n := by
  rw [beBytes_eq, beBytes_eq]
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [List.mem_range] at hp
  obtain ⟨c, rfl⟩ := hM
  have e : 256 ^ k * c = 256 ^ p * (256 * (256 ^ (k - (p + 1)) * c)) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add,
      show p + 1 + (k - (p + 1)) = k by omega]
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

theorem beBytes_add (n : Nat) : ∀ (j k : Nat),
    Dsig.Sha256.beBytes (j + k) n = Dsig.Sha256.beBytes j (n / 256 ^ k) ++ Dsig.Sha256.beBytes k n
  | 0, k => by rw [Nat.zero_add]; rfl
  | j + 1, k => by
    rw [show j + 1 + k = (j + k) + 1 by omega, Dsig.Sha256.beBytes, Dsig.Sha256.beBytes, beBytes_add n j k,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm k j]
    rfl

/-- The eight bytes of trjitt's bit length: big-endian `8 |m|` modulo `2 ^ 64`. -/
theorem bitLen_bytes (size : Nat) :
    Dsig.Sha256.beBytes 4 (((size.toUInt64 <<< 3) >>> 32).toUInt32.toNat) ++
        Dsig.Sha256.beBytes 4 (size.toUInt64 <<< 3).toUInt32.toNat =
      Dsig.Sha256.beBytes 8 (8 * size) := by
  have hL : (size.toUInt64 <<< 3).toNat = 8 * size % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    rw [Nat.mod_mul_mod, Nat.mul_comm]
  rw [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow, hL,
    beBytes_mod 4 _ (2 ^ 32) (Nat.dvd_refl _), beBytes_mod 4 _ (2 ^ 32) (Nat.dvd_refl _),
    show (2 : Nat) ^ 32 = 256 ^ 4 from rfl, ← beBytes_add, beBytes_mod 8 _ (2 ^ 64) (Nat.dvd_refl _)]

end Sha256Stream

open Sha256Stream in
/-- **trjitt's SHA-256 of a stream.** Finishing the stream of `msg` writes FIPS 180-4 SHA-256 of
`msg`. -/
theorem Streamed.final_eq {st : SvmSyscalls.Sha256State} {msg : ByteArray} (h : Streamed st msg) :
    (SvmSyscalls.sha256Final st).data.toList = Dsig.Sha256.sha256 msg.data.toList := by
  obtain ⟨hw, hb, ht⟩ := h
  have hbs : st.buf.size = msg.size % 64 := by
    rw [hb, ByteArray.size_extract]; omega
  have hlen : ∀ b : ByteArray, (Consensus.Sha256.bytes b).length = b.size := fun b => Array.length_toList
  simp only [SvmSyscalls.sha256Final]
  rw [← Consensus.Sha256.bytes, digest_eq, Dsig.Sha256.sha256]
  congr 1
  generalize hp2 : pushU32BE (pushU32BE (pushZeroBytes (st.buf.push 128) ((119 - st.buf.size % 64) % 64))
    ((st.totalLen <<< 3) >>> 32).toUInt32) (st.totalLen <<< 3).toUInt32 = p2
  have bp2 : Consensus.Sha256.bytes p2 = Consensus.Sha256.bytes st.buf ++ [0x80] ++
      List.replicate ((119 - msg.size % 64) % 64) 0 ++ Dsig.Sha256.beBytes 8 (8 * msg.size) := by
    rw [← hp2, pushU32BE_bytes, pushU32BE_bytes, pushZeroBytes_bytes, ht, List.append_assoc (_ ++ _) (Dsig.Sha256.beBytes 4 _) (Dsig.Sha256.beBytes 4 _),
      bitLen_bytes, hbs, Nat.mod_mod]
    simp [Consensus.Sha256.bytes, ByteArray.data_push, Array.toList_push]
  have sp2 : p2.size = msg.size % 64 + 1 + (119 - msg.size % 64) % 64 + 8 := by
    rw [← hlen p2, bp2]
    simp only [List.length_append, List.length_singleton, List.length_replicate,
      Consensus.Sha256.beBytes_length, hlen, hbs]
  generalize hq : msg.size / 64 = q at hw hb
  have hq64 : 64 * q ≤ msg.size := by omega
  generalize hPB : msg.extract 0 (64 * q) ++ p2 = PB
  have sPB : PB.size = 64 * q + p2.size := by
    rw [← hPB, ByteArray.size_append, ByteArray.size_extract]; omega
  have bPB : Consensus.Sha256.bytes PB = Dsig.Sha256.sha256Pad (Consensus.Sha256.bytes msg) := by
    have e : msg.extract 0 (64 * q) ++ st.buf = msg := by
      rw [hb, ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right hq64,
        ByteArray.extract_zero_size]
    rw [← hPB, Dsig.Sha256.sha256Pad, hlen, bytes_append, bp2, show Consensus.Sha256.bytes msg =
      Consensus.Sha256.bytes (msg.extract 0 (64 * q)) ++ Consensus.Sha256.bytes st.buf by rw [← bytes_append, e]]
    simp only [List.append_assoc]
  rw [← bPB, ← feedBlocks_iter PB (by omega), show PB.size / 64 = q + p2.size / 64 by omega,
    feedBlocks_add, hw]
  rw [feedBlocks_congr (b := PB) (b' := msg) q _ 0 0 fun j hj => by
    simp only [← hPB, Nat.zero_add]
    rw [get!_append_left _ _ _ (by rw [ByteArray.size_extract]; omega),
      get!_extract _ _ _ _ (by omega) hq64, Nat.zero_add]]
  congr 1
  exact feedBlocks_congr _ _ _ _ fun j hj => by
    simp only [← hPB, Nat.zero_add]
    rw [get!_append_right _ _ _ (by rw [ByteArray.size_extract]; omega)
      (by rw [ByteArray.size_extract]; omega), ByteArray.size_extract]
    congr 1; omega

/-- **trjitt's SHA-256 is FIPS 180-4's.** The hash trjitt's `sol_sha256` computes, of every byte
string, is `Dsig.Sha256.sha256`. -/
theorem trjitt_sha256_eq (msg : ByteArray) :
    (Trjitt.SvmSyscalls.sha256 msg).data.toList = Dsig.Sha256.sha256 msg.data.toList := by
  have h := Streamed.init.update msg 0 msg.size (by omega)
  rw [Nat.zero_add, ByteArray.extract_zero_size, ByteArray.empty_append] at h
  rw [← sha256_stream h]
  exact h.final_eq

#assert_std_axioms Sha256Stream.compress_eq Streamed.final_eq trjitt_sha256_eq sha256_stream

end SolanaLift
