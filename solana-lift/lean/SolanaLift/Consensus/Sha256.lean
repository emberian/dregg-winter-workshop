import Svm.Spec.Crypto.Sha256
import Dsig.Emit.Sha256Bytes

/-!
# The consensus circuits' SHA-256 is the runtime specification's

The bank-hash circuits are proved against `Dsig.Sha256.sha256` (`PanZk.Passkey.sha256`), a
specification over `List UInt8` with the compression `Dsig.Emit.RealCrypto.sha256Compress` written
as a recursion over rounds. The runtime model `Svm` hashes with `Svm.Crypto.Sha256.hash`, an
imperative program over `ByteArray` and `Array UInt32` (`Svm.Crypto.Sha2.compress`). This file
proves them one function: the message schedule (`sched_eq`), the 64 rounds (`rounds_eq`), the
compression (`compress_eq`), and the whole hash (`hash_eq`).
-/

namespace SolanaLift.Consensus.Sha256

open Dsig.Emit.RealCrypto (sha256Compress shaH0 scheduleList schedPrefix roundState roundStep shaK
  smallSigma0 smallSigma1 bigSigma0 bigSigma1 chF majF)
open Svm.Crypto.Sha2 (Word)

set_option autoImplicit false

/-- The bytes of a `ByteArray` as the list the circuits' specification hashes. -/
abbrev bytes (b : ByteArray) : List UInt8 := b.data.toList

abbrev P : Svm.Crypto.Sha2.Params UInt32 := Svm.Crypto.Sha256.params

theorem sig0_eq (x : UInt32) : Svm.Crypto.Sha2.sig x P.sig0 = smallSigma0 x := rfl
theorem sig1_eq (x : UInt32) : Svm.Crypto.Sha2.sig x P.sig1 = smallSigma1 x := rfl
theorem Sig0_eq (x : UInt32) : Svm.Crypto.Sha2.Sig x P.Sig0 = bigSigma0 x := rfl
theorem Sig1_eq (x : UInt32) : Svm.Crypto.Sha2.Sig x P.Sig1 = bigSigma1 x := rfl

theorem k_eq : ∀ i : Fin 64, P.k[i.val]! = UInt32.ofNat (shaK.getD i.val 0) := by decide

/-! ## The message schedule -/

theorem schedPrefix_length (m : Vector UInt32 16) (n : Nat) : (schedPrefix m n).length = 16 + n := by
  induction n with
  | zero => simp [schedPrefix]
  | succ n ih => simp [schedPrefix, ih]; omega

theorem schedPrefix_getD (m : Vector UInt32 16) (n j : Nat) (h : j < 16 + n) :
    (schedPrefix m (n + 1)).getD j 0 = (schedPrefix m n).getD j 0 := by
  rw [schedPrefix, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [schedPrefix_length]; exact h)]

theorem schedPrefix_mono (m : Vector UInt32 16) (n : Nat) :
    ∀ k j, j < 16 + n → (schedPrefix m (n + k)).getD j 0 = (schedPrefix m n).getD j 0
  | 0, _, _ => rfl
  | k + 1, j, h => by
    rw [← Nat.add_assoc, schedPrefix_getD m (n + k) j (by omega), schedPrefix_mono m n k j h]

/-- Word `n + 16` of the schedule, from the four words before it that FIPS 180-4 names. -/
theorem schedule_next (m : Vector UInt32 16) (n : Nat) (h : n < 48) :
    (scheduleList m).getD (n + 16) 0 =
      (scheduleList m).getD n 0 + smallSigma0 ((scheduleList m).getD (n + 1) 0) +
        (scheduleList m).getD (n + 9) 0 + smallSigma1 ((scheduleList m).getD (n + 14) 0) := by
  have s (j : Nat) (hj : j < 16 + n) : (scheduleList m).getD j 0 = (schedPrefix m n).getD j 0 := by
    rw [scheduleList, show 48 = n + (48 - n) by omega, schedPrefix_mono m n _ j hj]
  have top : (scheduleList m).getD (n + 16) 0 = (schedPrefix m (n + 1)).getD (n + 16) 0 := by
    rw [scheduleList, show 48 = n + 1 + (48 - (n + 1)) by omega, schedPrefix_mono m (n + 1) _ _ (by omega)]
  rw [top, s n (by omega), s (n + 1) (by omega), s (n + 9) (by omega), s (n + 14) (by omega), schedPrefix,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [schedPrefix_length]; omega),
    schedPrefix_length, show n + 16 - (16 + n) = 0 by omega]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  ac_rfl

theorem schedule_low (m : Vector UInt32 16) (j : Nat) (h : j < 16) : (scheduleList m).getD j 0 = m[j] := by
  rw [scheduleList, show 48 = 0 + 48 from rfl, schedPrefix_mono m 0 48 j (by omega)]
  simp [schedPrefix, h]

/-- Svm's schedule loop over words `16 .. 16 + n - 1`. -/
def schedLoop (w : Array UInt32) (n : Nat) : Array UInt32 :=
  (List.range' 16 n).foldl (fun w i =>
    w.set! i (w[i - 16]! + Svm.Crypto.Sha2.sig w[i - 15]! P.sig0 + w[i - 7]! +
      Svm.Crypto.Sha2.sig w[i - 2]! P.sig1)) w

theorem schedLoop_size (w : Array UInt32) (n : Nat) : (schedLoop w n).size = w.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [schedLoop, List.range'_concat, List.foldl_append, ← schedLoop]; simp [ih]

/-- **The schedule.** Svm's loop over an array whose first 16 words are the block's leaves word
`j` of `scheduleList` at index `j`, for every `j < 64`. -/
theorem sched_eq (m : Vector UInt32 16) (w : Array UInt32) (hs : w.size = 64)
    (hw : ∀ j, j < 16 → w[j]! = m[j]!) : ∀ n, n ≤ 48 → ∀ j, j < 16 + n →
      (schedLoop w n)[j]! = (scheduleList m).getD j 0
  | 0, _, j, hj => by
    rw [schedLoop, List.range'_zero, List.foldl_nil, hw j (by omega), schedule_low m j (by omega)]
    simp [show j < 16 by omega]
  | n + 1, hn, j, hj => by
    have ih := sched_eq m w hs hw n (by omega)
    have sz : (schedLoop w n).size = 64 := by rw [schedLoop_size, hs]
    rw [schedLoop, List.range'_concat, List.foldl_append, ← schedLoop, List.foldl_cons, List.foldl_nil,
      Nat.one_mul, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds]
    by_cases e : 16 + n = j
    · subst e
      rw [ite_eq_left rfl, ite_eq_left (by omega), Option.getD_some, sig0_eq, sig1_eq,
        show 16 + n - 16 = n by omega, show 16 + n - 15 = n + 1 by omega, show 16 + n - 7 = n + 9 by omega,
        show 16 + n - 2 = n + 14 by omega, ih n (by omega), ih (n + 1) (by omega),
        ih (n + 9) (by omega), ih (n + 14) (by omega), Nat.add_comm 16 n,
        schedule_next m n (by omega)]
    · rw [ite_eq_right e, ← Array.getD_eq_getD_getElem?, ← Array.getElem!_eq_getD]
      exact ih j (by omega)

/-! ## The rounds -/

abbrev T8 := UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32

def toT (v : Vector UInt32 8) : T8 := (v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7])

def ofT (s : T8) : Vector UInt32 8 :=
  #v[s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2]

theorem ofT_toT (v : Vector UInt32 8) : ofT (toT v) = v := by
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | n + 8, h => exact absurd h (by omega)

theorem roundState_congr (hin : Vector UInt32 8) (ws ws' : Nat → UInt32) :
    ∀ t, (∀ j, j < t → ws j = ws' j) → roundState hin ws t = roundState hin ws' t
  | 0, _ => rfl
  | t + 1, h => by
    simp only [roundState]
    rw [roundState_congr hin ws ws' t (fun j hj => h j (by omega)), h t (by omega)]

/-- Any round loop over a tuple state whose round is `roundStep` with the schedule `ws`. -/
theorem foldl_rounds (F : T8 → Nat → T8) (ws : Nat → UInt32)
    (hF : ∀ s i, i < 64 → F s i = toT (roundStep (ofT s) (UInt32.ofNat (shaK.getD i 0)) (ws i))) (s0 : T8) :
    ∀ t, t ≤ 64 → (List.range' 0 t).foldl F s0 = toT (roundState (ofT s0) ws t)
  | 0, _ => by
    simp only [List.range'_zero, List.foldl_nil, roundState]
    rcases s0 with ⟨_, _, _, _, _, _, _, _⟩
    rfl
  | t + 1, ht => by
    rw [List.range'_concat, List.foldl_append, foldl_rounds F ws hF s0 t (by omega), List.foldl_cons,
      List.foldl_nil, hF _ _ (by omega), ofT_toT, Nat.zero_add, Nat.one_mul]
    rfl

/-! ## The block's words -/

theorem shl8_or (v : UInt32) (x : Nat) (hx : x < 256) :
    ((v <<< 8) ||| UInt32.ofNat x).toNat = (v.toNat * 256 + x) % 2 ^ 32 := by
  have hv := v.toNat_lt
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : x < 2 ^ 32),
    show (8 : UInt32).toNat % 32 = 8 from rfl, show v.toNat <<< 8 % 2 ^ 32 = (v.toNat % 2 ^ 24) <<< 8 by
      simp only [Nat.shiftLeft_eq]; omega,
    ← Nat.shiftLeft_add_eq_or_of_lt (show x < 2 ^ 8 by omega)]
  simp only [Nat.shiftLeft_eq]
  omega

theorem loadBE_eq (b : ByteArray) (p : Nat) :
    (Svm.Crypto.Sha2.loadBE b p : UInt32) =
      Dsig.Sha256.word32 (b.get! p) (b.get! (p + 1)) (b.get! (p + 2)) (b.get! (p + 3)) := by
  simp only [Svm.Crypto.Sha2.loadBE, Std.Legacy.Range.forIn_eq_forIn_range', Id.run]
  simp only [show Word.bytes UInt32 = 4 from rfl, Std.Legacy.Range.size]
  simp only [List.range', List.forIn_cons, List.forIn_nil]
  apply UInt32.toNat_inj.1
  simp only [Dsig.Sha256.word32, Word.ofNat, Pure.pure, Bind.bind]
  have h0 := (b.get! p).toNat_lt
  have h1 := (b.get! (p + 1)).toNat_lt
  have h2 := (b.get! (p + 2)).toNat_lt
  have h3 := (b.get! (p + 3)).toNat_lt
  rw [show (UInt32.ofNat 8 : UInt32) = 8 from rfl, shl8_or _ _ h3, shl8_or _ _ h2, shl8_or _ _ h1,
    Nat.add_zero, shl8_or _ _ h0, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
  have z : (UInt32.ofNat 0).toNat = 0 := rfl
  omega

/-! ## The compression -/

/-- Svm's first loop: the block's sixteen words into a zero array of 64. -/
def loadLoop (b : ByteArray) (off : Nat) : Array UInt32 :=
  (List.range' 0 16).foldl (fun b_2 a => b_2.set! a (Svm.Crypto.Sha2.loadBE b (off + Word.bytes UInt32 * a)))
    (Array.replicate 64 (Word.ofNat 0))

theorem foldl_set (g : Nat → UInt32) (w0 : Array UInt32) :
    ∀ n, n ≤ w0.size → ((List.range' 0 n).foldl (fun w i => w.set! i (g i)) w0).size = w0.size ∧
      ∀ j, ((List.range' 0 n).foldl (fun w i => w.set! i (g i)) w0)[j]! = if j < n then g j else w0[j]!
  | 0, _ => ⟨rfl, fun j => by simp⟩
  | n + 1, hn => by
    obtain ⟨sz, get⟩ := foldl_set g w0 n (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul]
    refine ⟨by simpa using sz, fun j => ?_⟩
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds]
    by_cases e : n = j
    · subst e; rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right e, ← Array.getD_eq_getD_getElem?, ← Array.getElem!_eq_getD, get j]
      by_cases hj : j < n
      · rw [ite_eq_left hj, ite_eq_left (by omega)]
      · rw [ite_eq_right hj, ite_eq_right (by omega)]

theorem getD_chunk (b : ByteArray) (off q : Nat) (hq : q < 64) :
    (((bytes b).drop off).take 64).getD q 0 = b.get! (off + q) := by
  have sz : b.size = b.data.size := rfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hq, List.getElem?_drop, bytes,
    Array.getElem?_toList, ByteArray.get!, getElem!_def]
  rfl

theorem loadLoop_eq (b : ByteArray) (off : Nat) :
    (loadLoop b off).size = 64 ∧ ∀ j, j < 16 →
      (loadLoop b off)[j]! = (Dsig.Sha256.blockWords (((bytes b).drop off).take 64))[j]! := by
  obtain ⟨sz, get⟩ := foldl_set (fun a => Svm.Crypto.Sha2.loadBE b (off + Word.bytes UInt32 * a))
    (Array.replicate 64 (Word.ofNat 0)) 16 (by simp)
  refine ⟨by rw [loadLoop, sz]; simp, fun j hj => ?_⟩
  rw [loadLoop, get j, ite_eq_left hj, loadBE_eq]
  simp only [Dsig.Sha256.blockWords, getElem!_def, Vector.getElem?_ofFn, hj, ↓reduceDIte]
  rw [getD_chunk b off _ (by omega), getD_chunk b off _ (by omega), getD_chunk b off _ (by omega),
    getD_chunk b off _ (by omega)]
  simp only [show Word.bytes UInt32 = 4 from rfl, Nat.add_assoc]

theorem ofT_hin (hin : Vector UInt32 8) :
    ofT (hin.toArray[0]!, hin.toArray[1]!, hin.toArray[2]!, hin.toArray[3]!, hin.toArray[4]!, hin.toArray[5]!,
      hin.toArray[6]!, hin.toArray[7]!) = hin := by
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [ofT]
  | n + 8, h => exact absurd h (by omega)

/-- **One compression.** The 64 bytes of `b` at `off` (zero past its end), compressed into
`hin` by `Svm`, are `sha256Compress` of their sixteen big-endian words. -/
theorem compress_eq (hin : Vector UInt32 8) (b : ByteArray) (off : Nat) :
    Svm.Crypto.Sha2.compress P hin.toArray b off =
      (sha256Compress hin (Dsig.Sha256.blockWords (((bytes b).drop off).take 64))).toArray := by
  simp only [Svm.Crypto.Sha2.compress, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    show P.k.size = 64 from rfl, List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure,
    bind_pure_comp, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, show (64 - 16 : Nat) = 48 from rfl]
  rw [← loadLoop, ← schedLoop]
  obtain ⟨lsz, lget⟩ := loadLoop_eq b off
  generalize hm : Dsig.Sha256.blockWords (((bytes b).drop off).take 64) = m at lget
  have sched := sched_eq m (loadLoop b off) lsz lget 48 (Nat.le_refl _)
  generalize schedLoop (loadLoop b off) 48 = W at sched
  rw [foldl_rounds _ (fun t => W[t]!) ?step _ 64 (Nat.le_refl _), ofT_hin,
    roundState_congr hin _ (fun t => (scheduleList m).getD t 0) 64 (fun j hj => sched j (by omega))]
  case step =>
    intro s i hi
    rcases s with ⟨a, b, c, d, e, f, g, hh⟩
    simp only [toT, ofT, roundStep, Sig0_eq, Sig1_eq, k_eq ⟨i, hi⟩, chF, majF]
    rfl
  have e (k : Nat) (hk : k < 8) : hin.toArray[k]! = hin[k] := by simp [hk]
  simp only [sha256Compress, toT, e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide),
    e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide), Vector.toArray_ofFn]
  apply Array.ext
  · rw [Array.size_ofFn]; rfl
  · intro i h1 h2
    have h1 : i < 8 := h1
    rw [Array.getElem_ofFn]
    match i, h1 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | n + 8, h => exact absurd h (by omega)

/-! ## Padding -/

theorem get!_data (b : ByteArray) (p : Nat) : b.get! p = ((bytes b)[p]?).getD 0 := by
  rw [ByteArray.get!, getElem!_def, bytes, Array.getElem?_toList]
  cases b.data[p]? <;> rfl

theorem storeLE_get (v : Nat) : ∀ (n off : Nat) (b : ByteArray) (p : Nat),
    (Svm.storeLE b off v n).get! p =
      if off ≤ p ∧ p < off + n ∧ p < b.size then UInt8.ofNat (v / 256 ^ (p - off) % 256) else b.get! p
  | 0, off, b, p => by
    rw [Svm.storeLE, ite_eq_right (fun h => by omega)]
  | n + 1, off, b, p => by
    rw [Svm.storeLE, storeLE_get (v / 256) n (off + 1), ByteArray.size_set!]
    have set (q : Nat) : (b.set! off (UInt8.ofNat (v % 256))).get! q =
        if q = off ∧ off < b.size then UInt8.ofNat (v % 256) else b.get! q := by
      have sz : b.size = b.data.toList.length := Array.length_toList.symm
      rw [get!_data, get!_data, bytes, bytes, ByteArray.set!, Array.toList_set!, List.getElem?_set]
      by_cases e : off = q
      · subst e
        by_cases s : off < b.size
        · rw [ite_eq_left rfl, ite_eq_left (show off < b.data.toList.length by omega), ite_eq_left ⟨rfl, s⟩]
          rfl
        · rw [ite_eq_left rfl, ite_eq_right (show ¬ off < b.data.toList.length by omega),
            ite_eq_right (fun h => s h.2), List.getElem?_eq_none (by omega)]
      · rw [ite_eq_right e, ite_eq_right (fun h => e h.1.symm)]
    rw [set]
    by_cases e : p = off
    · subst e
      by_cases s : p < b.size
      · rw [ite_eq_right (fun h => by omega), ite_eq_left ⟨rfl, s⟩, ite_eq_left ⟨Nat.le_refl _, by omega, s⟩,
          Nat.sub_self, Nat.pow_zero, Nat.div_one]
      · rw [ite_eq_right (fun h => s h.2.2), ite_eq_right (fun h => s h.2), ite_eq_right (fun h => s h.2.2)]
    · by_cases lo : off + 1 ≤ p ∧ p < off + 1 + n ∧ p < b.size
      · rw [ite_eq_left lo, ite_eq_left ⟨by omega, by omega, lo.2.2⟩, Nat.div_div_eq_div_mul,
          ← Nat.pow_succ', show (p - (off + 1)).succ = p - off by omega]
      · rw [ite_eq_right lo, ite_eq_right (fun h => e h.1)]
        by_cases r : off ≤ p ∧ p < off + (n + 1) ∧ p < b.size
        · exact absurd ⟨by omega, by omega, r.2.2⟩ lo
        · rw [ite_eq_right r]

theorem bytes_ext (a : ByteArray) (l : List UInt8) (hs : a.size = l.length)
    (h : ∀ p, p < l.length → a.get! p = l[p]?.getD 0) : bytes a = l := by
  apply List.ext_getElem
  · simp [bytes, ← hs]
  · intro p h1 h2
    have := h p h2
    rw [get!_data, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
    exact this

theorem bytes_le (w v : Nat) :
    bytes (Svm.Bytes.le w v) = (List.range w).map fun p => UInt8.ofNat (v / 256 ^ p % 256) := by
  apply bytes_ext
  · rw [Svm.Bytes.le, Svm.storeLE_size, Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate]; simp
  · intro p hp
    simp only [List.length_map, List.length_range] at hp
    rw [Svm.Bytes.le, storeLE_get, ite_eq_left ⟨Nat.zero_le _, by omega, by rw [Svm.Bytes.zeros, Svm.Bytes.size_mk, Array.size_replicate]; omega⟩]
    simp [hp]

theorem beBytes_eq (n : Nat) : ∀ k,
    Dsig.Sha256.beBytes k n = ((List.range k).map fun p => UInt8.ofNat (n / 256 ^ p % 256)).reverse
  | 0 => rfl
  | k + 1 => by rw [Dsig.Sha256.beBytes, beBytes_eq n k, List.range_succ]; simp

theorem beBytes_length : ∀ k n, (Dsig.Sha256.beBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by rw [Dsig.Sha256.beBytes, List.length_cons, beBytes_length k n]

theorem bytes_be (w v : Nat) : bytes (Svm.Bytes.be w v) = Dsig.Sha256.beBytes w v := by
  rw [beBytes_eq, ← bytes_le]
  simp [Svm.Bytes.be, bytes]

theorem bytes_pad (msg : ByteArray) :
    bytes (Svm.Crypto.Sha2.pad (Word.bytes UInt32) msg) = Dsig.Sha256.sha256Pad (bytes msg) := by
  simp only [Svm.Crypto.Sha2.pad, Dsig.Sha256.sha256Pad, show Word.bytes UInt32 = 4 from rfl]
  simp only [bytes, ByteArray.data_append, ByteArray.data_push, Array.toList_append, Array.toList_push]
  rw [show (Svm.Bytes.be (2 * 4) (msg.size * 8)).data.toList = bytes (Svm.Bytes.be 8 (msg.size * 8)) from rfl,
    bytes_be, show msg.size = (bytes msg).length by simp [bytes], Nat.mul_comm (bytes msg).length 8]
  simp [Svm.Bytes.zeros]

/-! ## The blocks and the digest -/

theorem blocks64_eq : ∀ (n : Nat) (bs : List UInt8), bs.length = 64 * n →
    Dsig.Sha256.blocks64 bs = (List.range n).map fun i => (bs.drop (64 * i)).take 64
  | 0, bs, h => by
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [Dsig.Sha256.blocks64]; rfl
  | n + 1, bs, h => by
    rw [Dsig.Sha256.blocks64]
    by_cases short : bs.length ≤ 64
    · have n0 : n = 0 := by omega
      subst n0
      have ne : bs ≠ [] := fun e => by rw [e] at h; simp at h
      simp [short, ne, List.take_of_length_le short]
    · rw [dite_eq_right short, blocks64_eq n (bs.drop 64) (by simp; omega), List.range_succ_eq_map]
      simp [List.drop_drop, Nat.mul_succ, Nat.add_comm]

theorem blockLoop_eq (b : ByteArray) : ∀ t,
    (List.range' 0 t).foldl (fun st a => Svm.Crypto.Sha2.compress P st b (16 * 4 * a)) P.h0 =
      ((List.range' 0 t).foldl (fun h i =>
        sha256Compress h (Dsig.Sha256.blockWords (((bytes b).drop (64 * i)).take 64))) shaH0).toArray
  | 0 => rfl
  | t + 1 => by
    rw [List.range'_concat, List.foldl_append, List.foldl_append, blockLoop_eq b t,
      List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul,
      show 16 * 4 * t = 64 * t by omega, compress_eq _ b _]

theorem iter_eq (b : ByteArray) (hb : b.size % 64 = 0) :
    Dsig.Sha256.sha256Iter shaH0 (bytes b) =
      (List.range' 0 (b.size / 64)).foldl (fun h i =>
        sha256Compress h (Dsig.Sha256.blockWords (((bytes b).drop (64 * i)).take 64))) shaH0 := by
  have len : (bytes b).length = b.size := by simp [bytes]
  rw [Dsig.Sha256.sha256Iter, blocks64_eq (b.size / 64) (bytes b) (by omega), List.foldl_map,
    List.range_eq_range']

theorem ofNat_shift (x : UInt32) (k : Nat) :
    UInt8.ofNat (x.toNat >>> (8 * k)) = UInt8.ofNat (x.toNat / 256 ^ k % 256) := by
  apply UInt8.toNat_inj.1
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.pow_mul, Nat.mod_mod]

theorem out_eq (h : Vector UInt32 8) :
    bytes (Id.run (forIn h.toArray ByteArray.empty (fun x (s : ByteArray) => (ForInStep.yield <$>
        (pure ((List.range' 0 4).foldl (fun b a => b.push (UInt8.ofNat (Word.toNat x >>> (8 * (4 - 1 - a))))) s) :
          Id ByteArray))))) = Dsig.Sha256.digestBytes h := by
  rw [← Array.forIn_toList]
  simp only [map_pure, List.forIn_pure_yield_eq_foldl, Id.run_pure]
  have hl : h.toArray.toList = [h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]] := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [Array.length_toList, Vector.size_toArray] at h1
      match i, h1 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
      | n + 8, h => exact absurd h (by omega)
  rw [hl]
  simp only [List.foldl_cons, List.foldl_nil, List.range', bytes, ByteArray.data_push, Array.toList_push,
    Dsig.Sha256.digestBytes, show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.flatMap_cons,
    List.flatMap_nil, Dsig.Sha256.beBytes, Word.toNat]
  simp only [show (8 : Nat) * (4 - 1 - 0) = 8 * 3 from rfl, show (8 : Nat) * (4 - 1 - (0 + 1)) = 8 * 2 from rfl,
    show (8 : Nat) * (4 - 1 - (0 + 1 + 1)) = 8 * 1 from rfl, show (8 : Nat) * (4 - 1 - (0 + 1 + 1 + 1)) = 8 * 0 from rfl,
    ofNat_shift]
  simp only [show ByteArray.empty.data.toList = [] from rfl, List.nil_append, List.cons_append,
    Fin.getElem_fin]
  rfl

/-- **SHA-256.** `Svm`'s hash of every byte string is the circuits' specification's. -/
theorem hash_eq (msg : ByteArray) : bytes (Svm.Crypto.Sha256.hash msg) = Dsig.Sha256.sha256 (bytes msg) := by
  have pad := bytes_pad msg
  have psz : (Svm.Crypto.Sha2.pad 4 msg).size % 64 = 0 := by
    have : (Svm.Crypto.Sha2.pad 4 msg).size = (Dsig.Sha256.sha256Pad (bytes msg)).length := by
      rw [← show Word.bytes UInt32 = 4 from rfl, ← pad]; simp [bytes]
    rw [this, Dsig.Sha256.sha256Pad]
    simp only [List.length_append, List.length_replicate, List.length_singleton, beBytes_length]
    omega
  simp only [Svm.Crypto.Sha256.hash, Svm.Crypto.Sha2.hash, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure, bind_pure_comp,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, show Word.bytes UInt32 = 4 from rfl]
  rw [show (16 * 4 : Nat) = 64 from rfl, blockLoop_eq _ _, ← iter_eq _ psz,
    show Svm.Crypto.Sha2.pad 4 msg = Svm.Crypto.Sha2.pad (Word.bytes UInt32) msg from rfl, pad, out_eq]
  rfl

end SolanaLift.Consensus.Sha256
