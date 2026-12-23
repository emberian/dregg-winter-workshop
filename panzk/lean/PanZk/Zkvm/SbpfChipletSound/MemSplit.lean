-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.Mem

/-!
# `PanZk.Zkvm.SbpfChipletSound.MemSplit`: `R_13` loads and stores across aligned words

An access of `w` bytes at any address takes the aligned word its first byte lies in and, where it
reaches it, the next one. `SplitSpec` is what a lane that does not trap has read, checked and
written (`split_lane`). `split_sem`: on a byte memory that spells the words the records held before,
that is the word machine's `load` or `store`. `split_exec`: at a load or a store, from inputs that
stand for `s`, the lane performs `SbpfWordSem.exec`.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec
open PanZk.Zkvm.SbpfWordSem (MemWidth Word Bytes readLE writeLE alignW bitOff byteMask window splice turn wordAt windowAt
  putWord getLsbD_readLE getLsbD_byteMask getLsbD_putWord and7_toNat alignW_add alignW_toNat)

set_option autoImplicit false

/-! ## The words of an access that may cross -/

/-- The difference a store of the low `t` bytes of `v` makes, turned to the bytes' places in the
two words: `c` is the window that was there. -/
def splitDiff (old0 old1 v a t : Word) : Word :=
  ((window old0 old1 a ^^^ v) &&& byteMask t).rotateLeft (bitOff a)

/-- The first word after a store. -/
def splitLo (old0 old1 v a t : Word) : Word :=
  old0 ^^^ ((BitVec.allOnes 64 <<< bitOff a) &&& splitDiff old0 old1 v a t)

/-- The second word after a store. -/
def splitHi (old0 old1 v a t : Word) : Word :=
  (old1 ^^^ splitDiff old0 old1 v a t) ^^^ ((BitVec.allOnes 64 <<< bitOff a) &&& splitDiff old0 old1 v a t)

theorem getLsbD_window (lo hi a : Word) {i : Nat} (hi' : i < 64) :
    (window lo hi a).getLsbD i =
      if bitOff a + i < 64 then lo.getLsbD (bitOff a + i) else hi.getLsbD (bitOff a + i - 64) := by
  have hb : bitOff a < 64 := by unfold bitOff; rw [and7_toNat]; omega
  simp only [window, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi', decide_true,
    Bool.true_and]
  by_cases h : bitOff a + i < 64
  · simp only [h, show i < 64 - bitOff a by omega, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
      ↓reduceIte]
  · simp only [h, show ¬ i < 64 - bitOff a by omega, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte,
      BitVec.getLsbD_of_ge lo (bitOff a + i) (by omega), Bool.false_or,
      show i - (64 - bitOff a) = bitOff a + i - 64 by omega]

theorem getLsbD_splitDiff (old0 old1 v a : Word) {t : Word} (ht : t.toNat ≤ 8) {i : Nat} (hi : i < 64) :
    (splitDiff old0 old1 v a t).getLsbD i =
      if bitOff a ≤ i then decide (i < bitOff a + 8 * t.toNat) && (old0.getLsbD i ^^ v.getLsbD (i - bitOff a))
      else decide (i + 64 < bitOff a + 8 * t.toNat) && (old1.getLsbD i ^^ v.getLsbD (i + 64 - bitOff a)) := by
  have hb : bitOff a < 64 := by unfold bitOff; rw [and7_toNat]; omega
  rw [splitDiff, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hb]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, getLsbD_byteMask ht]
  by_cases h : bitOff a ≤ i
  · rw [getLsbD_window _ _ _ (show i - bitOff a < 64 by omega)]
    simp only [h, hi, show ¬ i < bitOff a by omega, show bitOff a + (i - bitOff a) = i by omega, ↓reduceIte,
      decide_true, Bool.true_and, show (i - bitOff a < 8 * t.toNat) = (i < bitOff a + 8 * t.toNat) by
        apply propext; omega]
    rw [Bool.and_comm]
  · rw [getLsbD_window _ _ _ (show 64 - bitOff a + i < 64 by omega)]
    simp only [h, show i < bitOff a by omega, show bitOff a + (i + 64 - bitOff a) = i + 64 by omega, ↓reduceIte,
      show ¬ i + 64 < 64 by omega, Nat.add_sub_cancel, show 64 - bitOff a + i = i + 64 - bitOff a by omega,
      show (i + 64 - bitOff a < 8 * t.toNat) = (i + 64 < bitOff a + 8 * t.toNat) by apply propext; omega]
    rw [Bool.and_comm]

private theorem getLsbD_high (a : Word) {i : Nat} (hi : i < 64) :
    (BitVec.allOnes 64 <<< bitOff a).getLsbD i = decide (bitOff a ≤ i) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  by_cases h : bitOff a ≤ i
  · simp [h, hi]; omega
  · simp [h, show i < bitOff a by omega]

theorem getLsbD_splitLo (old0 old1 v a : Word) {t : Word} (ht : t.toNat ≤ 8) {i : Nat} (hi : i < 64) :
    (splitLo old0 old1 v a t).getLsbD i =
      if bitOff a ≤ i ∧ i < bitOff a + 8 * t.toNat then v.getLsbD (i - bitOff a) else old0.getLsbD i := by
  simp only [splitLo, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_high a hi, getLsbD_splitDiff _ _ _ _ ht hi]
  by_cases h : bitOff a ≤ i <;> by_cases h2 : i < bitOff a + 8 * t.toNat <;> simp [h, h2]

theorem getLsbD_splitHi (old0 old1 v a : Word) {t : Word} (ht : t.toNat ≤ 8) {i : Nat} (hi : i < 64) :
    (splitHi old0 old1 v a t).getLsbD i =
      if i + 64 < bitOff a + 8 * t.toNat then v.getLsbD (i + 64 - bitOff a) else old1.getLsbD i := by
  have hb : bitOff a < 64 := by unfold bitOff; rw [and7_toNat]; omega
  have ho : bitOff a = 8 * (a &&& 7#64).toNat := rfl
  simp only [splitHi, BitVec.getLsbD_xor, BitVec.getLsbD_and, getLsbD_high a hi, getLsbD_splitDiff _ _ _ _ ht hi]
  by_cases h : bitOff a ≤ i
  · simp [h, show ¬ i + 64 < bitOff a + 8 * t.toNat by omega]
  · by_cases h2 : i + 64 < bitOff a + 8 * t.toNat <;> simp [h, h2]

/-! ## The bytes -/

/-- A load through the window: `old0` the aligned word of `a`, `old1` the next one where the access
reaches it. -/
theorem split_load (m : Bytes) (a t old0 old1 : Word) (ht : t.toNat ≤ 8)
    (h0 : readLE m (alignW a) 8 = old0)
    (h1 : 8 < (a &&& 7#64).toNat + t.toNat → readLE m (alignW a + 8#64) 8 = old1) :
    window old0 old1 a &&& byteMask t = readLE m a t.toNat := by
  have hw : window old0 old1 a &&& byteMask t = readLE m a 8 &&& byteMask t := by
    rw [← SbpfWordSem.windowAt_eq, windowAt, wordAt, h0]
    by_cases h : 8 < (a &&& 7#64).toNat + t.toNat
    · rw [h1 h]
    · exact SbpfWordSem.window_mask _ _ _ _ _ (by omega)
  rw [hw]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, getLsbD_readLE, getLsbD_readLE, getLsbD_byteMask ht]
  by_cases h : i < 8 * t.toNat
  · simp [h, hi]
  · simp [h]

/-- A store within one word. -/
theorem split_store_one (m : Bytes) (v a t old0 old1 : Word) (h : (a &&& 7#64).toNat + t.toNat ≤ 8)
    (h0 : readLE m (alignW a) 8 = old0) :
    writeLE m (alignW a) 8 (splitLo old0 old1 v a t) = writeLE m a t.toNat v := by
  rw [← SbpfWordSem.writeLE_putWord m v a t h, wordAt, h0]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_splitLo _ _ _ _ (by omega) hi, getLsbD_putWord _ _ _ _ h hi]

/-- Byte `k` of a word read from memory. -/
private theorem byte_of_word (m : Bytes) (b : Word) {k j : Nat} (hk : k < 8) (hj : j < 8) :
    (readLE m b 8).getLsbD (8 * k + j) = (m (b + BitVec.ofNat 64 k)).getLsbD j := by
  rw [getLsbD_readLE, show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega]
  simp [show 8 * k + j < 64 by omega]

/-- A store across two words. -/
theorem split_store_two (m : Bytes) (v a t old0 old1 : Word) (ht : t.toNat ≤ 8)
    (h : 8 < (a &&& 7#64).toNat + t.toNat)
    (h0 : readLE m (alignW a) 8 = old0) (h1 : readLE m (alignW a + 8#64) 8 = old1) :
    writeLE (writeLE m (alignW a) 8 (splitLo old0 old1 v a t)) (alignW a + 8#64) 8 (splitHi old0 old1 v a t) =
      writeLE m a t.toNat v := by
  funext x
  have hA := alignW_add a
  have h7 := and7_toNat a
  have hbo : bitOff a = 8 * (a &&& 7#64).toNat := rfl
  generalize hAe : alignW a = A at *
  generalize hoe : a &&& 7#64 = o at *
  have ex : x = A + BitVec.ofNat 64 (x - A).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have e1 : (x - (A + 8#64)).toNat = (2 ^ 64 - 8 + (x - A).toNat) % 2 ^ 64 := by
    rw [show x - (A + 8#64) = (x - A) - 8#64 by bv_omega, BitVec.toNat_sub]; rfl
  have e2 : (x - a).toNat = (2 ^ 64 - o.toNat + (x - A).toNat) % 2 ^ 64 := by
    rw [← hA, show x - (A + o) = (x - A) - o by bv_omega, BitVec.toNat_sub]
  have hk := (x - A).isLt
  generalize hke : (x - A).toNat = k at *
  simp only [writeLE, e1, e2, hke]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases c1 : k < 8
  · have hm : (m x).getLsbD j = old0.getLsbD (8 * k + j) := by rw [ex, ← h0, byte_of_word m A c1 hj]
    simp only [c1, show ¬ (2 ^ 64 - 8 + k) % 2 ^ 64 < 8 by omega, ↓reduceIte, BitVec.getLsbD_setWidth, hj, decide_true,
      Bool.true_and, BitVec.getLsbD_ushiftRight, getLsbD_splitLo _ _ _ _ ht (show 8 * k + j < 64 by omega)]
    by_cases c2 : o.toNat ≤ k
    · rw [show (2 ^ 64 - o.toNat + k) % 2 ^ 64 = k - o.toNat by omega]
      simp only [show k - o.toNat < t.toNat by omega, show bitOff a ≤ 8 * k + j by omega,
        show 8 * k + j < bitOff a + 8 * t.toNat by omega, and_self, ↓reduceIte, BitVec.getLsbD_setWidth, hj, decide_true,
        Bool.true_and, BitVec.getLsbD_ushiftRight, show 8 * k + j - bitOff a = 8 * (k - o.toNat) + j by omega]
    · simp only [show ¬ (2 ^ 64 - o.toNat + k) % 2 ^ 64 < t.toNat by omega, show ¬ bitOff a ≤ 8 * k + j by omega,
        false_and, ↓reduceIte, hm]
  · by_cases c3 : k < 16
    · have hm : (m x).getLsbD j = old1.getLsbD (8 * (k - 8) + j) := by
        rw [← h1, byte_of_word m _ (show k - 8 < 8 by omega) hj, BitVec.add_assoc,
          show 8#64 + BitVec.ofNat 64 (k - 8) = BitVec.ofNat 64 k by
            rw [show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega, ← ex]
      rw [show (2 ^ 64 - 8 + k) % 2 ^ 64 = k - 8 by omega, show (2 ^ 64 - o.toNat + k) % 2 ^ 64 = k - o.toNat by omega]
      simp only [show k - 8 < 8 by omega, ↓reduceIte, BitVec.getLsbD_setWidth, hj, decide_true,
        Bool.true_and, BitVec.getLsbD_ushiftRight, getLsbD_splitHi _ _ _ _ ht (show 8 * (k - 8) + j < 64 by omega)]
      by_cases c4 : k - o.toNat < t.toNat
      · simp only [c4, show 8 * (k - 8) + j + 64 < bitOff a + 8 * t.toNat by omega, ↓reduceIte, BitVec.getLsbD_setWidth, hj,
          decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight,
          show 8 * (k - 8) + j + 64 - bitOff a = 8 * (k - o.toNat) + j by omega]
      · simp only [c4, show ¬ 8 * (k - 8) + j + 64 < bitOff a + 8 * t.toNat by omega, ↓reduceIte, hm]
    · simp only [c1, show ¬ (2 ^ 64 - 8 + k) % 2 ^ 64 < 8 by omega, show ¬ (2 ^ 64 - o.toNat + k) % 2 ^ 64 < t.toNat by omega,
        ↓reduceIte]

/-- **The length check of a word cut by the end of the input.** For an access at or above the
input's base, the lane's test on the last byte is the word machine's test on the range. -/
theorem input_end (a less1 len : Word) (hl : less1.toNat < 8) (hb : SbpfWordSem.inputBase ≤ a) :
    (a - SbpfWordSem.inputBase + less1).toNat < len.toNat ↔
      SbpfWordSem.inRegion SbpfWordSem.inputBase len.toNat a (less1.toNat + 1) = true := by
  have hb' : (0x400000000#64).toNat ≤ a.toNat := hb
  have ha := a.isLt
  have e : (a - SbpfWordSem.inputBase).toNat = a.toNat - 0x400000000 := by
    unfold SbpfWordSem.inputBase
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat] at hb' ⊢
    omega
  have e2 : (a - SbpfWordSem.inputBase + less1).toNat = a.toNat - 0x400000000 + less1.toNat := by
    rw [BitVec.toNat_add, e]; omega
  simp only [SbpfWordSem.inRegion, hb, decide_true, Bool.true_and, decide_eq_true_eq, e, e2]
  omega

/-! ## The lane -/

/-- The access reaches the next aligned word. -/
def Crosses (va : BitVec 64) (w : MemWidth) : Prop := 8 < (va &&& 7#64).toNat + w.bytes

instance (va : BitVec 64) (w : MemWidth) : Decidable (Crosses va w) := by unfold Crosses; infer_instance

/-- The tag of the record at `p`: bit 0 of its address, set on a word the input's end cuts. -/
def recTag (mem : Heap) (p : BitVec 64) : BitVec 64 := (mem p).1 &&& 1#64

/-- What a lane of `R_13` that does not trap has done, for an access of width `w`. -/
def SplitSpec (mem : Heap) (x : In) (w : MemWidth) (ret : BitVec 64) (log : List (Query × Reply)) : Prop :=
  let va := memVa x
  let t := BitVec.ofNat 64 w.bytes
  let base := memRecBase mem x
  let store := x.d.getLsbD 17
  ∃ old0 old1 after0 after1 : BitVec 64,
    2 ^ 33 ≤ va.toNat ∧
    Access mem base x.opPtr (alignW va ^^^ recTag mem x.opPtr) old0 after0 ∧
    (Crosses va w → Access mem base (x.opPtr + 2#64) ((alignW va + 8#64) ^^^ recTag mem (x.opPtr + 2#64)) old1 after1) ∧
    (recTag mem x.opPtr ≠ 0#64 ∨ (Crosses va w ∧ recTag mem (x.opPtr + 2#64) ≠ 0#64) →
      (va - SbpfWordSem.inputBase + BitVec.ofNat 64 (w.bytes - 1)).toNat < (mem (sbpfCfgCell + 2#64)).2.toNat) ∧
    after0 = (if store then splitLo old0 old1 (x.opd 10) va t else old0) ∧
    (Crosses va w → after1 = if store then splitHi old0 old1 (x.opd 10) va t else old1) ∧
    StepsTo x (x.cell + 1#64) (x.units + tick)
      (fun i => if store = false ∧ i = x.idx 10 then window old0 old1 va &&& byteMask t else x.regs i)
      (x.opPtr + if Crosses va w then 4#64 else 2#64) x.frame ret log

private theorem wp_fromByte {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {ms : List (W .mask)} {a : BitVec 64} {x : W .u64} (hm : ByteBits V n ms a) (hx : x.id < n) :
    SemWP V g gVal n es (forIn (ms.zip [8, 16, 32]) x fun (p : W .mask × Nat) (s : W .u64) =>
        have h := s
        match p with
        | (m, k) => do
          let t ← shlW h (UInt8.ofNat k)
          let w ← muxW m t h
          have h : W .u64 := w
          pure (ForInStep.yield h)) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V x.id <<< bitOff a) := by
  obtain ⟨m0, m1, m2, rfl, h0, h1, h2, w0, w1, w2⟩ := hm
  have ite : ∀ (y : BitVec 64) (b : Bool) (s : Nat), (if b then y <<< s else y) = y <<< (if b then s else 0) :=
    fun y b s => by cases b <;> simp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.forIn_cons, List.forIn_nil, sem_bind_assoc, sem_pure_bind]
  refine (wp_shlW hx).step ?_
  intro r0 n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_muxW (by omega) b1 (by omega)).step ?_
  intro x1 n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_shlW b2).step ?_
  intro r1 n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_muxW (by omega) b3 (by omega)).step ?_
  intro x2 n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_shlW b4).step ?_
  intro r2 n5 e5 _ ⟨a5, b5, l5, v5⟩
  refine (wp_muxW (by omega) b5 (by omega)).step ?_
  intro x3 n6 e6 _ ⟨a6, b6, l6, v6⟩
  refine SemWP.pure fun _ _ _ => ⟨by omega, b6, by rw [l6, l5, l4, l3, l2, l1], ?_⟩
  rw [w0, maskOf_getLsbD_zero, v1, ite] at v2
  rw [w1, maskOf_getLsbD_zero, v3, ite, v2, ← BitVec.shiftLeft_add] at v4
  rw [w2, maskOf_getLsbD_zero, v5, ite, v4, ← BitVec.shiftLeft_add] at v6
  rw [v6, bitOff_bits]
  rfl

private theorem mask_compl' (p : Bool) : ~~~maskOf p = maskOf (!p) := by cases p <;> decide
private theorem mask_and' (p q : Bool) : maskOf p &&& maskOf q = maskOf (p && q) := by
  cases p <;> cases q <;> decide
private theorem and_mask' (x : BitVec 64) (p : Bool) : x &&& maskOf p = if p then x else 0#64 := by
  rw [BitVec.and_comm, mask_and]
private theorem mask_zero' {p : Bool} (h : maskOf p = 0#64) : p = false := by
  cases p
  · rfl
  · exact absurd h (by decide)

private theorem rotl_zero (r : Nat) : (0#64).rotateLeft r = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_rotateLeft]
  simp

private theorem low_eq (va : BitVec 64) : va ^^^ alignW va = va &&& 7#64 := by
  unfold alignW
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases va.getLsbD i <;> cases (7#64).getLsbD i <;> rfl

private theorem two_eq (va : BitVec 64) (w : MemWidth) :
    ((va ^^^ alignW va) + BitVec.ofNat 64 (w.bytes - 1)).getLsbD 3 = decide (Crosses va w) := by
  rw [low_eq, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]
  unfold Crosses
  have h := and7_toNat va
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  cases w <;> simp only [MemWidth.bytes] <;> omega

/-- The end of the lane: the register written, or none, and the step to the next slot. -/
private theorem wp_splitEnd {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} {x : In}
    {delta : W .u64} {bits : List (W .mask)} {store : Bool} {v : BitVec 64}
    (h : Holds V x) (hn : 18 ≤ n) (hk : store = false → x.idx 10 ≤ 10)
    (hb : ∀ i, (bits.getD i ⟨0⟩).id < n) (hd : delta.id < n)
    (hv : ∀ i < 4, V (bits.getD i ⟨0⟩).id = maskOf (x.d.getLsbD (10 + i)))
    (hdelta : V delta.id = if store then 0#64 else v ^^^ x.opd 10) :
    SemWP V g true n es (patchW st₀.regs bits delta) (fun out n' es' =>
      n < n' ∧ (∀ w ∈ out, w.id < n') ∧ es'.log = es.log ∧
      out.map (fun w => V w.id) =
        (List.range 11).map (fun i => if store = false ∧ i = x.idx 10 then v else x.regs i)) := by
  refine (wp_patchW (b := fun i => (x.idx 10).testBit i) ?_ hb hd ?_).weaken ?_
  · intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      exact Nat.lt_of_lt_of_le (Nat.le_refl _) (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hn)
    | _ + 11 => exact hd
  · intro i hi; rw [hv i hi, testBit_idx x 10 i hi]
  intro regs n1 e1 _ ⟨a1, _, b1, l1, v1⟩
  refine ⟨a1, b1, l1, ?_⟩
  rw [v1]
  apply List.map_congr_left
  intro i hi
  have hi' : i < 11 := List.mem_range.1 hi
  have hr : ∀ j < 11, V (st₀.regs.getD j delta).id = x.regs j := fun j hj => by
    rw [← h.regs j hj]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  cases store
  · have hk' := hk rfl
    have ho : x.opd 10 = x.regs (x.idx 10) := by unfold In.opd; rw [ite_eq_right (by omega)]
    rw [patchVal_eq _ _ hk' (by omega), hdelta, ho]
    simp only [hr i hi', Bool.false_eq_true, ↓reduceIte, true_and]
    exact patch_write x.regs v
  · rw [hdelta]
    simp only [↓reduceIte, Bool.true_eq_false, false_and]
    rw [patchVal_zero _ _ (by omega), hr i hi']

/-- What the checked words say, put together. -/
private theorem split_facts (mem : Heap) (x : In) (w : MemWidth) {old0 old1 after0 after1 chg : BitVec 64}
    {bad1 : List (W .u64)} {mw : W .u64} {V : Nat → BitVec 64} {ret : BitVec 64} {log : List (Query × Reply)}
    (hro : maskOf (decide (memVa x >>> (33 : UInt8).toNat = 0#64)) = 0#64)
    (hpast : (!(decide (recTag mem x.opPtr |||
          (if Crosses (memVa x) w then recTag mem (x.opPtr + 2#64) else 0#64) ≠ 0#64) &&
        !decide ((memVa x - 0x400000000#64 + BitVec.ofNat 64 (w.bytes - 1)).toNat <
          (mem (sbpfCfgCell + 2#64)).2.toNat))) = true)
    (acc0 : Access mem (mem (x.cfg + 2#64)).2 x.opPtr (alignW (memVa x) ^^^ recTag mem x.opPtr) old0 after0)
    (acc1 : decide (Crosses (memVa x) w) = true → (∀ u ∈ bad1, V u.id = 0#64) →
      Access mem (mem (x.cfg + 2#64)).2 (x.opPtr + 2#64) (alignW (memVa x) + 8#64 ^^^
        if Crosses (memVa x) w then recTag mem (x.opPtr + 2#64) else 0#64) old1 after1)
    (hz1 : decide (Crosses (memVa x) w) = true → ∀ u ∈ bad1 ++ [mw], V u.id = 0#64)
    (h0 : after0 = old0 ^^^ (BitVec.allOnes 64 <<< bitOff (memVa x) &&& chg))
    (hmw : V mw.id = 0#64 ↔ after1 = old1 ^^^ chg ^^^ (BitVec.allOnes 64 <<< bitOff (memVa x) &&& chg))
    (hchg : chg = if x.d.getLsbD 17 then splitDiff old0 old1 (x.opd 10) (memVa x) (BitVec.ofNat 64 w.bytes) else 0#64)
    (hst : StepsTo x (x.cell + 1#64) (x.units + tick)
      (fun i => if x.d.getLsbD 17 = false ∧ i = x.idx 10 then
        window old0 old1 (memVa x) &&& byteMask (BitVec.ofNat 64 w.bytes) else x.regs i)
      (x.opPtr + if Crosses (memVa x) w then 4#64 else 2#64) x.frame ret log) :
    SplitSpec mem x w ret log := by
  refine ⟨old0, old1, after0, after1, ?_, acc0, ?_, ?_, ?_, ?_, hst⟩
  · have h := of_decide_eq_false (mask_zero' hro)
    apply Nat.le_of_not_lt
    intro hlt
    apply h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (33 : UInt8).toNat = 33 from rfl,
      Nat.div_eq_of_lt hlt]
    rfl
  · intro hc
    have := acc1 (decide_eq_true hc) fun u hu => hz1 (decide_eq_true hc) u (List.mem_append_left _ hu)
    rw [ite_eq_left hc] at this
    exact this
  · intro hor
    have hne : recTag mem x.opPtr ||| (if Crosses (memVa x) w then recTag mem (x.opPtr + 2#64) else 0#64) ≠ 0#64 := by
      intro h
      have h' : ∀ i, (recTag mem x.opPtr).getLsbD i = false ∧
          (if Crosses (memVa x) w then recTag mem (x.opPtr + 2#64) else 0#64).getLsbD i = false := fun i => by
        have := congrArg (fun z => z.getLsbD i) h
        simpa only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] using this
      rcases hor with h1 | ⟨hc, h1⟩
      · exact h1 (BitVec.eq_of_getLsbD_eq fun i _ => by rw [(h' i).1, BitVec.getLsbD_zero])
      · refine h1 (BitVec.eq_of_getLsbD_eq fun i _ => ?_)
        have := (h' i).2
        rw [ite_eq_left hc] at this
        rw [this, BitVec.getLsbD_zero]
    rw [decide_eq_true hne, Bool.true_and, Bool.not_not, decide_eq_true_eq] at hpast
    exact hpast
  · rw [h0, hchg]
    cases x.d.getLsbD 17
    · simp
    · rfl
  · intro hc
    rw [hmw.1 (hz1 (decide_eq_true hc) mw (List.mem_append_right _ List.mem_cons_self)), hchg]
    cases x.d.getLsbD 17
    · simp
    · rfl

/-- `memSplitProg` from its record accesses on. -/
private def splitBody (bi : List (W .mask)) (y : W .u64) (isStore : W .mask) (vaddr addr recBase : W .u64)
    (sh : List (W .mask)) (wm : W .u64) (two : W .mask) (h own1 t0 t1 : W .u64) : SemM (W .u64) := do
  let (old0, after0, bad0) ← touchW recBase st₀.opPtr (← (addr ^w t0))
  let (old1, after1, bad1) ← withGuard two (do touchW recBase own1 (← ((← addKW addr 8#64) ^w t1)))
  let z ← (old1 ^w (← (h &&w (← (old0 ^w old1)))))
  let c ← rotBytesW false sh z
  let v ← (c &&w wm)
  let put ← ((← ((← (c ^w y)) &&w wm)) &&w ⟨isStore.id⟩)
  let chg ← rotBytesW true sh put
  let chg0 ← (h &&w chg)
  let want0 ← (old0 ^w chg0)
  let want1 ← (← (old1 ^w chg)) ^w chg0
  let ro ← isZeroW (← shrW vaddr 33)
  requireZerosW (bad0 ++ [← (after0 ^w want0), ← badBit ro])
  let miss1 ← (after1 ^w want1)
  whenW two (requireZerosW (bad1 ++ [miss1]))
  let delta ← ((← (v ^w y)) &&w ⟨(← ~w isStore).id⟩)
  let regs ← patchW st₀.regs bi delta
  let op ← muxW two (← addKW st₀.opPtr 4#64) own1
  goW (← addKW st₀.cell 1#64) (← addKW st₀.step tick) regs st₀.frame op st₀.cfg

/-- `memSplitProg` from the tags on. -/
private def splitTags (bi : List (W .mask)) (y : W .u64) (isStore : W .mask) (vaddr addr recBase : W .u64)
    (sh : List (W .mask)) (wm less1 : W .u64) (two : W .mask) (h : W .u64) : SemM (W .u64) := do
  let bit0 ← constW 1#64
  let own1 ← addKW st₀.opPtr 2#64
  let (tag0, _) ← consReadW st₀.opPtr.toConsPtr
  let (tag1, _) ← withGuard two (consReadW own1.toConsPtr)
  let t0 ← (tag0 &&w bit0)
  let t1 ← (tag1 &&w bit0)
  let (_, inputLen) ← consReadW (← constW (sbpfCfgCell + 2#64)).toConsPtr
  let last ← (← (vaddr -w (← constW 0x400000000#64))) +w less1
  let past ← ((← neZeroW (← (t0 ||w t1))) &&w (← ~w (← (last <w inputLen))))
  requireW (← ~w past)
  splitBody bi y isStore vaddr addr recBase sh wm two h own1 t0 t1

private theorem splitBody_wp {mem : Heap} {sponge : SpongeRel} {V : Nat → BitVec 64} {n : Nat} {es : ESt} {x : In} {w : MemWidth}
    {bi : List (W .mask)} {y : W .u64} {isStore : W .mask} {vaddr addr recBase : W .u64} {sh : List (W .mask)}
    {wm hi : W .u64} {two : W .mask}
    (h : Holds V x) (hn : 19 ≤ n) (hload : x.d.getLsbD 17 = false → x.idx 10 ≤ 10)
    (b1 : ∀ i, (bi.getD i ⟨0⟩).id < n) (v1 : ∀ i < 4, V (bi.getD i ⟨0⟩).id = maskOf (x.d.getLsbD (10 + i)))
    (b4 : y.id < n) (v4 : V y.id = x.opd 10) (b5 : isStore.id < n) (v5 : V isStore.id = maskOf (x.d.getLsbD 17))
    (b7 : vaddr.id < n) (hva : V vaddr.id = memVa x) (b9 : addr.id < n) (had : V addr.id = alignW (memVa x))
    (b12 : recBase.id < n) (v12 : V recBase.id = (mem (x.cfg + 2#64)).2) (hsh : ByteBits V n sh (memVa x))
    (b14 : wm.id < n) (v14 : V wm.id = byteMask (BitVec.ofNat 64 w.bytes))
    (b19 : two.id < n) (v19 : V two.id = maskOf (decide (Crosses (memVa x) w)))
    (b21 : hi.id < n) (v21 : V hi.id = BitVec.allOnes 64 <<< bitOff (memVa x))
    {own1 t0 t1 : W .u64}
    (b23 : own1.id < n) (v23 : V own1.id = x.opPtr + 2#64) (b26 : t0.id < n) (ht0 : V t0.id = recTag mem x.opPtr)
    (b27 : t1.id < n) (ht1 : V t1.id = if Crosses (memVa x) w then recTag mem (x.opPtr + 2#64) else 0#64)
    (v39 : (!(decide (recTag mem x.opPtr |||
          (if Crosses (memVa x) w then recTag mem (x.opPtr + 2#64) else 0#64) ≠ 0#64) &&
        !decide ((memVa x - 0x400000000#64 + BitVec.ofNat 64 (w.bytes - 1)).toNat <
          (mem (sbpfCfgCell + 2#64)).2.toNat))) = true) :
    SemBWP mem sponge (fun _ => True) V ⟨18⟩ true n es
      (splitBody bi y isStore vaddr addr recBase sh wm two hi own1 t0 t1) (fun r _ es' =>
        SplitSpec mem x w (V r.id) es'.log) := by
  unfold splitBody
  have hdid : V st₀.d.id = x.d := h.d
  have hdlt : ∀ {n : Nat}, 19 ≤ n → st₀.d.id < n := fun hn => Nat.lt_of_lt_of_le (show 16 < 19 by decide) hn
  have hclt : ∀ {n : Nat}, 19 ≤ n → st₀.cfg.id < n := fun hn => Nat.lt_of_lt_of_le (show 15 < 19 by decide) hn
  have holt : ∀ {n : Nat}, 19 ≤ n → st₀.opPtr.id < n := fun hn => Nat.lt_of_lt_of_le (show 14 < 19 by decide) hn
  have hslt : ∀ {n : Nat}, 19 ≤ n → st₀.step.id < n := fun hn => Nat.lt_of_lt_of_le (show 1 < 19 by decide) hn
  have hllt : ∀ {n : Nat}, 19 ≤ n → st₀.cell.id < n := fun hn => Nat.lt_of_lt_of_le (show 0 < 19 by decide) hn
  have hflt : ∀ {n : Nat}, 19 ≤ n → st₀.frame.id < n := fun hn => Nat.lt_of_lt_of_le (show 13 < 19 by decide) hn
  have hop : V st₀.opPtr.id = x.opPtr := h.opPtr
  have hcf : V st₀.cfg.id = x.cfg := h.cfg
  refine (SemBWP.of_semWP (wp_xorW (a := addr) (b := t0) (by omega) (by omega))).step ?_
  intro ad0 n40 e40 _ ⟨a40, b40, _, v40⟩
  rw [had, ht0] at v40
  refine (bwp_touchW (recBase := recBase) (own := st₀.opPtr) (addr := ad0) (by omega) (holt (by omega)) b40).step ?_
  intro ⟨old0, after0, bad0⟩ n41 e41 _ ⟨a41, b41, c41, d41, v41, _⟩
  dsimp only at b41 c41 d41 v41 ⊢
  have acc0 := v41 rfl
  rw [v12, hop, v40] at acc0
  refine bwp_withGuard_bind (by omega) ?_
  intro g2 m2 q2 k2 _
  rw [v19, maskOf_getLsbD_zero, Bool.true_and]
  refine (SemBWP.of_semWP (wp_addKW (a := addr) (by omega))).step ?_
  intro a8' n42 e42 _ ⟨a42, b42, _, v42⟩
  refine (SemBWP.of_semWP (wp_xorW (a := a8') (b := t1) b42 (by omega))).step ?_
  intro ad1 n43 e43 _ ⟨a43, b43, _, v43⟩
  rw [v42, had, ht1] at v43
  refine (bwp_touchW (recBase := recBase) (own := own1) (addr := ad1) (by omega) (by omega) b43).weaken ?_
  intro ⟨old1, after1, bad1⟩ n44 e44 _ ⟨a44, b44, c44, d44, v44, _⟩
  dsimp only at b44 c44 d44 v44 ⊢
  rw [v12, v23, v43] at v44
  refine (SemBWP.of_semWP (wp_xorW (a := old0) (b := old1) (by omega) (by omega))).step ?_
  intro od n45 e45 _ ⟨a45, b45, _, v45⟩
  refine (SemBWP.of_semWP (wp_andW (a := hi) (b := od) (by omega) b45)).step ?_
  intro hod n46 e46 _ ⟨a46, b46, _, v46⟩
  refine (SemBWP.of_semWP (wp_xorW (a := old1) (b := hod) (by omega) b46)).step ?_
  intro z n47 e47 _ ⟨a47, b47, _, v47⟩
  refine (SemBWP.of_semWP (wp_rotBytesW (hsh.mono (by omega)) b47)).step ?_
  intro c n48 e48 _ ⟨a48, b48, _, v48⟩
  have hc : V c.id = window (V old0.id) (V old1.id) (memVa x) := by
    rw [SbpfWordSem.window_eq_turn, v48, v47, v46, v45, v21]; rfl
  refine (SemBWP.of_semWP (wp_andW (a := c) (b := wm) (by omega) (by omega))).step ?_
  intro v n49 e49 _ ⟨a49, b49, _, v49⟩
  refine (SemBWP.of_semWP (wp_xorW (a := c) (b := y) (by omega) (by omega))).step ?_
  intro cy n50 e50 _ ⟨a50, b50, _, v50⟩
  refine (SemBWP.of_semWP (wp_andW (a := cy) (b := wm) (by omega) (by omega))).step ?_
  intro cm n51 e51 _ ⟨a51, b51, _, v51⟩
  refine (SemBWP.of_semWP (wp_andW (a := cm) (b := (⟨isStore.id⟩ : W .u64)) (by omega) (by dsimp only; omega))).step ?_
  intro put n52 e52 _ ⟨a52, b52, _, v52⟩
  refine (SemBWP.of_semWP (wp_rotBytesW (hsh.mono (by omega)) b52)).step ?_
  intro chg n53 e53 _ ⟨a53, b53, _, v53⟩
  have hchg : V chg.id = if x.d.getLsbD 17 then
      splitDiff (V old0.id) (V old1.id) (x.opd 10) (memVa x) (BitVec.ofNat 64 w.bytes) else 0#64 := by
    rw [v53, v52, v51, v50, hc, v4, v14, v5, and_mask']
    cases x.d.getLsbD 17
    · exact rotl_zero _
    · rfl
  refine (SemBWP.of_semWP (wp_andW (a := hi) (b := chg) (by omega) b53)).step ?_
  intro chg0 n54 e54 _ ⟨a54, b54, _, v54⟩
  refine (SemBWP.of_semWP (wp_xorW (a := old0) (b := chg0) (by omega) b54)).step ?_
  intro want0 n55 e55 _ ⟨a55, b55, _, v55⟩
  refine (SemBWP.of_semWP (wp_xorW (a := old1) (b := chg) (by omega) (by omega))).step ?_
  intro w1 n56 e56 _ ⟨a56, b56, _, v56⟩
  refine (SemBWP.of_semWP (wp_xorW (a := w1) (b := chg0) b56 (by omega))).step ?_
  intro want1 n57 e57 _ ⟨a57, b57, _, v57⟩
  refine (SemBWP.of_semWP (wp_shrW (a := vaddr) (by omega))).step ?_
  intro hi33 n58 e58 _ ⟨a58, b58, _, v58⟩
  refine (SemBWP.of_semWP (wp_isZeroW b58)).step ?_
  intro ro n59 e59 _ ⟨a59, b59, _, v59⟩
  refine (SemBWP.of_semWP (wp_xorW (a := after0) (b := want0) (by omega) (by omega))).step ?_
  intro m0 n60 e60 _ ⟨a60, b60, _, v60⟩
  unfold badBit
  simp only [sem_pure_bind]
  refine (SemBWP.of_semWP (wp_requireZerosW ?_)).step ?_
  · intro u hu
    rcases List.mem_append.1 hu with e | e
    · exact Nat.lt_trans (d41 u e) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e <;> subst e <;> (try dsimp only) <;> omega
  intro _ n61 e61 _ ⟨a61, _, v61'⟩
  have v61 := v61' rfl
  have acc0 := acc0 fun u hu => v61 u (List.mem_append_left _ hu)
  have hm0 := v61 m0 (List.mem_append_right _ (by simp))
  have hro := v61 ⟨ro.id⟩ (List.mem_append_right _ (by simp))
  dsimp only at hro
  rw [v60, BitVec.xor_eq_zero_iff, v55, v54, v21] at hm0
  rw [v59, v58, hva] at hro
  refine (SemBWP.of_semWP (wp_xorW (a := after1) (b := want1) (by omega) (by omega))).step ?_
  intro m1' n62 e62 _ ⟨a62, b62, _, v62⟩
  refine bwp_whenW_bind (by omega) ?_
  intro g3 m3 q3 k3 _
  rw [v19, maskOf_getLsbD_zero, Bool.true_and]
  refine (SemBWP.of_semWP (wp_requireZerosW ?_)).weaken ?_
  · intro u hu
    rcases List.mem_append.1 hu with e | e
    · exact Nat.lt_trans (d44 u e) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      subst e; omega
  intro _ n63 e63 _ ⟨a63, _, v63⟩
  refine (SemBWP.of_semWP (wp_xorW (a := v) (b := y) (by omega) (by omega))).step ?_
  intro vy n64 e64 _ ⟨a64, b64, _, v64⟩
  refine (SemBWP.of_semWP (wp_notW (a := isStore) (by omega))).step ?_
  intro ns n65 e65 _ ⟨a65, b65, _, v65⟩
  refine (SemBWP.of_semWP (wp_andW (a := vy) (b := (⟨ns.id⟩ : W .u64)) (by omega) (by dsimp only; omega))).step ?_
  intro delta n66 e66 _ ⟨a66, b66, _, v66⟩
  have hdelta : V delta.id = if x.d.getLsbD 17 then 0#64 else
      (window (V old0.id) (V old1.id) (memVa x) &&& byteMask (BitVec.ofNat 64 w.bytes)) ^^^ x.opd 10 := by
    rw [v66, v65, v64, v5, mask_compl', and_mask', v49, hc, v14, v4]
    cases x.d.getLsbD 17 <;> rfl
  refine (SemBWP.of_semWP (wp_splitEnd h (by omega) hload (fun i => Nat.lt_trans (b1 i) (by omega)) b66 v1 hdelta)).step ?_
  intro regs n67 e67 _ ⟨a67, b67, _, v67⟩
  refine (SemBWP.of_semWP (wp_addKW (a := st₀.opPtr) (holt (by omega)))).step ?_
  intro op4 n68 e68 _ ⟨a68, b68, _, v68⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) b68 (by omega))).step ?_
  intro op n69 e69 _ ⟨a69, b69, _, v69⟩
  rw [v19, maskOf_getLsbD_zero, v68, v23, hop] at v69
  refine (SemBWP.of_semWP (wp_addKW (a := st₀.cell) (hllt (by omega)))).step ?_
  intro cl n70 e70 _ ⟨a70, b70, _, v70⟩
  rw [show V st₀.cell.id = x.cell from h.cell] at v70
  refine (SemBWP.of_semWP (wp_addKW (a := st₀.step) (hslt (by omega)))).step ?_
  intro un n71 e71 _ ⟨a71, b71, _, v71⟩
  rw [show V st₀.step.id = x.units from h.units] at v71
  refine (SemBWP.of_semWP (wp_goW (by omega) b71 (hflt (by omega)) (by omega) (hclt (by omega))
    (fun u hu => Nat.lt_trans (b67 u hu) (by omega)))).weaken ?_
  intro r n72 e72 _ ⟨_, _, cell, rp, fuel, l72, v72⟩
  have hst : StepsTo x (x.cell + 1#64) (x.units + tick)
      (fun i => if x.d.getLsbD 17 = false ∧ i = x.idx 10 then
        window (V old0.id) (V old1.id) (memVa x) &&& byteMask (BitVec.ofNat 64 w.bytes) else x.regs i)
      (x.opPtr + if Crosses (memVa x) w then 4#64 else 2#64) x.frame (V r.id) e72.log := by
    refine ⟨e71.log, cell, rp, fuel, ?_, v72⟩
    have hfr : V st₀.frame.id = x.frame := h.frame
    have hopv : V op.id = x.opPtr + if Crosses (memVa x) w then 4#64 else 2#64 := by
      rw [v69]
      by_cases hcr : Crosses (memVa x) w <;> simp only [hcr, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [l72, v67, v70, v71, hfr, hopv, hcf]
  have hm1 : V m1'.id = 0#64 ↔ V after1.id = V old1.id ^^^ V chg.id ^^^
      (BitVec.allOnes 64 <<< bitOff (memVa x) &&& V chg.id) := by
    rw [v62, BitVec.xor_eq_zero_iff, v57, v56, v54, v21]
  exact split_facts (V := V) (old0 := V old0.id) (old1 := V old1.id) (after0 := V after0.id) (after1 := V after1.id)
    (chg := V chg.id) (bad1 := bad1) (mw := m1') (ret := V r.id) (log := e72.log) mem x w hro v39 acc0 v44 v63 hm0
    hm1 hchg hst

private theorem splitTags_wp {mem : Heap} {sponge : SpongeRel} {V : Nat → BitVec 64} {n : Nat} {es : ESt} {x : In} {w : MemWidth}
    {bi : List (W .mask)} {y : W .u64} {isStore : W .mask} {vaddr addr recBase : W .u64} {sh : List (W .mask)}
    {wm hi : W .u64} {two : W .mask}
    (h : Holds V x) (hn : 19 ≤ n) (hload : x.d.getLsbD 17 = false → x.idx 10 ≤ 10)
    (b1 : ∀ i, (bi.getD i ⟨0⟩).id < n) (v1 : ∀ i < 4, V (bi.getD i ⟨0⟩).id = maskOf (x.d.getLsbD (10 + i)))
    (b4 : y.id < n) (v4 : V y.id = x.opd 10) (b5 : isStore.id < n) (v5 : V isStore.id = maskOf (x.d.getLsbD 17))
    (b7 : vaddr.id < n) (hva : V vaddr.id = memVa x) (b9 : addr.id < n) (had : V addr.id = alignW (memVa x))
    (b12 : recBase.id < n) (v12 : V recBase.id = (mem (x.cfg + 2#64)).2) (hsh : ByteBits V n sh (memVa x))
    (b14 : wm.id < n) (v14 : V wm.id = byteMask (BitVec.ofNat 64 w.bytes))
    (b19 : two.id < n) (v19 : V two.id = maskOf (decide (Crosses (memVa x) w)))
    (b21 : hi.id < n) (v21 : V hi.id = BitVec.allOnes 64 <<< bitOff (memVa x))
    {less1 : W .u64} (b17 : less1.id < n) (hl1 : V less1.id = BitVec.ofNat 64 (w.bytes - 1)) :
    SemBWP mem sponge (fun _ => True) V ⟨18⟩ true n es
      (splitTags bi y isStore vaddr addr recBase sh wm less1 two hi) (fun r _ es' =>
        SplitSpec mem x w (V r.id) es'.log) := by
  unfold splitTags
  have hdid : V st₀.d.id = x.d := h.d
  have hdlt : ∀ {n : Nat}, 19 ≤ n → st₀.d.id < n := fun hn => Nat.lt_of_lt_of_le (show 16 < 19 by decide) hn
  have hclt : ∀ {n : Nat}, 19 ≤ n → st₀.cfg.id < n := fun hn => Nat.lt_of_lt_of_le (show 15 < 19 by decide) hn
  have holt : ∀ {n : Nat}, 19 ≤ n → st₀.opPtr.id < n := fun hn => Nat.lt_of_lt_of_le (show 14 < 19 by decide) hn
  have hslt : ∀ {n : Nat}, 19 ≤ n → st₀.step.id < n := fun hn => Nat.lt_of_lt_of_le (show 1 < 19 by decide) hn
  have hllt : ∀ {n : Nat}, 19 ≤ n → st₀.cell.id < n := fun hn => Nat.lt_of_lt_of_le (show 0 < 19 by decide) hn
  have hflt : ∀ {n : Nat}, 19 ≤ n → st₀.frame.id < n := fun hn => Nat.lt_of_lt_of_le (show 13 < 19 by decide) hn
  have hop : V st₀.opPtr.id = x.opPtr := h.opPtr
  have hcf : V st₀.cfg.id = x.cfg := h.cfg
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro bit0 n22 e22 _ ⟨a22, b22, _, v22⟩
  refine (SemBWP.of_semWP (wp_addKW (a := st₀.opPtr) (holt (by omega)))).step ?_
  intro own1 n23 e23 _ ⟨a23, b23, _, v23⟩
  rw [hop] at v23
  refine (bwp_consReadW (p := st₀.opPtr.toConsPtr) (holt (by omega))).step ?_
  intro ⟨tag0, u0⟩ n24 e24 _ ⟨a24, b24, _, v24', _⟩
  dsimp only at b24 v24' ⊢
  have v24 : V tag0.id = (mem x.opPtr).1 := by
    rw [(v24' rfl).1, show V st₀.opPtr.toConsPtr.id = x.opPtr from hop]
  refine bwp_withGuard_bind (by omega) ?_
  intro g1 m1 q1 k1 _
  rw [v19, maskOf_getLsbD_zero, Bool.true_and]
  refine (bwp_consReadW (p := own1.toConsPtr) (Nat.lt_trans b23 (by omega))).weaken ?_
  intro ⟨tag1, u1⟩ n25 e25 _ ⟨a25, b25, _, v25', f25'⟩
  dsimp only at b25 v25' f25' ⊢
  have v25 : V tag1.id = if Crosses (memVa x) w then (mem (x.opPtr + 2#64)).1 else 0#64 := by
    by_cases hc : Crosses (memVa x) w
    · rw [ite_eq_left hc, (v25' (decide_eq_true hc)).1, show V own1.toConsPtr.id = x.opPtr + 2#64 from v23]
    · rw [ite_eq_right hc, (f25' (decide_eq_false hc)).1]
  refine (SemBWP.of_semWP (wp_andW (a := tag0) (b := bit0) (by omega) (by omega))).step ?_
  intro t0 n26 e26 _ ⟨a26, b26, _, v26⟩
  refine (SemBWP.of_semWP (wp_andW (a := tag1) (b := bit0) (by omega) (by omega))).step ?_
  intro t1 n27 e27 _ ⟨a27, b27, _, v27⟩
  have ht0 : V t0.id = recTag mem x.opPtr := by rw [v26, v24, v22]; rfl
  have ht1 : V t1.id = if Crosses (memVa x) w then recTag mem (x.opPtr + 2#64) else 0#64 := by
    rw [v27, v25, v22]
    split
    · rfl
    · exact BitVec.zero_and
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro ic n28 e28 _ ⟨a28, b28, _, v28⟩
  refine (bwp_consReadW (p := ic.toConsPtr) b28).step ?_
  intro ⟨u2, inputLen⟩ n29 e29 _ ⟨a29, _, b29, v29', _⟩
  dsimp only at b29 v29' ⊢
  have v29 : V inputLen.id = (mem (sbpfCfgCell + 2#64)).2 := by
    rw [(v29' rfl).2, show V ic.toConsPtr.id = _ from v28]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro ib n30 e30 _ ⟨a30, b30, _, v30⟩
  refine (SemBWP.of_semWP (wp_subW (a := vaddr) (b := ib) (by omega) b30)).step ?_
  intro rel n31 e31 _ ⟨a31, b31, _, v31⟩
  refine (SemBWP.of_semWP (wp_addW (a := rel) (b := less1) b31 (by omega))).step ?_
  intro last n32 e32 _ ⟨a32, b32, _, v32⟩
  refine (SemBWP.of_semWP (wp_orW (a := t0) (b := t1) (by omega) (by omega))).step ?_
  intro tt n33 e33 _ ⟨a33, b33, _, v33⟩
  refine (SemBWP.of_semWP (wp_neZeroW b33)).step ?_
  intro tn n34 e34 _ ⟨a34, b34, _, v34⟩
  refine (SemBWP.of_semWP (wp_ltW (a := last) (b := inputLen) (by omega) (by omega))).step ?_
  intro ltl n35 e35 _ ⟨a35, b35, _, v35⟩
  refine (SemBWP.of_semWP (wp_notW (a := ltl) b35)).step ?_
  intro nlt n36 e36 _ ⟨a36, b36, _, v36⟩
  refine (SemBWP.of_semWP (wp_andW (a := tn) (b := nlt) (by omega) b36)).step ?_
  intro past n37 e37 _ ⟨a37, b37, _, v37⟩
  refine (SemBWP.of_semWP (wp_notW (a := past) b37)).step ?_
  intro ok n38 e38 _ ⟨a38, b38, _, v38⟩
  refine (SemBWP.of_semWP (wp_requireW b38)).step ?_
  intro _ n39 e39 _ ⟨a39, _, v39'⟩
  have v39 := v39' rfl
  rw [v38, v37, v36, v34, v33, v35, v32, v31, v30, hl1, hva, v29, ht0, ht1, mask_compl', mask_and', mask_compl',
    maskOf_getLsbD_zero] at v39
  exact splitBody_wp h (by omega) hload (fun i => Nat.lt_trans (b1 i) (by omega)) v1 (by omega) v4 (by omega) v5
    (by omega) hva (by omega) had (by omega) v12 (hsh.mono (by omega)) (by omega) v14 (by omega) v19 (by omega) v21
    (by omega) v23 (by omega) ht0 (by omega) ht1 v39

/-- The verification condition of `memSplitProg`. -/
private theorem split_wp {mem : Heap} {sponge : SpongeRel} {V : Nat → BitVec 64} {es : ESt} {x : In} {w : MemWidth}
    (h : Holds V x) (h6 : x.idx 6 ≤ 11) (h10 : x.idx 10 ≤ 11) (hload : x.d.getLsbD 17 = false → x.idx 10 ≤ 10)
    (hw : WidthAt x.d w) :
    SemBWP mem sponge (fun _ => True) V ⟨18⟩ true 19 es memSplitProg (fun r _ es' =>
      SplitSpec mem x w (V r.id) es'.log) := by
  unfold memSplitProg
  rw [stateW_eq, sem_pure_bind]
  have hdid : V st₀.d.id = x.d := h.d
  have hdlt : ∀ {n : Nat}, 19 ≤ n → st₀.d.id < n := fun hn => Nat.lt_of_lt_of_le (show 16 < 19 by decide) hn
  have hclt : ∀ {n : Nat}, 19 ≤ n → st₀.cfg.id < n := fun hn => Nat.lt_of_lt_of_le (show 15 < 19 by decide) hn
  have holt : ∀ {n : Nat}, 19 ≤ n → st₀.opPtr.id < n := fun hn => Nat.lt_of_lt_of_le (show 14 < 19 by decide) hn
  have hslt : ∀ {n : Nat}, 19 ≤ n → st₀.step.id < n := fun hn => Nat.lt_of_lt_of_le (show 1 < 19 by decide) hn
  have hllt : ∀ {n : Nat}, 19 ≤ n → st₀.cell.id < n := fun hn => Nat.lt_of_lt_of_le (show 0 < 19 by decide) hn
  have hflt : ∀ {n : Nat}, 19 ≤ n → st₀.frame.id < n := fun hn => Nat.lt_of_lt_of_le (show 13 < 19 by decide) hn
  have hop : V st₀.opPtr.id = x.opPtr := h.opPtr
  have hcf : V st₀.cfg.id = x.cfg := h.cfg
  refine (SemBWP.of_semWP (wp_idxBits (by decide) (hdlt (Nat.le_refl _)))).step ?_
  intro bi n1 e1 _ ⟨a1, _, b1, _, v1⟩
  rw [hdid] at v1
  refine (SemBWP.of_semWP (wp_idxBits (by decide) (hdlt (by omega)))).step ?_
  intro ai n2 e2 _ ⟨a2, _, b2, _, v2⟩
  rw [hdid] at v2
  refine (SemBWP.of_semWP (wp_operand h (by omega) h6 b2 v2)).step ?_
  intro base n3 e3 _ ⟨a3, b3, _, v3⟩
  refine (SemBWP.of_semWP (wp_operand h (by omega) h10 (fun i => Nat.lt_trans (b1 i) (by omega)) v1)).step ?_
  intro y n4 e4 _ ⟨a4, b4, _, v4⟩
  refine (SemBWP.of_semWP (wp_flagW (k := 17) (by decide) (hdlt (by omega)))).step ?_
  intro isStore n5 e5 _ ⟨a5, b5, _, v5⟩
  rw [hdid] at v5
  refine (SemBWP.of_semWP (wp_sarW (hdlt (by omega)))).step ?_
  intro off n6 e6 _ ⟨a6, b6, _, v6⟩
  refine (SemBWP.of_semWP (wp_addW (a := base) (b := off) (by omega) b6)).step ?_
  intro vaddr n7 e7 _ ⟨a7, b7, _, v7⟩
  have hva : V vaddr.id = memVa x := by rw [v7, v3, v6, hdid]; rfl
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k7 n8 e8 _ ⟨a8, b8, _, v8⟩
  refine (SemBWP.of_semWP (wp_andW (a := vaddr) (b := k7) (by omega) b8)).step ?_
  intro addr n9 e9 _ ⟨a9, b9, _, v9⟩
  have had : V addr.id = alignW (memVa x) := by rw [v9, v8, hva]; rfl
  refine (SemBWP.of_semWP (wp_xorW (a := vaddr) (b := addr) (by omega) b9)).step ?_
  intro low n10 e10 _ ⟨a10, b10, _, v10⟩
  refine (SemBWP.of_semWP (wp_addKW (a := st₀.cfg) (hclt (by omega)))).step ?_
  intro c2 n11 e11 _ ⟨a11, b11, _, v11⟩
  refine (bwp_consReadW (p := c2.toConsPtr) b11).step ?_
  intro ⟨tp, recBase⟩ n12 e12 _ ⟨a12, _, b12, v12', _⟩
  dsimp only at b12 v12' ⊢
  have v12 : V recBase.id = (mem (x.cfg + 2#64)).2 := by
    rw [(v12' rfl).2, show V c2.toConsPtr.id = x.cfg + 2#64 from v11.trans (by rw [hcf])]
  refine (SemBWP.of_semWP (wp_byteBits (a := vaddr) (by omega))).step ?_
  intro sh n13 e13 _ ⟨a13, _, hsh⟩
  rw [hva] at hsh
  refine (SemBWP.of_semWP (wp_widthMaskW (w := w) (hdlt (by omega)) (by rw [hdid]; exact hw))).step ?_
  intro wm n14 e14 _ ⟨a14, b14, _, v14⟩
  refine (SemBWP.of_semWP (wp_shrW (a := st₀.d) (hdlt (by omega)))).step ?_
  intro d14 n15 e15 _ ⟨a15, b15, _, v15⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c7 n16 e16 _ ⟨a16, b16, _, v16⟩
  refine (SemBWP.of_semWP (wp_andW (a := d14) (b := c7) (by omega) b16)).step ?_
  intro less1 n17 e17 _ ⟨a17, b17, _, v17⟩
  have hl1 : V less1.id = BitVec.ofNat 64 (w.bytes - 1) := by rw [v17, v15, v16, hdid]; exact hw
  refine (SemBWP.of_semWP (wp_addW (a := low) (b := less1) (by omega) b17)).step ?_
  intro reach n18 e18 _ ⟨a18, b18, _, v18⟩
  refine (SemBWP.of_semWP (wp_flagW (k := 3) (by decide) b18)).step ?_
  intro two n19 e19 _ ⟨a19, b19, _, v19⟩
  rw [v18, v10, hl1, had, hva, two_eq] at v19
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro ones n20 e20 _ ⟨a20, b20, _, v20⟩
  refine (SemBWP.of_semWP (wp_fromByte (hsh.mono (by omega)) b20)).step ?_
  intro hi n21 e21 _ ⟨a21, b21, _, v21⟩
  rw [v20] at v21
  exact splitTags_wp h (by omega) hload (fun i => Nat.lt_trans (b1 i) (by omega)) v1 (by omega) v4 (by omega) v5
    (by omega) hva (by omega) had (by omega) v12 (hsh.mono (by omega)) (by omega) v14 (by omega) v19 b21 v21
    (by omega) hl1

/-- **`R_13`.** A lane that does not trap, whose reads the heap answers, does what `SplitSpec`
says. A slot that loads names a register for its result. -/
theorem split_lane {mem : Heap} {sponge : SpongeRel} (x : In) (w : MemWidth) (fuel : BitVec 64) (rs : List Reply)
    (h6 : x.idx 6 ≤ 11) (h10 : x.idx 10 ≤ 11) (hload : x.d.getLsbD 17 = false → x.idx 10 ≤ 10) (hw : WidthAt x.d w)
    (hok : (evalSrc (src rMemSplit "sbpf_mem_split" memSplitProg) x.cell x.units fuel x.carry rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (src rMemSplit "sbpf_mem_split" memSplitProg) x.cell x.units fuel x.carry rs).log,
      ReplyOk mem sponge q) :
    SplitSpec mem x w (evalSrc (src rMemSplit "sbpf_mem_split" memSplitProg) x.cell x.units fuel x.carry rs).ret
      (evalSrc (src rMemSplit "sbpf_mem_split" memSplitProg) x.cell x.units fuel x.carry rs).log :=
  lane_of_bwp (SplitSpec mem x w) (fun _ _ h => split_wp h h6 h10 hload hw) hok hlog

/-! ## The word machine's access -/

open PanZk.Zkvm.SbpfWordSem (Cfg ramOk inStack inRegion stackBase heapBase inputBase frameSize load store)

/-- What the dictionary says of a touched word at `A` with tag `tag`: its eight bytes are mapped,
or, tagged, it is a word of the input that the input's end cuts. -/
def WordMapped (cfg : Cfg) (A tag : BitVec 64) : Prop :=
  (tag = 0#64 ∧ ramOk cfg A 8 = true) ∨
    (tag ≠ 0#64 ∧ inputBase ≤ A ∧ (A - inputBase).toNat < cfg.inputLen.toNat)

private theorem inRegion_iff (base va : BitVec 64) (len n : Nat) :
    inRegion base len va n = true ↔ base.toNat ≤ va.toNat ∧ va.toNat - base.toNat + n ≤ len := by
  simp only [inRegion, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def]
  have := va.isLt; have := base.isLt
  constructor
  · rintro ⟨h1, h2⟩
    rw [BitVec.toNat_sub] at h2
    omega
  · rintro ⟨h1, h2⟩
    rw [BitVec.toNat_sub]
    omega

private theorem inStack_iff (cfg : Cfg) (va : BitVec 64) (n : Nat) :
    inStack cfg va n = true ↔ 0x200000000 ≤ va.toNat ∧
      (if cfg.gaps then
        (va.toNat - 0x200000000) / 4096 % 2 = 0 ∧ (va.toNat - 0x200000000) % 4096 + n ≤ 4096 ∧
          (va.toNat - 0x200000000) / 4096 / 2 * 4096 + (va.toNat - 0x200000000) % 4096 + n ≤ cfg.stackLen.toNat
      else va.toNat - 0x200000000 + n ≤ cfg.stackLen.toNat) := by
  unfold inStack
  have hb : stackBase.toNat = 0x200000000 := rfl
  cases cfg.gaps
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [inRegion_iff, hb]
  · have e : 0x200000000 ≤ va.toNat → (va - stackBase).toNat = va.toNat - 0x200000000 := fun h => by
      have := va.isLt
      rw [BitVec.toNat_sub, hb]; omega
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    simp only [show frameSize = 4096 from rfl, BitVec.le_def, hb, and_assoc]
    exact and_congr_right fun h1 => by rw [e h1]

private theorem region_two {A b len o n : Nat} (h0 : b ≤ A ∧ A - b + 8 ≤ len) (h1 : A + 8 - b + 8 ≤ len)
    (ho : o < 8) (hn : n ≤ 8) : b ≤ A + o ∧ A + o - b + n ≤ len := by omega

private theorem frames_two {u o n len : Nat}
    (h0 : u / 4096 % 2 = 0 ∧ u % 4096 + 8 ≤ 4096 ∧ u / 4096 / 2 * 4096 + u % 4096 + 8 ≤ len)
    (h1 : (u + 8) / 4096 % 2 = 0 ∧ (u + 8) % 4096 + 8 ≤ 4096 ∧ (u + 8) / 4096 / 2 * 4096 + (u + 8) % 4096 + 8 ≤ len)
    (ho : o < 8) (hn : n ≤ 8) :
    (u + o) / 4096 % 2 = 0 ∧ (u + o) % 4096 + n ≤ 4096 ∧ (u + o) / 4096 / 2 * 4096 + (u + o) % 4096 + n ≤ len := by
  have e1 : (u + 8) / 4096 = u / 4096 ∧ (u + 8) % 4096 = u % 4096 + 8 := by omega
  have e2 : (u + o) / 4096 = u / 4096 ∧ (u + o) % 4096 = u % 4096 + o := by omega
  rw [e1.1, e1.2] at h1
  rw [e2.1, e2.2]
  omega

private theorem frames_two' {A s o n len : Nat} (hs : s ≤ A)
    (h0 : (A - s) / 4096 % 2 = 0 ∧ (A - s) % 4096 + 8 ≤ 4096 ∧ (A - s) / 4096 / 2 * 4096 + (A - s) % 4096 + 8 ≤ len)
    (h1 : (A + 8 - s) / 4096 % 2 = 0 ∧ (A + 8 - s) % 4096 + 8 ≤ 4096 ∧
      (A + 8 - s) / 4096 / 2 * 4096 + (A + 8 - s) % 4096 + 8 ≤ len)
    (ho : o < 8) (hn : n ≤ 8) :
    (A + o - s) / 4096 % 2 = 0 ∧ (A + o - s) % 4096 + n ≤ 4096 ∧
      (A + o - s) / 4096 / 2 * 4096 + (A + o - s) % 4096 + n ≤ len := by
  rw [show A + 8 - s = (A - s) + 8 by omega] at h1
  rw [show A + o - s = (A - s) + o by omega]
  exact frames_two h0 h1 ho hn

private theorem stack_two {A s o n len : Nat} {g : Bool} (hs : s ≤ A)
    (h0 : if g then (A - s) / 4096 % 2 = 0 ∧ (A - s) % 4096 + 8 ≤ 4096 ∧
      (A - s) / 4096 / 2 * 4096 + (A - s) % 4096 + 8 ≤ len else A - s + 8 ≤ len)
    (h1 : if g then (A + 8 - s) / 4096 % 2 = 0 ∧ (A + 8 - s) % 4096 + 8 ≤ 4096 ∧
      (A + 8 - s) / 4096 / 2 * 4096 + (A + 8 - s) % 4096 + 8 ≤ len else A + 8 - s + 8 ≤ len)
    (ho : o < 8) (hn : n ≤ 8) :
    if g then (A + o - s) / 4096 % 2 = 0 ∧ (A + o - s) % 4096 + n ≤ 4096 ∧
      (A + o - s) / 4096 / 2 * 4096 + (A + o - s) % 4096 + n ≤ len else A + o - s + n ≤ len := by
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1 ⊢
    omega
  · simp only [↓reduceIte] at h0 h1 ⊢
    exact frames_two' hs h0 h1 ho hn

/-- A mapped stack word ends below the heap. -/
private theorem stack_end {A len : Nat} {g : Bool} (hl : len < 2 ^ 32) (hg : g = true → len < 2 ^ 31)
    (h : 0x200000000 ≤ A ∧
      (if g then
        (A - 0x200000000) / 4096 % 2 = 0 ∧ (A - 0x200000000) % 4096 + 8 ≤ 4096 ∧
          (A - 0x200000000) / 4096 / 2 * 4096 + (A - 0x200000000) % 4096 + 8 ≤ len
      else A - 0x200000000 + 8 ≤ len)) : A + 8 < 0x300000000 := by
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    omega
  · have hg := hg rfl
    simp only [↓reduceIte] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    obtain ⟨u, rfl⟩ : ∃ u, A = 0x200000000 + u := ⟨A - 0x200000000, by omega⟩
    rw [Nat.add_sub_cancel_left] at h1 h2 h3
    omega

private theorem ramOk_iff (cfg : Cfg) (va : BitVec 64) (n : Nat) :
    ramOk cfg va n = true ↔
      ((0x200000000 ≤ va.toNat ∧
        (if cfg.gaps then
          (va.toNat - 0x200000000) / 4096 % 2 = 0 ∧ (va.toNat - 0x200000000) % 4096 + n ≤ 4096 ∧
            (va.toNat - 0x200000000) / 4096 / 2 * 4096 + (va.toNat - 0x200000000) % 4096 + n ≤ cfg.stackLen.toNat
        else va.toNat - 0x200000000 + n ≤ cfg.stackLen.toNat)) ∨
      (0x400000000 ≤ va.toNat ∧ va.toNat - 0x400000000 + n ≤ cfg.inputLen.toNat)) ∨
      (0x300000000 ≤ va.toNat ∧ va.toNat - 0x300000000 + n ≤ cfg.heapLen.toNat) := by
  unfold ramOk
  rw [Bool.or_eq_true, Bool.or_eq_true, inStack_iff, inRegion_iff, inRegion_iff]
  rfl

/-- **The bounds.** Where the touched words are the dictionary's and the lane's length check holds
for a tagged one, the access is mapped. Region lengths below `2^32`, and a stack with gaps below
`2^31`, keep an access from passing out of one region into the next. -/
theorem split_ramOk {cfg : Cfg} {va t0 t1 : BitVec 64} {w : MemWidth} (hsl : cfg.stackLen.toNat < 2 ^ 32)
    (hgl : cfg.gaps = true → cfg.stackLen.toNat < 2 ^ 31) (hhl : cfg.heapLen.toNat < 2 ^ 32) (h0 : WordMapped cfg (alignW va) t0)
    (h1 : Crosses va w → WordMapped cfg (alignW va + 8#64) t1)
    (hend : t0 ≠ 0#64 ∨ (Crosses va w ∧ t1 ≠ 0#64) →
      (va - inputBase + BitVec.ofNat 64 (w.bytes - 1)).toNat < cfg.inputLen.toNat) :
    ramOk cfg va w.bytes = true := by
  have hw : 1 ≤ w.bytes ∧ w.bytes ≤ 8 := by cases w <;> decide
  have hA := alignW_toNat va
  have h7 := and7_toNat va
  have hv := va.isLt
  have hib : inputBase.toNat = 0x400000000 := rfl
  have hhb : heapBase.toNat = 0x300000000 := rfl
  have tagged : 0x400000000 ≤ va.toNat → (va - inputBase + BitVec.ofNat 64 (w.bytes - 1)).toNat < cfg.inputLen.toNat →
      ramOk cfg va w.bytes = true := fun hb hlt => by
    have he : (BitVec.ofNat 64 (w.bytes - 1)).toNat = w.bytes - 1 := by rw [BitVec.toNat_ofNat]; omega
    have := (input_end va (BitVec.ofNat 64 (w.bytes - 1)) cfg.inputLen (by omega) hb).1 hlt
    rw [he, show w.bytes - 1 + 1 = w.bytes by omega] at this
    simp [ramOk, this]
  rcases h0 with ⟨_, m0⟩ | ⟨ht, hb, _⟩
  · by_cases hc : Crosses va w
    · have hc' : 8 < (va &&& 7#64).toNat + w.bytes := hc
      have hv' : va.toNat = (alignW va).toNat + (va &&& 7#64).toNat := by omega
      have ho : (va &&& 7#64).toNat < 8 := by omega
      have hA8 : (alignW va + 8#64).toNat = ((alignW va).toNat + 8) % 2 ^ 64 := by rw [BitVec.toNat_add]; rfl
      have hAl := (alignW va).isLt
      have m0 := (ramOk_iff _ _ _).1 m0
      clear hA h7 hv hib hhb
      rcases h1 hc with ⟨_, m1⟩ | ⟨ht, hb1, _⟩
      · have m1 := (ramOk_iff _ _ _).1 m1
        have hA8 : (alignW va + 8#64).toNat = (alignW va).toNat + 8 := by
          rw [hA8]
          rcases m1 with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> omega
        refine (ramOk_iff _ _ _).2 ?_
        rw [hv']
        rw [hA8] at m1
        clear h1 hend tagged hc hv'
        generalize (alignW va).toNat = A at *
        generalize (va &&& 7#64).toNat = o at *
        rcases m0 with (m0 | m0) | m0
        · have e0 := stack_end hsl hgl m0
          rcases m1 with (m1 | m1) | m1
          · exact .inl (.inl ⟨by omega, stack_two (s := 0x200000000) m0.1 m0.2 m1.2 ho hw.2⟩)
          · omega
          · omega
        · rcases m1 with (m1 | m1) | m1
          · have e1 := stack_end hsl hgl m1; omega
          · exact .inl (.inr (region_two m0 m1.2 ho hw.2))
          · omega
        · rcases m1 with (m1 | m1) | m1
          · have e1 := stack_end hsl hgl m1; omega
          · omega
          · exact .inr (region_two m0 m1.2 ho hw.2)
      · refine tagged ?_ (hend (.inr ⟨hc, ht⟩))
        have hb1' : 0x400000000 ≤ (alignW va + 8#64).toNat := hb1
        rw [hA8] at hb1'
        rcases m0 with (m0 | m0) | m0
        · have e0 := stack_end hsl hgl m0; omega
        · omega
        · omega
    · have hc' : ¬ 8 < (va &&& 7#64).toNat + w.bytes := hc
      exact ramOk_sub (A := alignW va) (by omega) (by omega) (by omega) m0
  · have hb' : inputBase.toNat ≤ (alignW va).toNat := hb
    exact tagged (by omega) (hend (.inl ht))

/-- The byte memory after the lane's records: each touched word set to its record's `after`. -/
def afterWords (mem : Heap) (x : In) (w : MemWidth) (m : Bytes) : Bytes :=
  let va := memVa x
  let m1 := writeLE m (alignW va) 8 (mem x.opPtr).2
  if Crosses va w then writeLE m1 (alignW va + 8#64) 8 (mem (x.opPtr + 2#64)).2 else m1

/-- **`R_13` is the word machine's load and store.** `m` is the byte memory before the
instruction: an access's `old` is the word it holds there (`h0`, `h1`). -/
theorem split_sem {mem : Heap} {x : In} {w : MemWidth} {ret : BitVec 64} {log : List (Query × Reply)}
    {cfg : Cfg} {m : Bytes} (ro : Bytes) (hs : SplitSpec mem x w ret log)
    (hsl : cfg.stackLen.toNat < 2 ^ 32) (hgl : cfg.gaps = true → cfg.stackLen.toNat < 2 ^ 31) (hhl : cfg.heapLen.toNat < 2 ^ 32)
    (hil : (mem (sbpfCfgCell + 2#64)).2 = cfg.inputLen)
    (hm0 : WordMapped cfg (alignW (memVa x)) (recTag mem x.opPtr))
    (hm1 : Crosses (memVa x) w → WordMapped cfg (alignW (memVa x) + 8#64) (recTag mem (x.opPtr + 2#64)))
    (h0 : ∀ old after, Access mem (memRecBase mem x) x.opPtr
      (alignW (memVa x) ^^^ recTag mem x.opPtr) old after → readLE m (alignW (memVa x)) 8 = old)
    (h1 : Crosses (memVa x) w → ∀ old after, Access mem (memRecBase mem x) (x.opPtr + 2#64)
      ((alignW (memVa x) + 8#64) ^^^ recTag mem (x.opPtr + 2#64)) old after →
        readLE m (alignW (memVa x) + 8#64) 8 = old) :
    let next := fun regs => StepsTo x (x.cell + 1#64) (x.units + tick) regs
      (x.opPtr + if Crosses (memVa x) w then 4#64 else 2#64) x.frame ret log
    if x.d.getLsbD 17 then
      store cfg m w (memVa x) (x.opd 10) = some (afterWords mem x w m) ∧ next x.regs
    else afterWords mem x w m = m ∧
      ∃ v, load cfg m ro w (memVa x) = some v ∧ next (fun i => if i = x.idx 10 then v else x.regs i) := by
  obtain ⟨old0, old1, after0, after1, _, acc0, acc1, hend, ha0, ha1, hst⟩ := hs
  rw [hil] at hend
  have hram := split_ramOk hsl hgl hhl hm0 hm1 hend
  have r0 := h0 _ _ acc0
  have r1 := fun hc => h1 hc _ _ (acc1 hc)
  have hw : (BitVec.ofNat 64 w.bytes).toNat = w.bytes := by cases w <;> rfl
  have hw8 : (BitVec.ofNat 64 w.bytes).toNat ≤ 8 := by cases w <;> decide
  have e0 : (mem x.opPtr).2 = after0 := by rw [acc0.1]
  have e1 : Crosses (memVa x) w → (mem (x.opPtr + 2#64)).2 = after1 := fun hc => by rw [(acc1 hc).1]
  dsimp only
  cases hd : x.d.getLsbD 17
  · simp only [hd, Bool.false_eq_true, ↓reduceIte, true_and] at ha0 ha1 hst ⊢
    refine ⟨?_, _, ?_, hst⟩
    · unfold afterWords
      dsimp only
      rw [e0, ha0, ← r0, writeLE_same]
      by_cases hc : Crosses (memVa x) w
      · rw [ite_eq_left hc, e1 hc, ha1 hc, ← r1 hc, writeLE_same]
      · rw [ite_eq_right hc]
    · unfold load
      rw [ite_eq_left hram, split_load m (memVa x) _ old0 old1 hw8 r0
        (fun hc => r1 (by unfold Crosses; rwa [hw] at hc)), hw]
  · simp only [hd, ↓reduceIte, Bool.true_eq_false, false_and] at ha0 ha1 hst ⊢
    refine ⟨?_, hst⟩
    unfold store afterWords
    dsimp only
    rw [ite_eq_left hram, e0, ha0]
    congr 1
    by_cases hc : Crosses (memVa x) w
    · rw [ite_eq_left hc, e1 hc, ha1 hc,
        split_store_two m _ _ _ old0 old1 hw8 (by rw [hw]; exact hc) r0 (r1 hc), hw]
    · rw [ite_eq_right hc, split_store_one m _ _ _ old0 old1 (by rw [hw]; exact Nat.le_of_not_lt hc) r0, hw]

open PanZk.Zkvm.SbpfWordSem (Insn Sys sext16 sext32 zext32)

/-- **`R_13` runs the word machine's loads and stores at any alignment.** From inputs that stand for
`s`, at a slot that holds the load or store `i`, a lane that does not trap makes one record access,
or two where the access crosses into the next word. When those records are the memory's (`hmem0`,
`hmem1`: the word is one the dictionary maps and `old` is its value), the lane takes
`SbpfWordSem.exec`'s step: it steps to inputs that stand for the next state, whose memory is `s.mem`
with each record's `after` in its word. `hsl`, `hgl` and `hhl` are what `R_0` checks of the region
lengths. -/
theorem split_exec {mem : Heap} {sponge : SpongeRel} {cfg : Cfg} {loc : Loc} {s : SbpfWordSem.St} {i : Insn}
    {w : MemWidth} {st : Bool} (ro : Bytes) (sys : Sys) (x : In) (fuel : BitVec 64) (rs : List Reply)
    (hs : StAt mem cfg loc x s)
    (hnext : s.pc + 1#64 < cfg.numSlots → loc.At (x.cell + 1#64) (s.pc + 1#64)) (hcu : s.cu.toNat + 1 < 2 ^ 32) (hk : memKind i = some (w, st)) (hi : MemAt cfg x s i)
    (hsl : cfg.stackLen.toNat < 2 ^ 32) (hgl : cfg.gaps = true → cfg.stackLen.toNat < 2 ^ 31)
    (hhl : cfg.heapLen.toNat < 2 ^ 32) (hil : (mem (sbpfCfgCell + 2#64)).2 = cfg.inputLen)
    (hmem0 : ∀ old after, Access mem (memRecBase mem x) x.opPtr (alignW (memVa x) ^^^ recTag mem x.opPtr) old after →
      WordMapped cfg (alignW (memVa x)) (recTag mem x.opPtr) ∧ readLE s.mem (alignW (memVa x)) 8 = old)
    (hmem1 : Crosses (memVa x) w → ∀ old after, Access mem (memRecBase mem x) (x.opPtr + 2#64)
        ((alignW (memVa x) + 8#64) ^^^ recTag mem (x.opPtr + 2#64)) old after →
      WordMapped cfg (alignW (memVa x) + 8#64) (recTag mem (x.opPtr + 2#64)) ∧
        readLE s.mem (alignW (memVa x) + 8#64) 8 = old)
    (hok : (evalSrc (src rMemSplit "sbpf_mem_split" memSplitProg) x.cell x.units fuel x.carry rs).status = 0#64)
    (hlog : ∀ q ∈ (evalSrc (src rMemSplit "sbpf_mem_split" memSplitProg) x.cell x.units fuel x.carry rs).log,
      ReplyOk mem sponge q) :
    let out := evalSrc (src rMemSplit "sbpf_mem_split" memSplitProg) x.cell x.units fuel x.carry rs
    ∃ (s' : SbpfWordSem.St) (x' : In),
      SbpfWordSem.exec cfg ro sys i s = some (.cont s') ∧ StAt mem cfg loc x' s' ∧
      (∃ old after, Access mem (memRecBase mem x) x.opPtr (alignW (memVa x) ^^^ recTag mem x.opPtr) old after) ∧
      (Crosses (memVa x) w → ∃ old after, Access mem (memRecBase mem x) (x.opPtr + 2#64)
        ((alignW (memVa x) + 8#64) ^^^ recTag mem (x.opPtr + 2#64)) old after) ∧
      s'.mem = afterWords mem x w s.mem ∧ x'.cfg = x.cfg ∧
      x'.opPtr = x.opPtr + (if Crosses (memVa x) w then 4#64 else 2#64) ∧ x'.units = x.units + tick ∧
      StepsTo x x'.cell x'.units x'.regs x'.opPtr x'.frame out.ret out.log := by
  obtain ⟨hf, hpc, hi⟩ := hi
  obtain ⟨f14, f15, f16, f17⟩ := mem_flags cfg.ver hk
  rw [← hf 14 (by decide) (by decide)] at f14
  rw [← hf 15 (by decide) (by decide)] at f15
  rw [← hf 16 (by decide) (by decide)] at f16
  rw [← hf 17 (by decide) (by decide)] at f17
  have hw : WidthAt x.d w := .of_bits f14 f15 f16
  have hidx : x.idx 6 ≤ 11 ∧ x.idx 10 ≤ 11 ∧ (x.d.getLsbD 17 = false → x.idx 10 ≤ 10) := by
    rw [f17]
    cases i <;> simp only [memKind, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hk <;> obtain ⟨rfl, rfl⟩ := hk <;>
      refine ⟨by omega, by omega, fun h => ?_⟩ <;> first | exact absurd h (by decide) | omega
  have hl := split_lane x w fuel rs hidx.1 hidx.2.1 hidx.2.2 hw hok hlog
  dsimp only
  generalize (evalSrc (src rMemSplit "sbpf_mem_split" memSplitProg) x.cell x.units fuel x.carry rs).ret = ret at hl ⊢
  generalize (evalSrc (src rMemSplit "sbpf_mem_split" memSplitProg) x.cell x.units fuel x.carry rs).log = log at hl ⊢
  obtain ⟨o0, o1, n0, n1, hge, acc0, acc1, hrest⟩ := id hl
  have hsem := split_sem ro hl hsl hgl hhl hil (hmem0 _ _ acc0).1 (fun hc => (hmem1 hc _ _ (acc1 hc)).1)
    (fun a b h => (hmem0 a b h).2) (fun hc a b h => (hmem1 hc a b h).2)
  dsimp only at hsem
  rw [f17] at hsem
  have hu : zext32 (x.units + tick) = s.cu + 1#64 := by rw [units_tick (by rw [hs.units]; exact hcu), hs.units]
  have hcell := hnext hpc
  have hreg : ∀ at_ r, x.idx at_ = r → r ≤ 10 → x.opd at_ = s.regs r := fun at_ r h hr => by
    unfold In.opd; rw [h, ite_eq_right (by omega), hs.regs r (by omega)]
  -- The next state's inputs, for any registers and memory the lane's step leaves.
  have next : ∀ (r r' : Nat → BitVec 64) (m' : Bytes), (∀ j < 11, r j = r' j) →
      StAt mem cfg loc { x with cell := x.cell + 1#64, units := x.units + tick, regs := r,
                                opPtr := x.opPtr + (if Crosses (memVa x) w then 4#64 else 2#64) }
        { s with regs := r', cu := s.cu + 1#64, mem := m', pc := s.pc + 1#64 } := fun r r' m' hr =>
    { regs := hr, units := hu, cell := hcell, pc := hpc, frames := hs.frames, slots := hs.slots, text := hs.text,
      bound := hs.bound }
  have a0 := (⟨o0, n0, acc0⟩ : ∃ old after, Access mem (memRecBase mem x) x.opPtr
    (alignW (memVa x) ^^^ recTag mem x.opPtr) old after)
  have a1 := fun (hc : Crosses (memVa x) w) => (⟨o1, n1, acc1 hc⟩ : ∃ old after, Access mem (memRecBase mem x) (x.opPtr + 2#64)
    ((alignW (memVa x) + 8#64) ^^^ recTag mem (x.opPtr + 2#64)) old after)
  cases i <;> simp only [memKind, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hk <;> obtain ⟨rfl, rfl⟩ := hk
  · rename_i w dst sr off
    obtain ⟨ho, h6, h6', h10, h10'⟩ := hi
    have hva : memVa x = s.regs sr + sext16 off := by unfold memVa; rw [ho, hreg 6 sr h6 h6']
    rw [ite_eq_right (by decide)] at hsem
    obtain ⟨hm, v, hv, hst⟩ := hsem
    refine ⟨_, _, ?_, next (fun j => if j = x.idx 10 then v else x.regs j) (fun j => if j = dst then v else s.regs j)
      s.mem ?_, a0, a1, hm.symm, rfl, rfl, rfl, hst⟩
    · show ((load cfg s.mem ro w (s.regs sr + sext16 off)).map _) = _
      rw [← hva, hv]
      rfl
    · intro j hj
      rw [h10, hs.regs j hj]
  · rename_i w dst sr off
    obtain ⟨ho, h6, h6', h10, h10'⟩ := hi
    have hva : memVa x = s.regs dst + sext16 off := by unfold memVa; rw [ho, hreg 6 dst h6 h6']
    rw [ite_eq_left rfl, hreg 10 sr h10 h10'] at hsem
    refine ⟨_, _, ?_, next x.regs s.regs (afterWords mem x w s.mem) hs.regs, a0, a1, rfl, rfl, rfl, rfl, hsem.2⟩
    show ((store cfg s.mem w (s.regs dst + sext16 off) (s.regs sr)).map _) = _
    rw [← hva, hsem.1]
    rfl
  · rename_i w dst off imm
    obtain ⟨ho, h6, h6', h10, himm⟩ := hi
    have hva : memVa x = s.regs dst + sext16 off := by unfold memVa; rw [ho, hreg 6 dst h6 h6']
    have hv : x.opd 10 = sext32 imm := by unfold In.opd; rw [ite_eq_left h10, himm]
    rw [ite_eq_left rfl, hv] at hsem
    refine ⟨_, _, ?_, next x.regs s.regs (afterWords mem x w s.mem) hs.regs, a0, a1, rfl, rfl, rfl, rfl, hsem.2⟩
    show ((store cfg s.mem w (s.regs dst + sext16 off) (sext32 imm)).map _) = _
    rw [← hva, hsem.1]
    rfl

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.split_lane
  PanZk.Zkvm.SbpfChipletSound.split_load
  PanZk.Zkvm.SbpfChipletSound.split_store_one
  PanZk.Zkvm.SbpfChipletSound.split_store_two
  PanZk.Zkvm.SbpfChipletSound.input_end
  PanZk.Zkvm.SbpfChipletSound.split_ramOk
  PanZk.Zkvm.SbpfChipletSound.split_sem
  PanZk.Zkvm.SbpfChipletSound.split_exec
