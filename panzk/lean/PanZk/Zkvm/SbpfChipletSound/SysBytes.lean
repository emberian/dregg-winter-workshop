-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.SysCommon
import PanZk.Zkvm.SbpfChipletSound.Ram

/-!
# `PanZk.Zkvm.SbpfChipletSound.SysBytes`: what the words of a syscall lane say of the bytes

`window_ram`, `window_ro`: the window a lane read holds the operand's bytes. `store_step`: the word a
copy lane wrote is that of the memory with the chunk copied. `mapped_range`: a range all of whose
bytes are mapped lies in one region.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfWordSem (Bytes Cfg Word readLE getLsbD_readLE bitOff bitOff_eq alignW alignW_toNat alignW_add and7_toNat ramOk
  inputBase byteOf blit window window_eq_turn turn splice spanMask getLsbD_spanMask getLsbD_turn_sub patBytes)

set_option autoImplicit false

/-! ## Mapped ranges -/

/-- Every byte of the range is writable memory. -/
def Mapped (cfg : Cfg) (va : Word) (n : Nat) : Prop := ∀ k < n, ramOk cfg (va + BitVec.ofNat 64 k) 1 = true

theorem stackB : SbpfWordSem.stackBase.toNat = 0x200000000 := rfl
theorem heapB : SbpfWordSem.heapBase.toNat = 0x300000000 := rfl
theorem inputB : inputBase.toNat = 0x400000000 := rfl

/-- `ramOk` in numbers. -/
theorem ramOk_nat (cfg : Cfg) (va : Word) (n : Nat) : ramOk cfg va n = true ↔
    (if cfg.gaps then 0x200000000 ≤ va.toNat ∧ (va.toNat - 0x200000000) / 4096 % 2 = 0 ∧
        (va.toNat - 0x200000000) % 4096 + n ≤ 4096 ∧
        (va.toNat - 0x200000000) / 4096 / 2 * 4096 + (va.toNat - 0x200000000) % 4096 + n ≤ cfg.stackLen.toNat
      else 0x200000000 ≤ va.toNat ∧ va.toNat - 0x200000000 + n ≤ cfg.stackLen.toNat) ∨
    (0x400000000 ≤ va.toNat ∧ va.toNat - 0x400000000 + n ≤ cfg.inputLen.toNat) ∨
    (0x300000000 ≤ va.toNat ∧ va.toNat - 0x300000000 + n ≤ cfg.heapLen.toNat) := by
  have flat : ∀ (base : Word) (len b : Nat), base.toNat = b → (SbpfWordSem.inRegion base len va n = true ↔
      b ≤ va.toNat ∧ va.toNat - b + n ≤ len) := by
    intro base len b hb
    have := va.isLt; have := base.isLt
    simp only [SbpfWordSem.inRegion, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_sub, hb]
    omega
  unfold ramOk
  rw [Bool.or_eq_true, Bool.or_eq_true, flat _ _ _ inputB, flat _ _ _ heapB, or_assoc]
  refine or_congr ?_ Iff.rfl
  unfold SbpfWordSem.inStack
  cases cfg.gaps
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact flat _ _ _ stackB
  · simp only [↓reduceIte]
    rw [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, stackB]
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    unfold SbpfWordSem.frameSize
    have := va.isLt
    constructor
    · intro ⟨h, h2⟩
      have e : (va - SbpfWordSem.stackBase).toNat = va.toNat - 0x200000000 := by
        rw [BitVec.toNat_sub, stackB]; omega
      rw [e] at h2
      exact ⟨h, h2.1.1, h2.1.2, h2.2⟩
    · intro ⟨h, h2, h3, h4⟩
      have e : (va - SbpfWordSem.stackBase).toNat = va.toNat - 0x200000000 := by
        rw [BitVec.toNat_sub, stackB]; omega
      rw [e]
      exact ⟨h, ⟨h2, h3⟩, h4⟩

theorem ramOk_lt {cfg : Cfg} (hf : Fits cfg) {va : Word} {n : Nat} (hn : 0 < n) (h : ramOk cfg va n = true) :
    0x200000000 ≤ va.toNat ∧ va.toNat + n ≤ 0x500000000 := by
  rw [ramOk_nat] at h
  have := hf.stack; have := hf.heap; have := hf.input; have hg := hf.gapped
  rcases h with h | h | h
  · split at h
    · rename_i g; have := hg g; omega
    · omega
  · omega
  · omega

/-- **A range of mapped bytes is one access.** -/
theorem mapped_range {cfg : Cfg} (hf : Fits cfg) {va : Word} : ∀ {n : Nat}, 0 < n → Mapped cfg va n → ramOk cfg va n = true
  | 1, _, h => by have := h 0 (by omega); rwa [show va + BitVec.ofNat 64 0 = va from BitVec.add_zero va] at this
  | n + 2, _, h => by
    have ih := mapped_range hf (n := n + 1) (by omega) fun k hk => h k (by omega)
    have hl := h (n + 1) (by omega)
    have hb := ramOk_lt hf (by omega) ih
    have e : (va + BitVec.ofNat 64 (n + 1)).toNat = va.toNat + (n + 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [ramOk_nat, e] at hl
    rw [ramOk_nat] at ih ⊢
    have := hf.stack; have := hf.heap; have := hf.input; have hg := hf.gapped
    generalize va.toNat = a at *
    cases hc : cfg.gaps
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at ih hl ⊢
      omega
    · have := hg hc
      simp only [hc, ↓reduceIte] at ih hl ⊢
      omega

/-! ## Words of the table -/

theorem key_word {key a : Word} (h : key >>> 1 = alignW a >>> 1) : alignW key = alignW a := by
  have h := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, alignW_toNat] at h
  apply BitVec.eq_of_toNat_eq
  rw [alignW_toNat, alignW_toNat]
  omega

theorem word_byte (a : Word) {k : Nat} (hk : k < 8) : (alignW a + BitVec.ofNat 64 k).toNat = a.toNat / 8 * 8 + k :=
  alignW_byte a hk

/-- The mapped bytes of a touched word. -/
theorem key_byte {cfg : Cfg} (hf : Fits cfg) {key : Word} (h : KeyOk cfg key) {k : Nat} (hk : k < keyLen cfg key) :
    ramOk cfg (alignW key + BitVec.ofNat 64 k) 1 = true := by
  have h8 := keyLen_le h
  have hk8 : k < 8 := by omega
  have hw := word_byte key hk8
  have ha := alignW_toNat key
  unfold KeyOk at h
  unfold keyLen at hk
  split at h
  · rename_i hb
    rw [ite_eq_left hb, inputB] at hk
    rw [inputB] at h
    rw [ramOk_nat, hw]
    omega
  · obtain ⟨h1, h2⟩ := h
    refine ramOk_sub (by decide) ?_ ?_ h2
    · rw [hw]; have := congrArg BitVec.toNat h1; omega
    · rw [hw]; have := congrArg BitVec.toNat h1; omega

/-- The end of the input as the lanes carry it. -/
def IsEnd (cfg : Cfg) (fin : Word) : Prop := fin.toNat = 0x400000000 + cfg.inputLen.toNat

/-- The bytes of a touched word up to `last`, which is before the end of the input if the word is
the last one. -/
theorem key_upto {cfg : Cfg} {fin last key a : Word} (he : alignW key = alignW a) (hfin : IsEnd cfg fin)
    (ht : key.getLsbD 0 = true → last.toNat < fin.toNat) {k : Nat} (h8 : k < 8) (hl : a.toNat / 8 * 8 + k ≤ last.toNat) :
    k < keyLen cfg key := by
  unfold keyLen
  split
  · rename_i hb
    have := ht hb
    rw [hfin] at this
    rw [he, alignW_toNat, inputB]
    omega
  · exact h8

theorem keyOk_lt {cfg : Cfg} (hf : Fits cfg) {key : Word} (h : KeyOk cfg key) : key.toNat + 8 ≤ 0x500000008 := by
  unfold KeyOk at h
  have hi := hf.input
  split at h
  · rw [inputB] at h
    have := congrArg BitVec.toNat h.2.1
    rw [BitVec.toNat_add] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have := (ramOk_lt hf (by decide) h.2).2; omega

/-! ## Bytes of words -/

theorem getLsbD_byteOf (w : Word) (i : Nat) {j : Nat} (hj : j < 8) : (byteOf w i).getLsbD j = w.getLsbD (8 * i + j) := by
  rw [byteOf, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp [hj]

theorem byteOf_readLE (m : Bytes) (a : Word) {k : Nat} (hk : k < 8) : byteOf (readLE m a 8) k = m (a + BitVec.ofNat 64 k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_byteOf _ _ hj, getLsbD_readLE, show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega]
  simp [show 8 * k + j < 64 by omega]

theorem byteOf_window (lo hi a : Word) {k : Nat} (hk : k < 8) :
    byteOf (window lo hi a) k =
      if a.toNat % 8 + k < 8 then byteOf lo (a.toNat % 8 + k) else byteOf hi (a.toNat % 8 + k - 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_byteOf _ _ hj]
  simp only [window, bitOff_eq, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  split
  · rw [getLsbD_byteOf _ _ hj, show 8 * (a.toNat % 8) + (8 * k + j) = 8 * (a.toNat % 8 + k) + j by omega]
    simp [show 8 * k + j < 64 - 8 * (a.toNat % 8) by omega]
  · rw [getLsbD_byteOf _ _ hj, BitVec.getLsbD_of_ge lo _ (by omega),
      show 8 * k + j - (64 - 8 * (a.toNat % 8)) = 8 * (a.toNat % 8 + k - 8) + j by omega]
    simp [show ¬ 8 * k + j < 64 - 8 * (a.toNat % 8) by omega, show 8 * k + j < 64 by omega]

theorem crosses_iff (cs t1 : Word) (h : t1.toNat ≤ 7) : crosses cs t1 = decide (8 ≤ cs.toNat % 8 + t1.toNat) := by
  unfold crosses
  have h1 : ∀ x : Word, x.getLsbD 3 = decide (x.toNat / 8 % 2 = 1) := getLsbD_three
  rw [BitVec.getLsbD_xor, h1, h1, BitVec.toNat_add]
  have := cs.isLt
  by_cases p : 8 ≤ cs.toNat % 8 + t1.toNat
  · by_cases q : cs.toNat / 8 % 2 = 1
    · simp [p, q, show ¬ (cs.toNat + t1.toNat) % 2 ^ 64 / 8 % 2 = 1 by omega]
    · simp [p, q, show (cs.toNat + t1.toNat) % 2 ^ 64 / 8 % 2 = 1 by omega]
  · by_cases q : cs.toNat / 8 % 2 = 1
    · simp [p, q, show (cs.toNat + t1.toNat) % 2 ^ 64 / 8 % 2 = 1 by omega]
    · simp [p, q, show ¬ (cs.toNat + t1.toNat) % 2 ^ 64 / 8 % 2 = 1 by omega]

/-- Address `cs + j` in the words of `cs` and after it. -/
theorem addr_split (cs : Word) {j : Nat} (hj : j < 8) :
    cs + BitVec.ofNat 64 j = if cs.toNat % 8 + j < 8 then alignW cs + BitVec.ofNat 64 (cs.toNat % 8 + j)
      else alignW cs + 8#64 + BitVec.ofNat 64 (cs.toNat % 8 + j - 8) := by
  have := cs.isLt
  have ha := alignW_toNat cs
  split <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ha] <;> omega

/-! ## A window's bytes -/

variable {mem : Heap} {cfg : Cfg} {m₀ : Bytes} {recBase own fin : Word}

theorem oneRead {a last v : Word} {m : Bytes} (hf : Fits cfg) (hfin : IsEnd cfg fin) (hr : RamAt mem cfg m₀ recBase own m)
    (h : OneRead mem recBase own (alignW a) fin last v) :
    RamAt mem cfg m₀ recBase (own + 2#64) m ∧ a.toNat ≤ 0x500000008 ∧
      ∀ k < 8, a.toNat / 8 * 8 + k ≤ last.toNat →
        byteOf v k = m (alignW a + BitVec.ofNat 64 k) ∧ ramOk cfg (alignW a + BitVec.ofNat 64 k) 1 = true := by
  obtain ⟨key, h1, h2, h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := hr.read hf h1
  have he := key_word h2
  refine ⟨k3, ?_, fun k hk hl => ?_⟩
  · have := keyOk_lt hf k1
    have := congrArg BitVec.toNat he
    rw [alignW_toNat, alignW_toNat] at this
    omega
  · have hlen := key_upto he hfin h3 hk hl
    exact ⟨by rw [← he]; exact k2 k hlen, by rw [← he]; exact key_byte hf k1 hlen⟩

theorem alignW_idem8 (a : Word) : alignW (alignW a + 8#64) = alignW a + 8#64 := by
  rw [alignW_next, SbpfWordSem.alignW, SbpfWordSem.alignW, BitVec.and_assoc, BitVec.and_self]

/-- **A window of RAM.** -/
theorem window_ram {roBase cs t1 z : Word} {m : Bytes} (hf : Fits cfg) (hfin : IsEnd cfg fin)
    (hr : RamAt mem cfg m₀ recBase own m) (ht : t1.toNat ≤ 7) (h : WindowIs mem true recBase own roBase fin cs t1 z) :
    RamAt mem cfg m₀ recBase (own + windowRecs true cs t1) m ∧ ∃ lo hi : Word, z = splice lo hi cs ∧
      ∀ j ≤ t1.toNat, byteOf (window lo hi cs) j = m (cs + BitVec.ofNat 64 j) ∧
        ramOk cfg (cs + BitVec.ofNat 64 j) 1 = true := by
  obtain ⟨lo, hi, hz, h⟩ := h
  simp only [↓reduceIte] at h
  obtain ⟨h0, h1⟩ := h
  obtain ⟨r0, b0, v0⟩ := oneRead hf hfin hr h0
  have hlast : (cs + t1).toNat = cs.toNat + t1.toNat := by rw [BitVec.toNat_add]; omega
  rw [crosses_iff cs t1 ht] at h1
  have hsecond : 8 ≤ cs.toNat % 8 + t1.toNat → RamAt mem cfg m₀ recBase (own + 2#64 + 2#64) m ∧ ∀ k < 8,
      cs.toNat / 8 * 8 + 8 + k ≤ cs.toNat + t1.toNat →
        byteOf hi k = m (alignW cs + 8#64 + BitVec.ofNat 64 k) ∧
          ramOk cfg (alignW cs + 8#64 + BitVec.ofNat 64 k) 1 = true := by
    intro hx
    have h1 := h1 (by simp [hx])
    rw [← alignW_idem8] at h1
    obtain ⟨r1, _, v1⟩ := oneRead hf hfin r0 h1
    refine ⟨r1, fun k hk hl => ?_⟩
    have := v1 k hk (by
      rw [hlast, BitVec.toNat_add, alignW_toNat]
      simp only [BitVec.toNat_ofNat]
      omega)
    rwa [alignW_idem8] at this
  refine ⟨?_, lo, hi, hz, fun j hj => ?_⟩
  · unfold windowRecs
    simp only [↓reduceIte, crosses_iff cs t1 ht, decide_eq_true_eq]
    split
    · rename_i hx
      have := (hsecond hx).1
      rwa [show own + 2#64 + 2#64 = own + 4#64 by rw [BitVec.add_assoc]; rfl] at this
    · exact r0
  · rw [byteOf_window _ _ _ (by omega), addr_split cs (by omega)]
    split
    · exact v0 _ (by omega) (by omega)
    · exact (hsecond (by omega)).2 _ (by omega) (by omega)

/-- **A window of the read-only data.** -/
theorem window_ro {roBase cs t1 z : Word} (ht : t1.toNat ≤ 7) (h : WindowIs mem false recBase own roBase fin cs t1 z) :
    ∃ lo hi : Word, z = splice lo hi cs ∧
      ∀ j ≤ t1.toNat, byteOf (window lo hi cs) j = arenaBytes mem roBase (cs + BitVec.ofNat 64 j) := by
  obtain ⟨lo, hi, hz, h⟩ := h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨h0, h1⟩ := h
  rw [crosses_iff cs t1 ht] at h1
  refine ⟨lo, hi, hz, fun j hj => ?_⟩
  rw [byteOf_window _ _ _ (by omega), addr_split cs (by omega)]
  split
  · rw [h0, ← arena_word, byteOf_readLE _ _ (by omega)]
  · rw [h1 (by simp; omega), ← arena_word, alignW_idem8, byteOf_readLE _ _ (by omega)]

/-! ## The written word -/

theorem want_byte (old y cd t1 : Word) (h : cd.toNat % 8 + t1.toNat ≤ 7) {k : Nat} (hk : k < 8) :
    byteOf (old ^^^ ((old ^^^ y) &&& spanMask cd (cd + t1))) k =
      if cd.toNat % 8 ≤ k ∧ k ≤ cd.toNat % 8 + t1.toNat then byteOf y k else byteOf old k := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_byteOf _ _ hj, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor,
    getLsbD_spanMask (by rw [and7_toNat]; exact h) (by omega), bitOff_eq]
  split
  · rw [getLsbD_byteOf _ _ hj]
    simp only [show 8 * (cd.toNat % 8) ≤ 8 * k + j ∧ 8 * k + j < 8 * (cd.toNat % 8) + 8 * (t1.toNat + 1) by omega,
      and_self, decide_true, Bool.and_true]
    cases old.getLsbD (8 * k + j) <;> cases y.getLsbD (8 * k + j) <;> rfl
  · rw [getLsbD_byteOf _ _ hj]
    simp only [show ¬ (8 * (cd.toNat % 8) ≤ 8 * k + j ∧ 8 * k + j < 8 * (cd.toNat % 8) + 8 * (t1.toNat + 1)) by omega,
      decide_false, Bool.and_false, Bool.xor_false]

/-- A turned window at the destination's positions. -/
theorem byteOf_turn {lo hi cs cd : Word} {j : Nat} (h : cd.toNat % 8 + j < 8) :
    byteOf (turn (cs - cd) (splice lo hi cs)) (cd.toNat % 8 + j) = byteOf (window lo hi cs) j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have hb := bitOff_eq cd
  rw [getLsbD_byteOf _ _ hi', getLsbD_byteOf _ _ hi', window_eq_turn, ← getLsbD_turn_sub cs cd _ (by omega), hb,
    show 8 * (cd.toNat % 8) + (8 * j + i) = 8 * (cd.toNat % 8 + j) + i by omega]

/-- **The store of a lane.** `y` has the bytes `rd` holds from `cs` at the positions of `cd` on. -/
theorem store_step {cd cs t1 key old y : Word} {m rd : Bytes} (hf : Fits cfg) (hfin : IsEnd cfg fin)
    (hr : RamAt mem cfg m₀ recBase own m) (h8 : cd.toNat % 8 + t1.toNat ≤ 7)
    (ha : Access mem recBase own key old (old ^^^ ((old ^^^ y) &&& spanMask cd (cd + t1))))
    (hk : key >>> 1 = alignW cd >>> 1) (ht : key.getLsbD 0 = true → (cd + t1).toNat < fin.toNat)
    (hy : ∀ j ≤ t1.toNat, byteOf y (cd.toNat % 8 + j) = rd (cs + BitVec.ofNat 64 j)) :
    RamAt mem cfg m₀ recBase (own + 2#64) (blit m rd cd cs (t1.toNat + 1)) ∧ Mapped cfg cd (t1.toNat + 1) := by
  obtain ⟨k1, k2, k3⟩ := hr.access hf ha
  have he := key_word hk
  have hw := congrArg BitVec.toNat he
  rw [alignW_toNat, alignW_toNat] at hw
  have hb := keyOk_lt hf k1
  have hlast : (cd + t1).toNat = cd.toNat + t1.toNat := by rw [BitVec.toNat_add]; omega
  constructor
  · refine k3 _ (fun a hne => ?_) (fun k hk' => ?_)
    · have : ¬ (a - cd).toNat < t1.toNat + 1 := by
        intro hlt
        apply hne
        rw [he]
        apply BitVec.eq_of_toNat_eq
        have := a.isLt
        rw [alignW_toNat, alignW_toNat]
        rw [BitVec.toNat_sub] at hlt
        omega
      simp only [blit, this, ↓reduceIte]
    · have hk8 : k < 8 := Nat.lt_of_lt_of_le hk' (keyLen_le k1)
      have hold := k2 k hk'
      have hword := word_byte cd hk8
      show byteOf _ k = _
      rw [want_byte _ _ _ _ h8 hk8, he]
      have hs : (alignW cd + BitVec.ofNat 64 k - cd).toNat = (2 ^ 64 - cd.toNat + (cd.toNat / 8 * 8 + k)) % 2 ^ 64 := by
        rw [BitVec.toNat_sub, hword]
      by_cases hin : cd.toNat % 8 ≤ k ∧ k ≤ cd.toNat % 8 + t1.toNat
      · obtain ⟨j, rfl⟩ : ∃ j, k = cd.toNat % 8 + j := ⟨k - cd.toNat % 8, by omega⟩
        have hd : (alignW cd + BitVec.ofNat 64 (cd.toNat % 8 + j) - cd) = BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq
          rw [hs, BitVec.toNat_ofNat]; omega
        have hj : (BitVec.ofNat 64 j).toNat < t1.toNat + 1 := by rw [BitVec.toNat_ofNat]; omega
        simp only [hin, and_self, ↓reduceIte, blit, hd, hj]
        exact hy j (by omega)
      · have hj : ¬ (alignW cd + BitVec.ofNat 64 k - cd).toNat < t1.toNat + 1 := by omega
        simp only [hin, ↓reduceIte, blit, hj]
        rw [← he]; exact hold
  · intro j hj
    have hkl := key_upto he hfin ht (k := cd.toNat % 8 + j) (by omega) (by omega)
    have := key_byte hf k1 hkl
    rw [he] at this
    rwa [addr_split cd (by omega), ite_eq_left (by omega)]

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.mapped_range
  PanZk.Zkvm.SbpfChipletSound.window_ram
  PanZk.Zkvm.SbpfChipletSound.window_ro
  PanZk.Zkvm.SbpfChipletSound.store_step
