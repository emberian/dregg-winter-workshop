import Trjitt.SvmSyscalls

/-!
# trjitt's UTF-8 check and Lean's

`sol_log_` succeeds only on valid UTF-8. trjitt's handler checks the slice
with its own byte table (`isValidUtf8Slice`, RFC 3629); `Svm` checks the
bytes it read with Lean's `ByteArray.validateUTF8`. `validateUTF8_of_slice`:
every slice trjitt accepts, Lean accepts.

The proof walks both checks one character at a time (`go_valid`): each of
trjitt's nine accepting byte patterns is, in Lean's terms, a first byte of the
same length (`parseFirstByte`, `utf8ByteSize`) whose code point passes
`verify₁` to `verify₄` (no overlong form, no surrogate, at most `0x10FFFF`).
The bit fields are read as arithmetic on byte values (`masks`, `asm₂` to
`asm₄`).
-/

namespace SolanaLift.Refine.Utf8
open Trjitt.SvmSyscalls
set_option autoImplicit false

theorem masks_lt : ∀ n, n < 256 →
    (UInt8.ofNat n &&& 0x80).toNat = n / 128 * 128 ∧ (UInt8.ofNat n &&& 0xc0).toNat = n / 64 * 64 ∧
    (UInt8.ofNat n &&& 0xe0).toNat = n / 32 * 32 ∧ (UInt8.ofNat n &&& 0xf0).toNat = n / 16 * 16 ∧
    (UInt8.ofNat n &&& 0xf8).toNat = n / 8 * 8 ∧ (UInt8.ofNat n &&& 0x3f).toNat = n % 64 ∧
    (UInt8.ofNat n &&& 0x1f).toNat = n % 32 ∧ (UInt8.ofNat n &&& 0x0f).toNat = n % 16 ∧
    (UInt8.ofNat n &&& 0x07).toNat = n % 8 := by decide +kernel

theorem masks (b : UInt8) :
    (b &&& 0x80).toNat = b.toNat / 128 * 128 ∧ (b &&& 0xc0).toNat = b.toNat / 64 * 64 ∧
    (b &&& 0xe0).toNat = b.toNat / 32 * 32 ∧ (b &&& 0xf0).toNat = b.toNat / 16 * 16 ∧
    (b &&& 0xf8).toNat = b.toNat / 8 * 8 ∧ (b &&& 0x3f).toNat = b.toNat % 64 ∧
    (b &&& 0x1f).toNat = b.toNat % 32 ∧ (b &&& 0x0f).toNat = b.toNat % 16 ∧
    (b &&& 0x07).toNat = b.toNat % 8 := by
  have := masks_lt b.toNat b.toNat_lt
  simpa using this

theorem or_low (a b k : Nat) (hb : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]

theorem asm₂ (w x : UInt8) :
    (ByteArray.utf8DecodeChar?.assemble₂Unchecked w x).toNat = w.toNat % 32 * 64 + x.toNat % 64 := by
  obtain ⟨-, -, -, -, -, -, w1, -, -⟩ := masks w
  obtain ⟨-, -, -, -, -, x3, -, -, -⟩ := masks x
  simp only [ByteArray.utf8DecodeChar?.assemble₂Unchecked, UInt32.toNat_or, UInt32.toNat_shiftLeft,
    UInt8.toNat_toUInt32, w1, x3, Nat.shiftLeft_eq]
  rw [show UInt32.toNat 6 % 32 = 6 from rfl, Nat.mod_eq_of_lt (by omega),
    or_low _ _ 6 (by omega)]

theorem asm₃ (w x y : UInt8) :
    (ByteArray.utf8DecodeChar?.assemble₃Unchecked w x y).toNat =
      w.toNat % 16 * 4096 + x.toNat % 64 * 64 + y.toNat % 64 := by
  obtain ⟨-, -, -, -, -, -, -, w1, -⟩ := masks w
  obtain ⟨-, -, -, -, -, x3, -, -, -⟩ := masks x
  obtain ⟨-, -, -, -, -, y3, -, -, -⟩ := masks y
  simp only [ByteArray.utf8DecodeChar?.assemble₃Unchecked, UInt32.toNat_or, UInt32.toNat_shiftLeft,
    UInt8.toNat_toUInt32, w1, x3, y3, Nat.shiftLeft_eq]
  rw [show UInt32.toNat 6 % 32 = 6 from rfl, show UInt32.toNat 12 % 32 = 12 from rfl,
    Nat.mod_eq_of_lt (a := w.toNat % 16 * 2 ^ 12) (by omega),
    Nat.mod_eq_of_lt (a := x.toNat % 64 * 2 ^ 6) (by omega), or_low _ _ 12 (by omega),
    show w.toNat % 16 * 2 ^ 12 + x.toNat % 64 * 2 ^ 6 = (w.toNat % 16 * 2 ^ 6 + x.toNat % 64) * 2 ^ 6 by omega,
    or_low _ _ 6 (by omega)]

theorem asm₄ (w x y z : UInt8) :
    (ByteArray.utf8DecodeChar?.assemble₄Unchecked w x y z).toNat =
      w.toNat % 8 * 262144 + x.toNat % 64 * 4096 + y.toNat % 64 * 64 + z.toNat % 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, w1⟩ := masks w
  obtain ⟨-, -, -, -, -, x3, -, -, -⟩ := masks x
  obtain ⟨-, -, -, -, -, y3, -, -, -⟩ := masks y
  obtain ⟨-, -, -, -, -, z3, -, -, -⟩ := masks z
  simp only [ByteArray.utf8DecodeChar?.assemble₄Unchecked, UInt32.toNat_or, UInt32.toNat_shiftLeft,
    UInt8.toNat_toUInt32, w1, x3, y3, z3, Nat.shiftLeft_eq]
  rw [show UInt32.toNat 6 % 32 = 6 from rfl, show UInt32.toNat 12 % 32 = 12 from rfl,
    show UInt32.toNat 18 % 32 = 18 from rfl,
    Nat.mod_eq_of_lt (a := w.toNat % 8 * 2 ^ 18) (by omega),
    Nat.mod_eq_of_lt (a := x.toNat % 64 * 2 ^ 12) (by omega),
    Nat.mod_eq_of_lt (a := y.toNat % 64 * 2 ^ 6) (by omega), or_low _ _ 18 (by omega),
    show w.toNat % 8 * 2 ^ 18 + x.toNat % 64 * 2 ^ 12 = (w.toNat % 8 * 2 ^ 6 + x.toNat % 64) * 2 ^ 12 by omega,
    or_low _ _ 12 (by omega),
    show (w.toNat % 8 * 2 ^ 6 + x.toNat % 64) * 2 ^ 12 + y.toNat % 64 * 2 ^ 6 =
      ((w.toNat % 8 * 2 ^ 6 + x.toNat % 64) * 2 ^ 6 + y.toNat % 64) * 2 ^ 6 by omega,
    or_low _ _ 6 (by omega)]

open ByteArray.utf8DecodeChar? in
theorem parse (b : UInt8) :
    (b.toNat < 128 → parseFirstByte b = .done) ∧ (b.toNat / 32 = 6 → parseFirstByte b = .oneMore) ∧
    (b.toNat / 16 = 14 → parseFirstByte b = .twoMore) ∧ (b.toNat / 8 = 30 → parseFirstByte b = .threeMore) := by
  obtain ⟨m1, -, m3, m4, m5, -⟩ := masks b
  unfold parseFirstByte
  simp only [beq_iff_eq, ← UInt8.toNat_inj, m1, m3, m4, m5]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left (by simp; omega)]
  · rw [ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
  · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
  · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]

theorem cont (b : UInt8) : b.isUTF8ContinuationByte = decide (b.toNat / 64 = 2) := by
  obtain ⟨-, m2, -⟩ := masks b
  unfold UInt8.isUTF8ContinuationByte
  rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt8.toNat_inj, m2]
  simp
  omega

theorem byteSize (b : UInt8) (p : b.IsUTF8FirstByte) :
    (b.toNat < 128 → b.utf8ByteSize p = 1) ∧ (b.toNat / 32 = 6 → b.utf8ByteSize p = 2) ∧
    (b.toNat / 16 = 14 → b.utf8ByteSize p = 3) ∧ (b.toNat / 8 = 30 → b.utf8ByteSize p = 4) := by
  obtain ⟨m1, -, m3, m4, m5, -⟩ := masks b
  unfold UInt8.utf8ByteSize
  simp only [← UInt8.toNat_inj, m1, m3, m4]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left (by simp; omega)]
  · rw [ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
  · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
  · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]

theorem getElem_eq (B : ByteArray) (i : Nat) (h : i < B.size) : B[i] = B.get! i := by
  cases B with
  | mk d =>
    show d[i]'h = d[i]!
    rw [getElem!_pos d i h]

open ByteArray.utf8DecodeChar? in
theorem at₁ {B : ByteArray} {i : Nat} (hlt : i < B.size) (h0 : (B.get! i).toNat < 128) :
    B.validateUTF8At i = true ∧ ∀ p, (B[i]'hlt).utf8ByteSize p = 1 := by
  rw [← getElem_eq B i hlt] at h0
  refine ⟨?_, fun p => (byteSize _ p).1 h0⟩
  unfold ByteArray.validateUTF8At
  rw [dite_eq_left hlt]
  split
  · rename_i hp; rw [(parse _).1 h0] at hp; cases hp
  · rfl
  · rename_i hp; rw [(parse _).1 h0] at hp; cases hp
  · rename_i hp; rw [(parse _).1 h0] at hp; cases hp
  · rename_i hp; rw [(parse _).1 h0] at hp; cases hp

open ByteArray.utf8DecodeChar? in
theorem at₂ {B : ByteArray} {i : Nat} (hlt : i + 1 < B.size) (h0 : (B.get! i).toNat / 32 = 6)
    (h1 : (B.get! (i + 1)).toNat / 64 = 2) (hr : 128 ≤ (B.get! i).toNat % 32 * 64 + (B.get! (i + 1)).toNat % 64) :
    B.validateUTF8At i = true ∧ ∀ p : (B[i]'(by omega)).IsUTF8FirstByte, (B[i]'(by omega)).utf8ByteSize p = 2 := by
  rw [← getElem_eq B i (by omega)] at h0 hr
  rw [← getElem_eq B (i + 1) hlt] at h1 hr
  refine ⟨?_, fun p => (byteSize _ p).2.1 h0⟩
  unfold ByteArray.validateUTF8At
  rw [dite_eq_left (by omega)]
  split
  · rename_i hp; rw [(parse _).2.1 h0] at hp; cases hp
  · rename_i hp; rw [(parse _).2.1 h0] at hp; cases hp
  · rw [dite_eq_left hlt]
    unfold verify₂
    rw [cont]
    simp only [decide_eq_true h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, UInt32.le_iff_toNat_le,
      asm₂, decide_eq_true_eq]
    simp only [UInt32.reduceToNat]
    omega
  · rename_i hp; rw [(parse _).2.1 h0] at hp; cases hp
  · rename_i hp; rw [(parse _).2.1 h0] at hp; cases hp

open ByteArray.utf8DecodeChar? in
theorem at₃ {B : ByteArray} {i : Nat} (hlt : i + 2 < B.size) (h0 : (B.get! i).toNat / 16 = 14)
    (h1 : (B.get! (i + 1)).toNat / 64 = 2) (h2 : (B.get! (i + 2)).toNat / 64 = 2)
    (hr : 0x800 ≤ (B.get! i).toNat % 16 * 4096 + (B.get! (i + 1)).toNat % 64 * 64 +
        (B.get! (i + 2)).toNat % 64 ∧
      ((B.get! i).toNat % 16 * 4096 + (B.get! (i + 1)).toNat % 64 * 64 + (B.get! (i + 2)).toNat % 64 < 0xd800 ∨
        0xdfff < (B.get! i).toNat % 16 * 4096 + (B.get! (i + 1)).toNat % 64 * 64 + (B.get! (i + 2)).toNat % 64)) :
    B.validateUTF8At i = true ∧
      ∀ p : (B[i]'(by omega)).IsUTF8FirstByte, (B[i]'(by omega)).utf8ByteSize p = 3 := by
  rw [← getElem_eq B i (by omega)] at h0 hr
  rw [← getElem_eq B (i + 1) (by omega)] at h1 hr
  rw [← getElem_eq B (i + 2) hlt] at h2 hr
  refine ⟨?_, fun p => (byteSize _ p).2.2.1 h0⟩
  unfold ByteArray.validateUTF8At
  rw [dite_eq_left (by omega)]
  split
  · rename_i hp; rw [(parse _).2.2.1 h0] at hp; cases hp
  · rename_i hp; rw [(parse _).2.2.1 h0] at hp; cases hp
  · rename_i hp; rw [(parse _).2.2.1 h0] at hp; cases hp
  · rw [dite_eq_left hlt]
    unfold verify₃
    rw [cont, cont]
    simp only [decide_eq_true h1, decide_eq_true h2, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, asm₃, decide_eq_true_eq]
    simp only [UInt32.reduceToNat]
    omega
  · rename_i hp; rw [(parse _).2.2.1 h0] at hp; cases hp

open ByteArray.utf8DecodeChar? in
theorem at₄ {B : ByteArray} {i : Nat} (hlt : i + 3 < B.size) (h0 : (B.get! i).toNat / 8 = 30)
    (h1 : (B.get! (i + 1)).toNat / 64 = 2) (h2 : (B.get! (i + 2)).toNat / 64 = 2)
    (h3 : (B.get! (i + 3)).toNat / 64 = 2)
    (hr : 0x10000 ≤ (B.get! i).toNat % 8 * 262144 + (B.get! (i + 1)).toNat % 64 * 4096 +
        (B.get! (i + 2)).toNat % 64 * 64 + (B.get! (i + 3)).toNat % 64 ∧
      (B.get! i).toNat % 8 * 262144 + (B.get! (i + 1)).toNat % 64 * 4096 +
        (B.get! (i + 2)).toNat % 64 * 64 + (B.get! (i + 3)).toNat % 64 ≤ 0x10ffff) :
    B.validateUTF8At i = true ∧
      ∀ p : (B[i]'(by omega)).IsUTF8FirstByte, (B[i]'(by omega)).utf8ByteSize p = 4 := by
  rw [← getElem_eq B i (by omega)] at h0 hr
  rw [← getElem_eq B (i + 1) (by omega)] at h1 hr
  rw [← getElem_eq B (i + 2) (by omega)] at h2 hr
  rw [← getElem_eq B (i + 3) hlt] at h3 hr
  refine ⟨?_, fun p => (byteSize _ p).2.2.2 h0⟩
  unfold ByteArray.validateUTF8At
  rw [dite_eq_left (by omega)]
  split
  · rename_i hp; rw [(parse _).2.2.2 h0] at hp; cases hp
  · rename_i hp; rw [(parse _).2.2.2 h0] at hp; cases hp
  · rename_i hp; rw [(parse _).2.2.2 h0] at hp; cases hp
  · rename_i hp; rw [(parse _).2.2.2 h0] at hp; cases hp
  · rw [dite_eq_left hlt]
    unfold verify₄
    rw [cont, cont, cont]
    simp only [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, UInt32.le_iff_toNat_le, asm₄, decide_eq_true_eq]
    simp only [UInt32.reduceToNat]
    omega

theorem go_congr (B : ByteArray) {m m' : Nat} (e : m = m') (hm : m ≤ B.size) (hm' : m' ≤ B.size) :
    ByteArray.validateUTF8.go B m hm = ByteArray.validateUTF8.go B m' hm' := by
  subst e; rfl

/-- One character of `k` bytes, then the rest. -/
theorem go_step {B : ByteArray} {i k : Nat} (hi : i ≤ B.size) (hik : i + k ≤ B.size) (hlt : i < B.size)
    (hv : B.validateUTF8At i = true) (hk : ∀ p : (B[i]'hlt).IsUTF8FirstByte, (B[i]'hlt).utf8ByteSize p = k)
    (hnext : ByteArray.validateUTF8.go B (i + k) hik = true) : ByteArray.validateUTF8.go B i hi = true := by
  rw [ByteArray.validateUTF8.go, dite_eq_left hlt]
  split
  · rename_i h; rw [hv] at h; cases h
  · rename_i h
    rw [go_congr B (show i + (B[i]'hlt).utf8ByteSize _ = i + k by rw [hk]) _ hik]
    exact hnext

theorem and192 (b : UInt8) : (b &&& 192).toNat = b.toNat / 64 * 64 := (masks b).2.1

/-- trjitt's byte tests as arithmetic on the byte's value. -/
macro "bytes_nat" h:ident : tactic =>
  `(tactic| simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le,
      UInt8.le_iff_toNat_le, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat, and192] at $h:ident)

theorem go_valid (buf B : ByteArray) : ∀ (rem idx i : Nat) (hi : i ≤ B.size), B.size = i + rem →
    (∀ k, k < rem → B.get! (i + k) = buf.get! (idx + k)) →
    isValidUtf8Slice.go buf rem idx = true → ByteArray.validateUTF8.go B i hi = true := by
  intro rem
  induction rem using Nat.strongRecOn with
  | _ rem ih =>
  intro idx i hi hs hb h
  have sh : ∀ d, d ≤ rem → ∀ k, k < rem - d → B.get! (i + d + k) = buf.get! (idx + d + k) :=
    fun d _ k hk => by rw [Nat.add_assoc, Nat.add_assoc]; exact hb (d + k) (by omega)
  cases rem with
  | zero => rw [ByteArray.validateUTF8.go, dite_eq_right (by omega)]
  | succ r =>
  have e0 : B.get! i = buf.get! idx := by simpa using hb 0 (by omega)
  rw [isValidUtf8Slice.go.eq_def] at h
  simp only at h
  split at h
  · rename_i c
    bytes_nat c
    have a := at₁ (B := B) (i := i) (by omega) (by rw [e0]; omega)
    exact go_step hi (by omega) (by omega) a.1 a.2
      (ih r (by omega) (idx + 1) (i + 1) _ (by omega) (sh 1 (by omega)) h)
  split at h
  · rename_i c
    bytes_nat c
    split at h
    · cases h
    rename_i r1
    split at h
    · rename_i c1
      bytes_nat c1
      have e1 : B.get! (i + 1) = buf.get! (idx + 1) := hb 1 (by omega)
      have a := at₂ (B := B) (i := i) (by omega) (by rw [e0]; omega) (by rw [e1]; omega)
        (by rw [e0, e1]; omega)
      exact go_step hi (by omega) (by omega) a.1 a.2
        (ih r1 (by omega) (idx + 2) (i + 2) _ (by omega) (sh 2 (by omega)) h)
    · cases h
  split at h
  · rename_i c
    bytes_nat c
    split at h
    · rename_i r2
      split at h
      · rename_i c1
        bytes_nat c1
        have e1 : B.get! (i + 1) = buf.get! (idx + 1) := hb 1 (by omega)
        have e2 : B.get! (i + 2) = buf.get! (idx + 2) := hb 2 (by omega)
        have a := at₃ (B := B) (i := i) (by omega) (by rw [e0]; omega) (by rw [e1]; omega)
          (by rw [e2]; omega) (by rw [e0, e1, e2]; omega)
        exact go_step hi (by omega) (by omega) a.1 a.2
          (ih r2 (by omega) (idx + 3) (i + 3) _ (by omega) (sh 3 (by omega)) h)
      · cases h
    · cases h
  split at h
  · rename_i c
    bytes_nat c
    split at h
    · rename_i r2
      split at h
      · rename_i c1
        bytes_nat c1
        have e1 : B.get! (i + 1) = buf.get! (idx + 1) := hb 1 (by omega)
        have e2 : B.get! (i + 2) = buf.get! (idx + 2) := hb 2 (by omega)
        have a := at₃ (B := B) (i := i) (by omega) (by rw [e0]; omega) (by rw [e1]; omega)
          (by rw [e2]; omega) (by rw [e0, e1, e2]; omega)
        exact go_step hi (by omega) (by omega) a.1 a.2
          (ih r2 (by omega) (idx + 3) (i + 3) _ (by omega) (sh 3 (by omega)) h)
      · cases h
    · cases h
  split at h
  · rename_i c
    bytes_nat c
    split at h
    · rename_i r2
      split at h
      · rename_i c1
        bytes_nat c1
        have e1 : B.get! (i + 1) = buf.get! (idx + 1) := hb 1 (by omega)
        have e2 : B.get! (i + 2) = buf.get! (idx + 2) := hb 2 (by omega)
        have a := at₃ (B := B) (i := i) (by omega) (by rw [e0]; omega) (by rw [e1]; omega)
          (by rw [e2]; omega) (by rw [e0, e1, e2]; omega)
        exact go_step hi (by omega) (by omega) a.1 a.2
          (ih r2 (by omega) (idx + 3) (i + 3) _ (by omega) (sh 3 (by omega)) h)
      · cases h
    · cases h
  split at h
  · rename_i c
    bytes_nat c
    split at h
    · rename_i r3
      split at h
      · rename_i c1
        bytes_nat c1
        have e1 : B.get! (i + 1) = buf.get! (idx + 1) := hb 1 (by omega)
        have e2 : B.get! (i + 2) = buf.get! (idx + 2) := hb 2 (by omega)
        have e3 : B.get! (i + 3) = buf.get! (idx + 3) := hb 3 (by omega)
        have a := at₄ (B := B) (i := i) (by omega) (by rw [e0]; omega) (by rw [e1]; omega)
          (by rw [e2]; omega) (by rw [e3]; omega) (by rw [e0, e1, e2, e3]; omega)
        exact go_step hi (by omega) (by omega) a.1 a.2
          (ih r3 (by omega) (idx + 4) (i + 4) _ (by omega) (sh 4 (by omega)) h)
      · cases h
    · cases h
  split at h
  · rename_i c
    bytes_nat c
    split at h
    · rename_i r3
      split at h
      · rename_i c1
        bytes_nat c1
        have e1 : B.get! (i + 1) = buf.get! (idx + 1) := hb 1 (by omega)
        have e2 : B.get! (i + 2) = buf.get! (idx + 2) := hb 2 (by omega)
        have e3 : B.get! (i + 3) = buf.get! (idx + 3) := hb 3 (by omega)
        have a := at₄ (B := B) (i := i) (by omega) (by rw [e0]; omega) (by rw [e1]; omega)
          (by rw [e2]; omega) (by rw [e3]; omega) (by rw [e0, e1, e2, e3]; omega)
        exact go_step hi (by omega) (by omega) a.1 a.2
          (ih r3 (by omega) (idx + 4) (i + 4) _ (by omega) (sh 4 (by omega)) h)
      · cases h
    · cases h
  split at h
  · rename_i c
    bytes_nat c
    split at h
    · rename_i r3
      split at h
      · rename_i c1
        bytes_nat c1
        have e1 : B.get! (i + 1) = buf.get! (idx + 1) := hb 1 (by omega)
        have e2 : B.get! (i + 2) = buf.get! (idx + 2) := hb 2 (by omega)
        have e3 : B.get! (i + 3) = buf.get! (idx + 3) := hb 3 (by omega)
        have a := at₄ (B := B) (i := i) (by omega) (by rw [e0]; omega) (by rw [e1]; omega)
          (by rw [e2]; omega) (by rw [e3]; omega) (by rw [e0, e1, e2, e3]; omega)
        exact go_step hi (by omega) (by omega) a.1 a.2
          (ih r3 (by omega) (idx + 4) (i + 4) _ (by omega) (sh 4 (by omega)) h)
      · cases h
    · cases h
  cases h

/-- **trjitt's UTF-8 check implies Lean's.** If trjitt's `isValidUtf8Slice`
    accepts `len` bytes of `buf` from `off`, then `ByteArray.validateUTF8`
    accepts every buffer holding those bytes. -/
theorem validateUTF8_of_slice {buf : ByteArray} {off len : Nat} (h : isValidUtf8Slice buf off len = true)
    {B : ByteArray} (hs : B.size = len) (hb : ∀ k, k < len → B.get! k = buf.get! (off + k)) :
    B.validateUTF8 = true :=
  go_valid buf B len off 0 (Nat.zero_le _) (by omega) (by simpa using hb) h
