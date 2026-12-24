-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Steps
import Dsig.Tactics.StdAxioms

/-!
# `SolanaLift.LastProof.StepsStraight` — the contracts of the steps that are straight code or one call of a fixed function

`StepOk` (`SolanaLift.LastProof.Steps`) for the steps whose code is a few instructions (`number`, `copy`, `same`, `setPool`, `name`,
`grind`, `poolEnd`), read off the one run of their instructions, and for those that call one function of the program at addresses
in registers (`take`, `next`, `challenge`, `canon`, `round`), from that function's contract.

The bytes a step leaves are read through the words it wrote: a byte of a word written is the byte of the word (`put64_hit`), a word
read is its bytes (`get64_byte`), an element's six 32-bit words are the halves of three 64-bit words (`get32_lo`, `get32_hi`).
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop

set_option autoImplicit false

/-! ## Addresses as numbers -/

theorem adr_add (x k : Nat) : adr x + UInt64.ofNat k = adr (x + k) := (UInt64.ofNat_add x k).symm

theorem adr_ne {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) : adr x ≠ adr y := fun e => by
  have := congrArg UInt64.toNat e
  rw [toNat_adr hx, toNat_adr hy] at this
  exact h this

/-- A byte at `x` is not one of the eight at `y`. -/
theorem apart8 {x y : Nat} (hx : x < 2 ^ 64) (hy : y + 8 ≤ 2 ^ 64) (h : x < y ∨ y + 8 ≤ x) : ¬ (adr x - adr y < 8) := by
  rw [UInt64.lt_iff_toNat_lt, sub_toNat, toNat_adr hx, toNat_adr (by omega)]
  simp only [UInt64.reduceToNat]
  split <;> omega

/-- A byte past the `n` from `S` is none of the eight at `x`, where those are among the `n`. -/
theorem out_of {z : UInt64} {S n x : Nat} (hx : S ≤ x) (hxn : x + 8 ≤ S + n) (hS : S + n ≤ 2 ^ 64)
    (h : ¬ (z - adr S).toNat < n) : ¬ (z - adr x < 8) := by
  have := z.toNat_lt
  rw [sub_toNat, toNat_adr (by omega)] at h
  rw [UInt64.lt_iff_toNat_lt, sub_toNat, toNat_adr (by omega)]
  simp only [UInt64.reduceToNat]
  split at h <;> split <;> omega

/-- A word read eight bytes or more from one written. -/
theorem get64_far {b : Bytes} {x y : Nat} {w : UInt64} (hx : x + 8 ≤ 2 ^ 64) (hy : y + 8 ≤ 2 ^ 64) (h : x + 8 ≤ y ∨ y + 8 ≤ x) :
    get64 (put64 b (adr y) w) (adr x) = get64 b (adr x) := by
  refine get64_put64_far (far8 (adr y) (adr x) ⟨?_, ?_⟩) <;>
  · rw [sub_toNat, toNat_adr (by omega), toNat_adr (by omega)]
    split <;> omega

/-! ## Bytes of words -/

/-- Byte `k` of a word read is the byte at `k`. -/
theorem get64_byte (c : Bytes) (a : UInt64) (k : Nat) (hk : k < 8) :
    (get64 c a >>> UInt64.ofNat (8 * k)).toUInt8 = c (a + UInt64.ofNat k) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : (UInt64.ofNat (8 * k)).toBitVec.toNat = 8 * k := by
    show (UInt64.ofNat (8 * k)).toNat = 8 * k
    rw [UInt64.toNat_ofNat']; omega
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight, BitVec.toNat_umod, e, show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega),
    get64_bit c a hk hi]
  simp [hi]

/-- The byte at `k` of a word written is byte `k` of the word. -/
theorem put64_hit (b : Bytes) (a w : UInt64) (k : Nat) (hk : k < 8) :
    put64 b a w (a + UInt64.ofNat k) = (w >>> UInt64.ofNat (8 * k)).toUInt8 := by
  have e : a + UInt64.ofNat k - a = UInt64.ofNat k := by rw [UInt64.add_comm, UInt64.add_sub_cancel]
  have lt : UInt64.ofNat k < 8 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
  have m : (8 : UInt64) * UInt64.ofNat k = UInt64.ofNat (8 * k) := by rw [UInt64.ofNat_mul]; rfl
  simp only [put64, e, lt, ↓reduceIte, m]

/-- A word copied: its byte `k` is the byte at `k` of where it was read. -/
theorem byte_hit (b c : Bytes) (x y k : Nat) (hk : k < 8) :
    put64 b (adr x) (get64 c (adr y)) (adr (x + k)) = c (adr (y + k)) := by
  rw [← adr_add x k, put64_hit _ _ _ k hk, get64_byte _ _ k hk, adr_add]

theorem byte_of (M : Bytes) (A : UInt64) (c k : Nat) (hk : k < 8) :
    M (A + UInt64.ofNat (c + k)) = (get64 M (A + UInt64.ofNat c) >>> UInt64.ofNat (8 * k)).toUInt8 := by
  rw [get64_byte _ _ k hk, UInt64.add_assoc, ← UInt64.ofNat_add]

theorem get32_bit (b : Bytes) (a : UInt64) {k i : Nat} (hk : k < 8) (hi : i < 8) :
    (get32 b a).toBitVec.getLsbD (8 * k + i) = (decide (k < 4) && (b (a + UInt64.ofNat k)).toBitVec.getLsbD i) := by
  have z : (b a).toUInt64 = (b a).toUInt64 <<< UInt64.ofNat (8 * 0) := by simp
  have e0 := byte_at (b a) (show 0 < 8 by decide) hk hi
  have e1 : ((b (a + 1)).toUInt64 <<< (8 : UInt64)).toBitVec.getLsbD (8 * k + i) =
      (decide (1 = k) && (b (a + 1)).toBitVec.getLsbD i) := byte_at _ (j := 1) (by decide) hk hi
  have e2 : ((b (a + 2)).toUInt64 <<< (16 : UInt64)).toBitVec.getLsbD (8 * k + i) =
      (decide (2 = k) && (b (a + 2)).toBitVec.getLsbD i) := byte_at _ (j := 2) (by decide) hk hi
  have e3 : ((b (a + 3)).toUInt64 <<< (24 : UInt64)).toBitVec.getLsbD (8 * k + i) =
      (decide (3 = k) && (b (a + 3)).toBitVec.getLsbD i) := byte_at _ (j := 3) (by decide) hk hi
  simp only [get32]
  rw [z]
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, e0, e1, e2, e3]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | rfl | h4
  · simp
  · simp
  · simp
  · simp
  · simp [show ¬ 0 = k by omega, show ¬ 1 = k by omega, show ¬ 2 = k by omega, show ¬ 3 = k by omega,
      show ¬ k < 4 by omega]

/-- Half `j` of a word in memory. -/
theorem get32_of_word (b : Bytes) (a : UInt64) {j : Nat} (hj : j < 2) :
    get32 b (a + UInt64.ofNat (4 * j)) = (get64 b a >>> UInt64.ofNat (32 * j)) &&& 0xffffffff := by
  apply bits64
  intro i hi
  obtain ⟨k, l, hk, hl, rfl⟩ : ∃ k l, k < 8 ∧ l < 8 ∧ i = 8 * k + l := ⟨i / 8, i % 8, by omega, by omega, by omega⟩
  have s : (UInt64.ofNat (32 * j)).toBitVec.toNat = 32 * j := by
    show (UInt64.ofNat (32 * j)).toNat = _
    rw [UInt64.toNat_ofNat']; omega
  have m : (0xffffffff : UInt64).toBitVec.getLsbD (8 * k + l) = decide (k < 4) := by
    show (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD _ = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : k < 4
    · simp [h, hi]; omega
    · simp [h]; omega
  rw [get32_bit _ _ hk hl, UInt64.toBitVec_and, BitVec.getLsbD_and, m, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight, BitVec.toNat_umod, s, show (64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  by_cases h : k < 4
  · rw [show 32 * j + (8 * k + l) = 8 * (4 * j + k) + l by omega, get64_bit _ _ (by omega) hl, UInt64.ofNat_add,
      ← UInt64.add_assoc, Bool.and_comm]
  · simp [h]

theorem get32_lo (b : Bytes) (a : UInt64) : get32 b a = get64 b a &&& 0xffffffff := by
  have h := get32_of_word b a (j := 0) (by decide)
  simpa using h

theorem get32_hi (b : Bytes) (a : UInt64) : get32 b (a + 4) = get64 b a >>> 32 := by
  have h := get32_of_word b a (j := 1) (by decide)
  refine h.trans ?_
  apply UInt64.toNat_inj.mp
  have := (get64 b a).toNat_lt
  rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    UInt64.toNat_shiftRight, show (UInt64.ofNat (32 * 1)).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow,
    UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  omega

/-- A number as an element: itself, then five zero words. -/
theorem natToRing_words : ∀ n : Nat, (natToRing n : Ext) = ofWords (fun i => if i = 0 then n else 0)
  | 0 => by
    show (CommRingOps.zero : Ext) = _
    rw [← ofWords_zero]
    exact ofWords_congr fun i _ => by split <;> rfl
  | n + 1 => by
    show CommRingOps.add CommRingOps.one (natToRing n : Ext) = _
    rw [natToRing_words n, ← ofWords_one, ofWords_add]
    exact ofWords_congr fun i _ => by by_cases h : i = 0 <;> simp [h, Nat.add_comm]

/-! ## Straight steps -/

theorem stepOk_number (E : Env) (fs : List Code) (d v : Nat) : StepOk E fs (.number d v) := by
  intro _ D s n t h _ pre
  obtain ⟨hd, hv⟩ := pre
  unfold Ok24 at hd
  have hp : v < 2013265921 := hv
  obtain ⟨-, ht⟩ := exec_ops h (fun _ e => by cases e)
  have m : t.mem.byte = put64 (put64 (put64 s.mem.byte (adr d) (adr v)) (adr (d + 8)) 0) (adr (d + 16)) 0 := by
    rw [ht]; asm [adr, UInt64.ofNat_add, UInt64.reduceOfNat]
  rw [m]
  generalize s.mem.byte = M
  have g0 : get64 (put64 (put64 (put64 M (adr d) (adr v)) (adr (d + 8)) 0) (adr (d + 16)) 0) (adr d) = adr v := by
    rw [get64_far (x := d) (y := d + 16) (by omega) (by omega) (by omega), get64_far (x := d) (y := d + 8) (by omega) (by omega)
      (by omega), get64_put64]
  have g8 : get64 (put64 (put64 (put64 M (adr d) (adr v)) (adr (d + 8)) 0) (adr (d + 16)) 0) (adr (d + 8)) = 0 := by
    rw [get64_far (x := d + 8) (y := d + 16) (by omega) (by omega) (by omega), get64_put64]
  have g16 : get64 (put64 (put64 (put64 M (adr d) (adr v)) (adr (d + 8)) 0) (adr (d + 16)) 0) (adr (d + 16)) = 0 :=
    get64_put64 _ _ _
  have hk : Keeps M (put64 (put64 (put64 M (adr d) (adr v)) (adr (d + 8)) 0) (adr (d + 16)) 0) (Within d 24) := fun z _ hz => by
    rw [put64_apart _ (out_of (S := d) (n := 24) (x := d + 16) (by omega) (by omega) (by omega) hz),
      put64_apart _ (out_of (S := d) (n := 24) (x := d + 8) (by omega) (by omega) (by omega) hz),
      put64_apart _ (out_of (S := d) (n := 24) (x := d) (by omega) (by omega) (by omega) hz)]
  generalize put64 (put64 (put64 M (adr d) (adr v)) (adr (d + 8)) 0) (adr (d + 16)) 0 = B at g0 g8 g16 hk ⊢
  have e8 : adr d + 8 = adr (d + 8) := adr_add d 8
  have e16 : adr d + 16 = adr (d + 16) := adr_add d 16
  have e12 : adr d + 12 = adr (d + 8) + 4 := by rw [← adr_add d 8, UInt64.add_assoc]; rfl
  have e20 : adr d + 20 = adr (d + 16) + 4 := by rw [← adr_add d 16, UInt64.add_assoc]; rfl
  have w : ∀ i, i < 6 → wd B (adr d) i = if i = 0 then v else 0 := by
    intro i hi
    unfold wd
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · show (get32 B (adr d + 0)).toNat = v
      rw [UInt64.add_zero, get32_lo, g0, and_low _ (by rw [toNat_adr (by omega)]; omega), toNat_adr (by omega)]
    · show (get32 B (adr d + 4)).toNat = 0
      rw [get32_hi, g0, UInt64.toNat_shiftRight, toNat_adr (by omega), Nat.shiftRight_eq_div_pow]
      simp only [UInt64.reduceToNat, Nat.reduceMod]
      exact Nat.div_eq_of_lt (by omega)
    · show (get32 B (adr d + 8)).toNat = 0
      rw [e8, get32_lo, g8]; rfl
    · show (get32 B (adr d + 12)).toNat = 0
      rw [e12, get32_hi, g8]; rfl
    · show (get32 B (adr d + 16)).toNat = 0
      rw [e16, get32_lo, g16]; rfl
    · show (get32 B (adr d + 20)).toNat = 0
      rw [e20, get32_hi, g16]; rfl
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · show wd B (adr d) i < p
    rw [w i hi]
    split
    · exact hp
    · decide
  · show ofWords (wd B (adr d)) = natToRing v
    rw [natToRing_words]
    exact ofWords_congr fun i hi => by rw [w i hi]
  · exact hk

theorem stepOk_copy (E : Env) (fs : List Code) (d a : Nat) : StepOk E fs (.copy d a) := by
  intro _ D s n t h _ pre
  obtain ⟨hd, ha, hs⟩ := pre
  unfold Ok24 at hd ha
  have hs' : a = d ∨ a + 24 ≤ d ∨ d + 24 ≤ a := by unfold SepN at hs; omega
  have hc : Step.code (.copy d a) = .ops [const r1 (.ofNat d), const r2 (.ofNat a), ld64 r0 r2 0, st64 r1 0 r0, ld64 r0 r2 8,
      st64 r1 8 r0, ld64 r0 r2 16, st64 r1 16 r0] := rfl
  rw [hc] at h
  obtain ⟨-, ht⟩ := exec_ops h (fun _ e => by cases e)
  have m : t.mem.byte = put64 (put64 (put64 s.mem.byte (adr d) (get64 s.mem.byte (adr a))) (adr (d + 8))
      (get64 (put64 s.mem.byte (adr d) (get64 s.mem.byte (adr a))) (adr (a + 8)))) (adr (d + 16))
      (get64 (put64 (put64 s.mem.byte (adr d) (get64 s.mem.byte (adr a))) (adr (d + 8))
        (get64 (put64 s.mem.byte (adr d) (get64 s.mem.byte (adr a))) (adr (a + 8)))) (adr (a + 16))) := by
    rw [ht]; asm [adr, UInt64.ofNat_add, UInt64.reduceOfNat]
  rw [m]
  generalize s.mem.byte = M
  generalize hB1 : put64 M (adr d) (get64 M (adr a)) = B1
  generalize hB2 : put64 B1 (adr (d + 8)) (get64 B1 (adr (a + 8))) = B2
  refine ⟨fun j hj => ?_, fun z _ hz => ?_⟩
  · rw [adr_add d j, adr_add a j]
    rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ 16 ≤ j) with h1 | ⟨h1, h2⟩ | h1
    · rw [put64_apart _ (apart8 (x := d + j) (y := d + 16) (by omega) (by omega) (.inl (by omega))), ← hB2,
        put64_apart _ (apart8 (x := d + j) (y := d + 8) (by omega) (by omega) (.inl (by omega))), ← hB1, byte_hit _ _ d a j h1]
    · obtain ⟨k, rfl⟩ : ∃ k, j = 8 + k := ⟨j - 8, by omega⟩
      rw [put64_apart _ (apart8 (x := d + (8 + k)) (y := d + 16) (by omega) (by omega) (.inl (by omega))), ← hB2,
        show d + (8 + k) = d + 8 + k by omega, byte_hit _ _ (d + 8) (a + 8) k (by omega), ← hB1,
        put64_apart _ (apart8 (x := a + 8 + k) (y := d) (by omega) (by omega) (by omega)), show a + 8 + k = a + (8 + k) by omega]
    · obtain ⟨k, rfl⟩ : ∃ k, j = 16 + k := ⟨j - 16, by omega⟩
      rw [show d + (16 + k) = d + 16 + k by omega, byte_hit _ _ (d + 16) (a + 16) k (by omega), ← hB2,
        put64_apart _ (apart8 (x := a + 16 + k) (y := d + 8) (by omega) (by omega) (by omega)), ← hB1,
        put64_apart _ (apart8 (x := a + 16 + k) (y := d) (by omega) (by omega) (by omega)), show a + 16 + k = a + (16 + k) by omega]
  · rw [put64_apart _ (out_of (S := d) (n := 24) (x := d + 16) (by omega) (by omega) (by omega) hz), ← hB2,
      put64_apart _ (out_of (S := d) (n := 24) (x := d + 8) (by omega) (by omega) (by omega) hz), ← hB1,
      put64_apart _ (out_of (S := d) (n := 24) (x := d) (by omega) (by omega) (by omega) hz)]

/-- One word of `same`'s check. -/
def sameWord (o : Int16) : Code := .seq [ld64 r0 r1 o, ld64 r3 r2 o] (require ⟨.eq, r0, .reg r3⟩)

theorem same_word {fs : List Code} {D n : Nat} {o : Int16} {u v : St} (h : Exec fs D (sameWord o) u n v)
    (hr : ¬ u.mem.reads rejectAt 8) :
    v.mem = u.mem ∧ v.reg 1 = u.reg 1 ∧ v.reg 2 = u.reg 2 ∧ get64 u.mem.byte (u.reg 1 + off o) = get64 u.mem.byte (u.reg 2 + off o) := by
  obtain ⟨w, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, hw⟩ := exec_ops h1 (fun _ e => by cases e)
  have m : w.mem = u.mem := by rw [hw]; asm []
  have e0 : w.reg 0 = get64 u.mem.byte (u.reg 1 + off o) := by rw [hw]; asm []
  have e3 : w.reg 3 = get64 u.mem.byte (u.reg 2 + off o) := by rw [hw]; asm []
  have e1 : w.reg 1 = u.reg 1 := by rw [hw]; asm []
  have e2 : w.reg 2 = u.reg 2 := by rw [hw]; asm []
  obtain ⟨hc, rfl⟩ := require_inv h2 (by rw [m]; exact hr)
  refine ⟨m, e1, e2, ?_⟩
  simp only [Cond.holds, Src.val, evalJcc64, beq_iff_eq] at hc
  rw [← e0, ← e3]
  exact hc

theorem stepOk_same (E : Env) (fs : List Code) (a b : Nat) : StepOk E fs (.same a b) := by
  intro _ D s n t h c _
  have hc : Step.code (.same a b) =
      .seq [const r1 (.ofNat a), const r2 (.ofNat b)] (.seq (sameWord 0) (.seq (sameWord 8) (sameWord 16))) := rfl
  rw [hc] at h
  obtain ⟨u0, _, _, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, hu⟩ := exec_ops h1 (fun _ e => by cases e)
  have m0 : u0.mem = s.mem := by rw [hu]; asm []
  have a0 : u0.reg 1 = adr a := by rw [hu]; asm []
  have b0 : u0.reg 2 = adr b := by rw [hu]; asm []
  obtain ⟨u1, _, _, k0, h3, -⟩ := exec_seq h2
  obtain ⟨u2, _, _, k1, k2, -⟩ := exec_seq h3
  obtain ⟨m1, a1, b1, g0⟩ := same_word k0 (by rw [m0]; exact c.1)
  obtain ⟨m2, a2, b2, g1⟩ := same_word k1 (by rw [m1, m0]; exact c.1)
  obtain ⟨m3, -, -, g2⟩ := same_word k2 (by rw [m2, m1, m0]; exact c.1)
  rw [m0, a0, b0, show off 0 = UInt64.ofNat 0 by decide] at g0
  rw [m1, a1, b1, m0, a0, b0, show off 8 = UInt64.ofNat 8 by decide] at g1
  rw [m2, a2, b2, m1, a1, b1, m0, a0, b0, show off 16 = UInt64.ofNat 16 by decide] at g2
  refine ⟨by rw [m3, m2, m1, m0], ?_⟩
  unfold bytesAt
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i) with h1 | ⟨h1, h2⟩ | h1
  · obtain ⟨k, rfl⟩ : ∃ k, i = 0 + k := ⟨i, by omega⟩
    rw [byte_of s.mem.byte (adr a) 0 k (by omega), byte_of s.mem.byte (adr b) 0 k (by omega), g0]
  · obtain ⟨k, rfl⟩ : ∃ k, i = 8 + k := ⟨i - 8, by omega⟩
    rw [byte_of s.mem.byte (adr a) 8 k (by omega), byte_of s.mem.byte (adr b) 8 k (by omega), g1]
  · obtain ⟨k, rfl⟩ : ∃ k, i = 16 + k := ⟨i - 16, by omega⟩
    rw [byte_of s.mem.byte (adr a) 16 k (by omega), byte_of s.mem.byte (adr b) 16 k (by omega), g2]

theorem stepOk_setPool (E : Env) (fs : List Code) (v : Nat) : StepOk E fs (.setPool v) := by
  intro _ D s n t h _ _
  obtain ⟨-, ht⟩ := exec_ops h (fun _ e => by cases e)
  have m : t.mem.byte = put64 s.mem.byte (adr pool) (adr v) := by rw [ht]; asm []
  refine ⟨by rw [m]; exact get64_put64 _ _ _, fun z _ hz => ?_⟩
  rw [m, put64_apart _ (out_of (S := pool) (n := 8) (x := pool) (Nat.le_refl _) (Nat.le_refl _) (by decide) hz)]

theorem stepOk_grind (E : Env) (fs : List Code) (g : Nat) : StepOk E fs (.grind g) := by
  intro _ D s n t h c _
  obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, hu⟩ := exec_ops h1 (fun _ e => by cases e)
  have m : u.mem = s.mem := by rw [hu]; asm []
  have e0 : u.reg 0 = get64 s.mem.byte (adr state) &&& adr (2 ^ g - 1) := by rw [hu]; asm []
  obtain ⟨hc, rfl⟩ := require_inv h2 (by rw [m]; exact c.1)
  refine ⟨by rw [m], ?_⟩
  simp only [Cond.holds, Src.val, evalJcc64, beq_iff_eq] at hc
  rw [← e0, hc]
  decide

theorem stepOk_poolEnd (E : Env) (fs : List Code) : StepOk E fs .poolEnd := by
  intro _ D s n t h c _
  obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, hu⟩ := exec_ops h1 (fun _ e => by cases e)
  have m : u.mem = s.mem := by rw [hu]; asm []
  have e0 : u.reg 0 = get64 s.mem.byte (adr pool) := by rw [hu]; asm []
  have ea : adr accountData - 8 = adr accountData + off (-8) := by decide
  have e2 : u.reg 2 = get64 s.mem.byte (adr accountData - 8) + adr accountData := by rw [hu, ea]; asm []
  obtain ⟨hc, rfl⟩ := require_inv h2 (by rw [m]; exact c.1)
  refine ⟨by rw [m], ?_⟩
  simp only [Cond.holds, Src.val, evalJcc64, beq_iff_eq] at hc
  rw [← e0, ← e2]
  exact hc

theorem stepOk_name (E : Env) (fs : List Code) (ws : List UInt64) : StepOk E fs (.name ws) := by
  intro _ D s n t h _ pre
  have hst : state = 12884901888 := rfl
  obtain ⟨-, ht⟩ := exec_ops h (fun _ e => by cases e)
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, rest⟩⟩⟩⟩⟩
  · have m : t.mem.byte = s.mem.byte := by
      rw [ht]; show (run [const r1 (.ofNat state)] s).mem.byte = _; asm []
    exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun z _ _ => by rw [m]⟩
  · have m : t.mem.byte = put64 s.mem.byte (adr state) w0 := by
      rw [ht]; show (run [const r1 (.ofNat state), const r0 w0, st64 r1 (i16 (8 * 0)) r0] s).mem.byte = _
      asm [i16, adr, UInt64.ofNat_add, UInt64.reduceOfNat]
    refine ⟨fun j hj => ?_, fun z _ hz => ?_⟩
    · simp only [List.length_cons, List.length_nil] at hj
      obtain rfl : j = 0 := by omega
      refine (?_ : _ = w0)
      rw [m, show state + 8 * 0 = state from rfl, get64_put64]
    · rw [m, put64_apart _ (out_of (S := state) (n := 8 * 1) (x := state) (by omega) (by omega) (by omega) hz)]
  · have m : t.mem.byte = put64 (put64 s.mem.byte (adr state) w0) (adr (state + 8)) w1 := by
      rw [ht]
      show (run [const r1 (.ofNat state), const r0 w0, st64 r1 (i16 (8 * 0)) r0, const r0 w1, st64 r1 (i16 (8 * 1)) r0] s).mem.byte = _
      asm [i16, adr, UInt64.ofNat_add, UInt64.reduceOfNat]
    refine ⟨fun j hj => ?_, fun z _ hz => ?_⟩
    · simp only [List.length_cons, List.length_nil] at hj
      rw [m]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · refine (?_ : _ = w0)
        rw [show state + 8 * 0 = state from rfl, get64_far (x := state) (y := state + 8) (by omega) (by omega) (by omega),
          get64_put64]
      · refine (?_ : _ = w1)
        rw [show state + 8 * 1 = state + 8 from rfl, get64_put64]
    · rw [m, put64_apart _ (out_of (S := state) (n := 8 * 2) (x := state + 8) (by omega) (by omega) (by omega) hz),
        put64_apart _ (out_of (S := state) (n := 8 * 2) (x := state) (by omega) (by omega) (by omega) hz)]
  · have m : t.mem.byte = put64 (put64 (put64 s.mem.byte (adr state) w0) (adr (state + 8)) w1) (adr (state + 16)) w2 := by
      rw [ht]
      show (run [const r1 (.ofNat state), const r0 w0, st64 r1 (i16 (8 * 0)) r0, const r0 w1, st64 r1 (i16 (8 * 1)) r0,
        const r0 w2, st64 r1 (i16 (8 * 2)) r0] s).mem.byte = _
      asm [i16, adr, UInt64.ofNat_add, UInt64.reduceOfNat]
    refine ⟨fun j hj => ?_, fun z _ hz => ?_⟩
    · simp only [List.length_cons, List.length_nil] at hj
      rw [m]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · refine (?_ : _ = w0)
        rw [show state + 8 * 0 = state from rfl, get64_far (x := state) (y := state + 16) (by omega) (by omega) (by omega),
          get64_far (x := state) (y := state + 8) (by omega) (by omega) (by omega), get64_put64]
      · refine (?_ : _ = w1)
        rw [show state + 8 * 1 = state + 8 from rfl, get64_far (x := state + 8) (y := state + 16) (by omega) (by omega) (by omega),
          get64_put64]
      · refine (?_ : _ = w2)
        rw [show state + 8 * 2 = state + 16 from rfl, get64_put64]
    · rw [m, put64_apart _ (out_of (S := state) (n := 8 * 3) (x := state + 16) (by omega) (by omega) (by omega) hz),
        put64_apart _ (out_of (S := state) (n := 8 * 3) (x := state + 8) (by omega) (by omega) (by omega) hz),
        put64_apart _ (out_of (S := state) (n := 8 * 3) (x := state) (by omega) (by omega) (by omega) hz)]
  · have m : t.mem.byte = put64 (put64 (put64 (put64 s.mem.byte (adr state) w0) (adr (state + 8)) w1) (adr (state + 16)) w2)
        (adr (state + 24)) w3 := by
      rw [ht]
      show (run [const r1 (.ofNat state), const r0 w0, st64 r1 (i16 (8 * 0)) r0, const r0 w1, st64 r1 (i16 (8 * 1)) r0,
        const r0 w2, st64 r1 (i16 (8 * 2)) r0, const r0 w3, st64 r1 (i16 (8 * 3)) r0] s).mem.byte = _
      asm [i16, adr, UInt64.ofNat_add, UInt64.reduceOfNat]
    refine ⟨fun j hj => ?_, fun z _ hz => ?_⟩
    · simp only [List.length_cons, List.length_nil] at hj
      rw [m]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · refine (?_ : _ = w0)
        rw [show state + 8 * 0 = state from rfl, get64_far (x := state) (y := state + 24) (by omega) (by omega) (by omega),
          get64_far (x := state) (y := state + 16) (by omega) (by omega) (by omega),
          get64_far (x := state) (y := state + 8) (by omega) (by omega) (by omega), get64_put64]
      · refine (?_ : _ = w1)
        rw [show state + 8 * 1 = state + 8 from rfl, get64_far (x := state + 8) (y := state + 24) (by omega) (by omega) (by omega),
          get64_far (x := state + 8) (y := state + 16) (by omega) (by omega) (by omega), get64_put64]
      · refine (?_ : _ = w2)
        rw [show state + 8 * 2 = state + 16 from rfl,
          get64_far (x := state + 16) (y := state + 24) (by omega) (by omega) (by omega), get64_put64]
      · refine (?_ : _ = w3)
        rw [show state + 8 * 3 = state + 24 from rfl, get64_put64]
    · rw [m, put64_apart _ (out_of (S := state) (n := 8 * 4) (x := state + 24) (by omega) (by omega) (by omega) hz),
        put64_apart _ (out_of (S := state) (n := 8 * 4) (x := state + 16) (by omega) (by omega) (by omega) hz),
        put64_apart _ (out_of (S := state) (n := 8 * 4) (x := state + 8) (by omega) (by omega) (by omega) hz),
        put64_apart _ (out_of (S := state) (n := 8 * 4) (x := state) (by omega) (by omega) (by omega) hz)]
  · exfalso
    simp only [Step.Pre, List.length_cons] at pre
    omega

/-! ## Calls of the program's functions -/

/-- A call of a function that has no return of its own: its body, from the frame after the caller's. -/
theorem call_go {fs : List Code} {D f n : Nat} {b : Code} {s t : St} (h : Exec fs D (.call f) s n t) (hf : fs[f]? = some b)
    (hs : b.straight = true) : ∃ d m v, Exec fs d b s.enter m v ∧ t = s.leave v := by
  obtain ⟨d, b', m, o, -, hf', hr, -, rfl⟩ := exec_call h
  rw [hf] at hf'
  cases hf'
  obtain ⟨v, rfl⟩ := hr.straight hs
  exact ⟨d, m, v, hr, rfl⟩

theorem not_heap {z : UInt64} (h : ¬ (Within heap 32 z ∨ Within slices 32 z)) :
    ¬ (z - 0x300000000 < 32) ∧ ¬ (z - 0x300000040 < 32) :=
  ⟨fun h' => h (.inl ((within_iff heap 32 z (by decide)).mpr h')),
    fun h' => h (.inr ((within_iff slices 32 z (by decide)).mpr h'))⟩

theorem stepOk_take (E : Env) {fs : List Code} (hT : fs[fTake]? = some takeF) (a len : Nat) : StepOk E fs (.take a len) := by
  intro _ D s n t h _ pre
  obtain ⟨h0, h1, h2, h3⟩ := pre
  simp only [slices, heap] at h3
  obtain ⟨u, n1, n2, k1, k2, -⟩ := exec_seq h
  obtain ⟨-, hu⟩ := exec_ops k1 (fun _ e => by cases e)
  have m : u.mem = s.mem := by rw [hu]; asm []
  have r1' : u.reg 1 = adr a := by rw [hu]; asm []
  have r2' : u.reg 2 = adr len := by rw [hu]; asm []
  obtain ⟨d', m', v, hv, rfl⟩ := call_go k2 hT rfl
  have e1 : u.enter.reg 1 = adr a := (enter_reg u 1 (by decide)).trans r1'
  have e2 : u.enter.reg 2 = adr len := (enter_reg u 2 (by decide)).trans r2'
  have em : u.enter.mem = s.mem := (enter_mem u).trans m
  have hl : (adr len).toNat = len := toNat_adr (by omega)
  obtain ⟨dg, keep, -, -⟩ := takeF_spec hv (by
    rw [e1, e2, hl]
    intro j hj hc
    rw [adr_add, UInt64.lt_iff_toNat_lt, sub_toNat, toNat_adr (by omega)] at hc
    simp only [UInt64.reduceToNat] at hc
    split at hc <;> omega)
  rw [em, e1, e2, hl] at dg
  rw [em] at keep
  refine ⟨by rw [leave_mem]; exact dg, fun z _ hz => ?_⟩
  rw [leave_mem]
  exact keep z (not_heap hz).1 (not_heap hz).2

theorem stepOk_next (E : Env) {fs : List Code} (hN : fs[fNext]? = some nextF) : StepOk E fs .next := by
  intro _ D s n t h _ _
  obtain ⟨d', m', v, hv, rfl⟩ := call_go h hN rfl
  obtain ⟨dg, keep, -, -⟩ := nextF_spec hv
  rw [enter_mem] at dg keep
  refine ⟨by rw [leave_mem]; exact dg, fun z _ hz => ?_⟩
  rw [leave_mem]
  exact keep z (not_heap hz).1 (not_heap hz).2

theorem stepOk_challenge (E : Env) {fs : List Code} (hC : fs[fChallenge]? = some challengeF) (d : Nat) :
    StepOk E fs (.challenge d) := by
  intro _ D s n t h _ pre
  obtain ⟨hd, hh⟩ := pre
  unfold Ok24 at hd
  simp only [heap] at hh
  obtain ⟨u, n1, n2, k1, k2, -⟩ := exec_seq h
  obtain ⟨-, hu⟩ := exec_ops k1 (fun _ e => by cases e)
  have m : u.mem = s.mem := by rw [hu]; asm []
  have r1' : u.reg 1 = adr d := by rw [hu]; asm []
  obtain ⟨d', m', v, hv, rfl⟩ := call_go k2 hC rfl
  have e1 : u.enter.reg 1 = adr d := (enter_reg u 1 (by decide)).trans r1'
  have em : u.enter.mem = s.mem := (enter_mem u).trans m
  obtain ⟨cv, ev, keep, -, -⟩ := challengeF_spec hv (by
    rw [e1]
    intro z h1 h2
    rw [UInt64.lt_iff_toNat_lt, sub_toNat] at h1 h2
    rw [toNat_adr (by omega)] at h2
    simp only [UInt64.reduceToNat] at h1 h2
    have := z.toNat_lt
    split at h1 <;> split at h2 <;> omega)
  rw [e1] at cv
  rw [e1, em] at ev keep
  refine ⟨by rw [leave_mem]; exact cv, by rw [leave_mem]; exact ev, fun z _ hz => ?_⟩
  rw [leave_mem]
  exact keep z (fun h' => hz (by unfold Within; rwa [UInt64.lt_iff_toNat_lt] at h'))

theorem stepOk_canon (E : Env) {fs : List Code} (hK : fs[fCanon]? = some canonF) (a count : Nat) : StepOk E fs (.canon a count) := by
  intro _ D s n t h c pre
  obtain ⟨h0, h1, h2, h3⟩ := pre
  obtain ⟨u, n1, n2, k1, k2, -⟩ := exec_seq h
  obtain ⟨-, hu⟩ := exec_ops k1 (fun _ e => by cases e)
  have m : u.mem = s.mem := by rw [hu]; asm []
  have r2' : u.reg 2 = adr a := by rw [hu]; asm []
  have r3' : u.reg 3 = adr count := by rw [hu]; asm []
  obtain ⟨d', m', v, hv, rfl⟩ := call_go k2 hK rfl
  have em : u.enter.mem = s.mem := (enter_mem u).trans m
  obtain ⟨cs, mv⟩ := canonF_spec (count - 1) hv
    (by rw [enter_reg u 3 (by decide), r3', toNat_adr (by omega)]; omega) (by rw [em]; exact c.1)
  rw [enter_reg u 2 (by decide), r2', em] at cs
  refine ⟨by rw [leave_mem, mv, em], fun j hj => ?_⟩
  have := cs j (by omega)
  rwa [adr_add] at this

/-! ## A round of a sum-check -/

theorem foldl_congr' {α β : Type} (f g : α → β → α) :
    ∀ (l : List β) (a : α), (∀ b ∈ l, ∀ x, f x b = g x b) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h b (List.mem_cons_self ..) a]
    exact foldl_congr' f g l _ (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

/-- The round reads coefficients below its degree alone. -/
theorem roundVal_congr (claim z : Ext) {d : Nat} (hd : 2 ≤ d) {c c' : Nat → Ext} (h : ∀ j, j < d → c j = c' j) :
    roundVal claim c z d = roundVal claim c' z d := by
  have h1 : (List.range (d - 1)).foldl (fun acc i => CommRingOps.sub acc (c (i + 1)))
      (CommRingOps.sub (CommRingOps.sub claim (c 0)) (c 0)) =
      (List.range (d - 1)).foldl (fun acc i => CommRingOps.sub acc (c' (i + 1)))
      (CommRingOps.sub (CommRingOps.sub claim (c' 0)) (c' 0)) := by
    rw [h 0 (by omega)]
    exact foldl_congr' _ _ _ _ fun i hi x => by rw [List.mem_range] at hi; rw [h (i + 1) (by omega)]
  have h2 : (List.range (d - 2)).reverse.foldl (fun acc i => CommRingOps.mul (CommRingOps.add acc (c (i + 1))) z)
      (CommRingOps.mul (c (d - 1)) z) =
      (List.range (d - 2)).reverse.foldl (fun acc i => CommRingOps.mul (CommRingOps.add acc (c' (i + 1))) z)
      (CommRingOps.mul (c' (d - 1)) z) := by
    rw [h (d - 1) (by omega)]
    exact foldl_congr' _ _ _ _ fun i hi x => by
      rw [List.mem_reverse, List.mem_range] at hi; rw [h (i + 1) (by omega)]
  simp only [roundVal, h1, h2]
  rw [h 0 (by omega)]

/-- A coefficient's offset, an immediate of 32 bits. -/
theorem sext_24 (i : Nat) (h : 24 * i < 2 ^ 31) : sext32To64 (24 * Int32.ofNat i) = UInt64.ofNat (24 * i) := by
  have e : (24 : Int32) * Int32.ofNat i = Int32.ofNat (24 * i) := by rw [Int32.ofNat_mul]; rfl
  unfold sext32To64
  rw [e, Int32.toInt_ofNat_of_lt h, Int64.ofInt_eq_ofNat, Int64.toUInt64_ofNat']

theorem stepOk_round (E : Env) {fs : List Code} (F : HasField fs) (f deg claim cs z : Nat) :
    StepOk E fs (.round f deg claim cs z) := by
  intro hpl D s n t h c pre
  obtain ⟨hdeg, hdeg', hC, hZ, cC, cZ, hZC, sZC, hK⟩ := pre
  obtain ⟨-, c2, c3⟩ := c
  simp only [Ok24, SepN] at hC hZ sZC hK
  have hpl' : fs[f]? = some (roundF deg) := hpl
  obtain ⟨u, n1, n2, k1, k2, -⟩ := exec_seq h
  obtain ⟨-, hu⟩ := exec_ops k1 (fun _ e => by cases e)
  have m : u.mem = s.mem := by rw [hu]; asm []
  have r1' : u.reg 1 = adr claim := by rw [hu]; asm []
  have r2' : u.reg 2 = adr cs := by rw [hu]; asm []
  have r3' : u.reg 3 = adr z := by rw [hu]; asm []
  have rf : u.reg fp = s.reg fp := by rw [hu]; asm []
  have hs : (roundF deg).straight = true := by
    rw [roundF_eq]
    refine (Bool.and_eq_true _ _).mpr ⟨rfl, all_straight _ fun c hc => ?_⟩
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hc
    rfl
  obtain ⟨d', m', v, hv, rfl⟩ := call_go k2 hpl' hs
  have e1 : u.enter.reg 1 = adr claim := (enter_reg u 1 (by decide)).trans r1'
  have e3 : u.enter.reg 3 = adr z := (enter_reg u 3 (by decide)).trans r3'
  have em : u.enter.mem = s.mem := (enter_mem u).trans m
  have w10 : (u.enter.reg 10).toNat = (s.reg fp).toNat + 4096 := by
    have := fp_enter (s := u) (by rw [rf]; omega)
    rw [rf] at this
    exact this
  -- the frame's temporary, in the stack
  have tT : tAt u.enter = adr ((s.reg fp).toNat + 4072) := by
    apply UInt64.toNat_inj.mp
    rw [toNat_adr (by omega)]
    show (u.enter.reg 10 + sext32To64 (-24)).toNat = _
    rw [UInt64.toNat_add, w10, show (sext32To64 (-24)).toNat = 18446744073709551592 by decide]
    omega
  have tK : ∀ i, i < deg → kAt u.enter i = adr (cs + 24 * i) := fun i hi => by
    show u.enter.reg 2 + sext32To64 (24 * Int32.ofNat i) = _
    rw [enter_reg u 2 (by decide), r2', sext_24 i (by omega), adr_add]
  -- the places, as numbers
  let P : Nat → Prop := fun k => k = claim ∨ k = z ∨ k = (s.reg fp).toNat + 4072 ∨ ∃ i, i < deg ∧ k = cs + 24 * i
  have mem : ∀ x ∈ roundAs u.enter deg, ∃ k, x = adr k ∧ P k := by
    intro x hx
    simp only [roundAs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map, List.mem_range] at hx
    rcases hx with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
    · exact ⟨claim, e1, .inl rfl⟩
    · exact ⟨z, e3, .inr (.inl rfl)⟩
    · exact ⟨_, tT, .inr (.inr (.inl rfl))⟩
    · exact ⟨_, tK i hi, .inr (.inr (.inr ⟨i, hi, rfl⟩))⟩
  have bnd : ∀ k, P k → k + 24 ≤ 2 ^ 64 := by
    intro k hk
    rcases hk with rfl | rfl | rfl | ⟨i, hi, rfl⟩
    · omega
    · omega
    · omega
    · obtain ⟨⟨_, _⟩, -, _, _⟩ := hK i hi; omega
  have key : ∀ k l, P k → P l → k = l ∨ k + 24 ≤ l ∨ l + 24 ≤ k := by
    intro k l hk hl
    rcases hk with rfl | rfl | rfl | ⟨i, hi, rfl⟩ <;> rcases hl with rfl | rfl | rfl | ⟨j, hj, rfl⟩
    all_goals first
      | omega
      | (obtain ⟨⟨_, _⟩, -, _, _⟩ := hK i hi; omega)
      | (obtain ⟨⟨_, _⟩, -, _, _⟩ := hK j hj; omega)
      | (obtain ⟨⟨_, _⟩, -, _, _⟩ := hK i hi; obtain ⟨⟨_, _⟩, -, _, _⟩ := hK j hj; omega)
  have lay : ∀ x ∈ roundAs u.enter deg, ∀ y ∈ roundAs u.enter deg, x = y ∨ Sep x y := by
    intro x hx y hy
    obtain ⟨k, rfl, hk⟩ := mem x hx
    obtain ⟨l, rfl, hl⟩ := mem y hy
    have bk := bnd k hk
    have bl := bnd l hl
    rcases key k l hk hl with e | e
    · exact .inl (by rw [e])
    · right
      unfold Sep
      rw [toNat_adr (by omega), toNat_adr (by omega)]
      omega
  have ne : ∀ k l, P k → P l → k ≠ l → adr k ≠ adr l := fun k l hk hl e =>
    adr_ne (by have := bnd k hk; omega) (by have := bnd l hl; omega) e
  have pC : P claim := .inl rfl
  have pZ : P z := .inr (.inl rfl)
  have pT : P ((s.reg fp).toNat + 4072) := .inr (.inr (.inl rfl))
  have pK : ∀ i, i < deg → P (cs + 24 * i) := fun i hi => .inr (.inr (.inr ⟨i, hi, rfl⟩))
  obtain ⟨cu, eu, keep, -, -, -⟩ := roundF_spec F deg hdeg hv lay
    (by rw [e3, e1]; exact ne _ _ pZ pC hZC)
    (by rw [tT, e1]; exact ne _ _ pT pC (by omega))
    (by rw [tT, e3]; exact ne _ _ pT pZ (by omega))
    (fun i hi => by rw [tK i hi, e1]; obtain ⟨_, -, _, _⟩ := hK i hi; exact ne _ _ (pK i hi) pC (by omega))
    (fun i hi => by rw [tK i hi, tT]; obtain ⟨⟨_, _⟩, -, _, _⟩ := hK i hi; exact ne _ _ (pK i hi) pT (by omega))
    (by rw [em, e1]; exact cC) (by rw [em, e3]; exact cZ)
    (fun i hi => by rw [em, tK i hi]; exact (hK i hi).2.1)
  rw [e1] at cu
  rw [e1, em, e3, roundVal_congr _ _ hdeg (c' := fun j => eltAt s.mem.byte (adr (cs + 24 * j)))
    (fun j hj => by show eltAt _ (kAt u.enter j) = _; rw [tK j hj])] at eu
  rw [e1, tT, em] at keep
  refine ⟨by rw [leave_mem]; exact cu, by rw [leave_mem]; exact eu, fun y hy1 hy2 => ?_⟩
  rw [leave_mem]
  refine keep y (fun h' => hy2 (by unfold Within; rwa [UInt64.lt_iff_toNat_lt] at h')) (fun h' => hy1 ?_)
  have := y.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, sub_toNat, toNat_adr (by omega)] at h'
  simp only [UInt64.reduceToNat] at h'
  unfold InStack
  split at h' <;> omega

#assert_std_axioms SolanaLift.LastProof.stepOk_number SolanaLift.LastProof.stepOk_copy SolanaLift.LastProof.stepOk_same
  SolanaLift.LastProof.stepOk_setPool SolanaLift.LastProof.stepOk_name SolanaLift.LastProof.stepOk_grind
  SolanaLift.LastProof.stepOk_poolEnd SolanaLift.LastProof.stepOk_take SolanaLift.LastProof.stepOk_next
  SolanaLift.LastProof.stepOk_challenge SolanaLift.LastProof.stepOk_canon SolanaLift.LastProof.stepOk_round

end SolanaLift.LastProof
