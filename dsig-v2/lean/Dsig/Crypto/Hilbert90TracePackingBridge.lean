-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.Hilbert90TracePackingK192
import Dsig.Crypto.DovetailBitLift
import Dsig.LastProof.Wired
import Dsig.Tactics.KernelDecide
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.Hilbert90TracePackingBridge` — one bit vector, read by the binary side and by the prime side

A bit vector that both a binary-field proof and a prime-field proof speak of is committed twice in
different shapes, and each side reads it its own way.

* **The binary side** holds one element `X` of `GF(2^192)` and reads bit `i` as the trace coordinate
  `Tr(X · dual i)` (`binRead`, the bit plucker of Frigo–Shelat, ePrint 2026/2770, Lemma 3.2; by
  `Trace192.traceBits_eq_extBit` it is the bit `extBit X i` the opening's ring switch reads).
* **The prime side** holds cells of `Fp61` that its constraints make boolean
  (`Dsig.Piop.boolBitResidual`) and reads them as the number `Σ b_i 2^i` (`Dsig.Piop.packedBitsFp61`).

`bridgeCut_shared_bits_sound`: if the number the prime side's cells pack to is the number of the
binary side's first `n` coordinates, and `n ≤ 60`, then the cells are those coordinates, bit for bit
(`bridgeCut_shared_bit`). The bound is the one that makes `Σ b_i 2^i` injective modulo
`p61 = 2^61 - 2^54 + 1`: `2^60 < p61 < 2^61` (`primeNum_inj`). `bridgeCut_width_sharp`: at `n = 61`
the cells of `p61` itself pack to the number of the zero vector and differ from it, so `60` cannot be
raised. `bridgeCut_shared_bits_complete`: for every vector of at most `60` bits, its packing and its
cells satisfy the hypotheses and both readings return it.

**What the last proof reads.** `Dsig.LastProof.Wired` does not pack bits into a number. Its table
over the prime field's extension holds a value of `K192` as `3 × 64` cells, each a digit below five,
and the value is the digits modulo two (`memValue (memWord T) a`). `lastProof_value_bits`: the bit
the dual basis plucks from that value at `k` is the parity of the digit in word `k / 64`, place
`k % 64`. So a claim of the binary proofs about a trace coordinate of the value and a claim of the
last proof about a cell are claims about one bit, with no width bound: the reading is by parity, not
by a sum that could wrap. `lastProof_values_agree`: two tables that hold one value hold the same 192
parities.
-/

namespace Dsig.Crypto.Hilbert90TracePacking

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps LawfulCommRing

namespace Bridge

/-! ## The two readings -/

/-- The bit a boolean cell of `Fp61` holds. -/
def cellBit (b : Fp61) : Bool := decide (b.val = 1)

/-- The cell of a bit. -/
def bitCell (b : Bool) : Fp61 := if b then Fp61.one else Fp61.zero

/-- The number of a bit vector on the prime side: `Σ b_i 2^i` in `Fp61`. -/
def primeNum (bs : List Bool) : Fp61 := Fp61.ofNat (DovetailBitLift.binVal bs)

/-- The binary side's reading of the first `n` bits of a packed element: its trace coordinates
under the dual basis. -/
def binRead (X : K192) (n : Nat) : List Bool := (List.range n).map (traceBits Trace192.basis X)

/-- The packing of a bit vector on the binary side. -/
def packOf (bs : List Bool) : K192 := packBits Trace192.basis (fun i => bs.getD i false)

/-- `2^n ≤ p61` for `n ≤ 60`: `p61` lies between `2^60` and `2^61`. -/
theorem two_pow_le_p61 {n : Nat} (hn : n ≤ 60) : 2 ^ n ≤ p61 :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) (by decide)

theorem binVal_inj : ∀ (bs bs' : List Bool), bs.length = bs'.length →
    DovetailBitLift.binVal bs = DovetailBitLift.binVal bs' → bs = bs'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: bs, b' :: bs', hl, h => by
    have hb : b.toNat ≤ 1 := Bool.toNat_le b
    have hb' : b'.toNat ≤ 1 := Bool.toNat_le b'
    simp only [DovetailBitLift.binVal] at h
    have h1 : b.toNat = b'.toNat := by omega
    have h2 : DovetailBitLift.binVal bs = DovetailBitLift.binVal bs' := by omega
    have e1 : b = b' := by
      cases b <;> cases b' <;> first | rfl | exact absurd h1 (by decide)
    rw [e1, binVal_inj bs bs' (by simpa using hl) h2]

/-- **The prime-side number determines the bits, within the width bound**: two vectors of the same
length `n ≤ 60` with the same `Σ b_i 2^i` in `Fp61` are equal. -/
theorem primeNum_inj (n : Nat) (hn : n ≤ 60) (bs bs' : List Bool) (hl : bs.length = n)
    (hl' : bs'.length = n) (h : primeNum bs = primeNum bs') : bs = bs' := by
  have hp := two_pow_le_p61 hn
  have hb := DovetailBitLift.binVal_lt bs
  have hb' := DovetailBitLift.binVal_lt bs'
  rw [hl] at hb
  rw [hl'] at hb'
  have hv : (primeNum bs).val = (primeNum bs').val := by rw [h]
  have h1 : (primeNum bs).val = DovetailBitLift.binVal bs := Nat.mod_eq_of_lt (by omega)
  have h2 : (primeNum bs').val = DovetailBitLift.binVal bs' := Nat.mod_eq_of_lt (by omega)
  exact binVal_inj bs bs' (hl.trans hl'.symm) (by omega)

theorem cellBit_val {b : Fp61} (h : boolBitResidual b = CommRingOps.zero) :
    b.val = (cellBit b).toNat := by
  rcases (boolBitResidual_eq_zero_iff b).mp h with rfl | rfl <;> rfl

theorem bitsFp61ToNat_eq_binVal : ∀ cells : List Fp61,
    (∀ b ∈ cells, boolBitResidual b = CommRingOps.zero) →
    bitsFp61ToNat cells = DovetailBitLift.binVal (cells.map cellBit)
  | [], _ => rfl
  | b :: cells, h => by
    show b.val + 2 * bitsFp61ToNat cells
      = (cellBit b).toNat + 2 * DovetailBitLift.binVal (cells.map cellBit)
    rw [cellBit_val (h b List.mem_cons_self),
      bitsFp61ToNat_eq_binVal cells (fun x hx => h x (List.mem_cons_of_mem b hx))]

/-- Boolean cells within the width bound pack to the number of the bits they hold. -/
theorem packedBitsFp61_eq_primeNum (cells : List Fp61) (hn : cells.length ≤ 60)
    (hbool : ∀ b ∈ cells, boolBitResidual b = CommRingOps.zero) :
    packedBitsFp61 cells = primeNum (cells.map cellBit) := by
  have hp := two_pow_le_p61 hn
  have hlt := bitsFp61ToNat_lt_two_pow cells hbool
  apply Fp61.ext
  rw [packedBitsFp61_val_of_bool cells hp hbool]
  show bitsFp61ToNat cells = DovetailBitLift.binVal (cells.map cellBit) % p61
  rw [← bitsFp61ToNat_eq_binVal cells hbool, Nat.mod_eq_of_lt (by omega)]

/-! ## The bridge -/

/-- **One bit vector under both readings.** Let the binary side hold `X` in `GF(2^192)` and the
prime side `n ≤ 60` boolean cells of `Fp61`. If the cells pack to the number of `X`'s first `n`
trace coordinates (one equation of `Fp61`), then the cells are those coordinates. Hypotheses: `hn`
the width bound of `Fp61`; `hbool` what the prime side's bit constraints give; `hcut` the equation
the bridge checks. -/
theorem bridgeCut_shared_bits_sound (n : Nat) (hn : n ≤ 60) (X : K192) (cells : List Fp61)
    (hlen : cells.length = n) (hbool : ∀ b ∈ cells, boolBitResidual b = CommRingOps.zero)
    (hcut : packedBitsFp61 cells = primeNum (binRead X n)) :
    cells.map cellBit = binRead X n := by
  rw [packedBitsFp61_eq_primeNum cells (by omega) hbool] at hcut
  exact primeNum_inj n hn _ _ (by rw [List.length_map, hlen])
    (by unfold binRead; rw [List.length_map, List.length_range]) hcut

theorem getD_map_cellBit : ∀ (cells : List Fp61) (i : Nat),
    (cells.map cellBit).getD i false = cellBit (cells.getD i CommRingOps.zero)
  | [], i => by
    show ([] : List Bool).getD i false = cellBit (([] : List Fp61).getD i CommRingOps.zero)
    rw [List.getD_nil, List.getD_nil] <;> rfl
  | c :: cells, 0 => by
    show (cellBit c :: cells.map cellBit).getD 0 false
      = cellBit ((c :: cells).getD 0 CommRingOps.zero)
    rw [List.getD_cons_zero, List.getD_cons_zero]
  | c :: cells, i + 1 => by
    show (cellBit c :: cells.map cellBit).getD (i + 1) false
      = cellBit ((c :: cells).getD (i + 1) CommRingOps.zero)
    rw [List.getD_cons_succ, List.getD_cons_succ]
    exact getD_map_cellBit cells i

/-- **The two readings do not disagree in a bit**: under the hypotheses of
`bridgeCut_shared_bits_sound`, cell `i` holds the bit the dual basis plucks from `X` at `i`. -/
theorem bridgeCut_shared_bit (n : Nat) (hn : n ≤ 60) (X : K192) (cells : List Fp61)
    (hlen : cells.length = n) (hbool : ∀ b ∈ cells, boolBitResidual b = CommRingOps.zero)
    (hcut : packedBitsFp61 cells = primeNum (binRead X n)) (i : Nat) (hi : i < n) :
    cellBit (cells.getD i CommRingOps.zero) = traceBits Trace192.basis X i := by
  have h : (cells.map cellBit).getD i false = (binRead X n).getD i false := by
    rw [bridgeCut_shared_bits_sound n hn X cells hlen hbool hcut]
  have hR : (binRead X n).getD i false = traceBits Trace192.basis X i := by
    unfold binRead
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi] <;> rfl
  exact (getD_map_cellBit cells i).symm.trans (h.trans hR)

theorem cellBit_bitCell (b : Bool) : cellBit (bitCell b) = b := by cases b <;> rfl

theorem map_cellBit_bitCell : ∀ bs : List Bool, (bs.map bitCell).map cellBit = bs
  | [] => rfl
  | b :: bs => by
    show cellBit (bitCell b) :: (bs.map bitCell).map cellBit = b :: bs
    rw [cellBit_bitCell, map_cellBit_bitCell bs]

theorem bitCell_bool (b : Bool) : boolBitResidual (bitCell b) = CommRingOps.zero :=
  (boolBitResidual_eq_zero_iff _).mpr (by
    cases b with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl)

theorem range_map_getD (bs : List Bool) :
    (List.range bs.length).map (fun i => bs.getD i false) = bs := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2] <;> rfl

/-- The binary side reads back the bits it packed (Lemma 3.2 at each index). -/
theorem binRead_packOf (bs : List Bool) (hn : bs.length ≤ 192) :
    binRead (packOf bs) bs.length = bs := by
  have h : (List.range bs.length).map (traceBits Trace192.basis (packOf bs))
      = (List.range bs.length).map (fun i => bs.getD i false) :=
    List.map_congr_left (fun i hi =>
      dualBasis_bit_pluck_exact Trace192.basis (fun i => bs.getD i false) i
        (by have := List.mem_range.mp hi; omega))
  unfold binRead
  rw [h, range_map_getD]

/-- **The bridge is complete**: for a vector of at most `60` bits, its packing in `GF(2^192)` and
its cells in `Fp61` satisfy the hypotheses of `bridgeCut_shared_bits_sound`, and both readings
return the vector. -/
theorem bridgeCut_shared_bits_complete (bs : List Bool) (hn : bs.length ≤ 60) :
    (∀ b ∈ bs.map bitCell, boolBitResidual b = CommRingOps.zero) ∧
      (bs.map bitCell).length = bs.length ∧
      packedBitsFp61 (bs.map bitCell) = primeNum (binRead (packOf bs) bs.length) ∧
      binRead (packOf bs) bs.length = bs ∧ (bs.map bitCell).map cellBit = bs := by
  have hb : ∀ b ∈ bs.map bitCell, boolBitResidual b = CommRingOps.zero := by
    intro b hb
    obtain ⟨b0, _, rfl⟩ := List.mem_map.mp hb
    exact bitCell_bool b0
  have hr : binRead (packOf bs) bs.length = bs := binRead_packOf bs (by omega)
  refine ⟨hb, List.length_map _, ?_, hr, map_cellBit_bitCell bs⟩
  rw [hr, packedBitsFp61_eq_primeNum _ (by rw [List.length_map]; exact hn) hb, map_cellBit_bitCell]

/-- **The width bound is sharp**: with `61` cells the hypotheses of `bridgeCut_shared_bits_sound`
hold of the zero element and the cells of the bits of `p61`, which pack to `p61 = 0`, and the
readings differ. -/
theorem bridgeCut_width_sharp :
    ∃ (X : K192) (cells : List Fp61), cells.length = 61 ∧
      (∀ b ∈ cells, boolBitResidual b = CommRingOps.zero) ∧
      packedBitsFp61 cells = primeNum (binRead X 61) ∧ cells.map cellBit ≠ binRead X 61 :=
  ⟨zero, (DovetailBitLift.toBits 61 p61).map bitCell, by kernel_decide⟩

/-! ## What the last proof reads -/

section LastProof

open Dsig.LastProof

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

theorem getD_blockDigits (T : Nat → E) (r b i : Nat) (hi : i < 64) :
    (blockDigits T r b).getD i 0 = dig (T (cellAt r b i)) := by
  unfold blockDigits
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi] <;> rfl

/-- Bit `i` of the word at an address is the parity of the digit in cell `i` of its block. -/
theorem testBit_memWord (T : Nat → E) (a i : Nat) (hi : i < 64) :
    (memWord T a).val.testBit i = (dig (T (cellAt (a / 32) (a % 32) i)) % 2 == 1) := by
  unfold memWord
  rw [testBit_limbOf, getD_blockDigits T _ _ i hi, decide_eq_true hi, Bool.true_and]

/-- **The last proof's cells and the binary side's coordinates are one bit vector.** For the value
of `K192` that the table `T` holds at an address `a` (three words of a row, `a % 32 ≤ 29`), the bit
the dual basis plucks at `k < 192` is the parity of the digit in cell `k % 64` of word `k / 64`. -/
theorem lastProof_value_bits (T : Nat → E) (a : Nat) (ha : a % 32 ≤ 29) (k : Nat) (hk : k < 192) :
    traceBits Trace192.basis (memValue (memWord T) a) k
      = (dig (T (cellAt (a / 32) (a % 32 + k / 64) (k % 64))) % 2 == 1) := by
  have hi : k % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [Trace192.traceBits_eq_extBit _ k hk]
  unfold Dsig.Spine.extBit memValue
  rcases (show k / 64 = 0 ∨ k / 64 = 1 ∨ k / 64 = 2 by omega) with he | he | he
  · rw [he]
    show (memWord T a).val.testBit (k % 64) = _
    rw [testBit_memWord T a _ hi, Nat.add_zero]
  · rw [he]
    show (memWord T (a + 1)).val.testBit (k % 64) = _
    rw [testBit_memWord T (a + 1) _ hi, show (a + 1) / 32 = a / 32 by omega,
      show (a + 1) % 32 = a % 32 + 1 by omega]
  · rw [he]
    show (memWord T (a + 2)).val.testBit (k % 64) = _
    rw [testBit_memWord T (a + 2) _ hi, show (a + 2) / 32 = a / 32 by omega,
      show (a + 2) % 32 = a % 32 + 2 by omega]

/-- Two tables that hold one value of `K192` hold the same parities in its 192 cells: two accepted
readings of a value cannot disagree in a bit. -/
theorem lastProof_values_agree (T T' : Nat → E) (a a' : Nat) (ha : a % 32 ≤ 29) (ha' : a' % 32 ≤ 29)
    (h : memValue (memWord T) a = memValue (memWord T') a') (k : Nat) (hk : k < 192) :
    (dig (T (cellAt (a / 32) (a % 32 + k / 64) (k % 64))) % 2 == 1)
      = (dig (T' (cellAt (a' / 32) (a' % 32 + k / 64) (k % 64))) % 2 == 1) := by
  rw [← lastProof_value_bits T a ha k hk, ← lastProof_value_bits T' a' ha' k hk, h]

end LastProof

end Bridge

#assert_std_axioms Bridge.primeNum_inj Bridge.packedBitsFp61_eq_primeNum
  Bridge.bridgeCut_shared_bits_sound Bridge.bridgeCut_shared_bit Bridge.bridgeCut_shared_bits_complete
  Bridge.bridgeCut_width_sharp Bridge.lastProof_value_bits Bridge.lastProof_values_agree

end Dsig.Crypto.Hilbert90TracePacking
