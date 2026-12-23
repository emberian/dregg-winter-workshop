-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.KeccakRow
import Dsig.LastProof.Wired

/-!
# `Dsig.LastProof.KeccakTable` — `Keccak-p[1600, 12]` in 26 rows of the last proof's table

The table of `Dsig.LastProof.Wired` is rows of 32 words of 64 cells, a cell a digit below five and a word its digits read modulo two
(`memWord`). A state of the permutation is 25 words of one row, and a round is two rows: the table holds the state **after theta** of
each round, and the round's input is chi of the state after theta of the round before, a polynomial of three of its cells. Every cell
of a state is a bit. The permutation whose first state `A_0` is row `s`:

    row `s`             words 0 .. 24   `A_0`
    row `s + 2 j + 1`   words 0 .. 4    `P_j`, the parities of the five columns of `A_j`                      j = 0 .. 11
                        words 5 .. 9    `D_j`, the theta offsets
                        words 10 .. 14  the carries of the columns' sums
                        word 25         lane 0 of `A_j`, the round constant in it       (j ≥ 1)
                        word 27         the constant of round `j - 1`                  (j ≥ 1; fixed)
    row `s + 2 j + 2`   words 0 .. 24   `S_j`, the state after theta of round `j`                            j = 0 .. 11
    row `s + 25`        words 0 .. 24   `A_12`, the state after;  word 27: the constant of round 11 (fixed)

With `chi_l(S)` the polynomial `B0 + N - 2 B0 N`, `N = B2 - B1 B2`, of the three cells of `S` that rho and pi bring to lanes `l`,
`chi1 l`, `chi2 l` (`chiAt`; a bit when they are bits), `x xor y` the polynomial `x + y - 2 x y`, and `a_j[l]` the bit of `A_j` (the
cell of `A_0` for `j = 0`; for `j ≥ 1` the cell of word 25 when `l = 0` and `chi_l(S_(j-1))` otherwise), the equations of the cells are

    (columns)  P_j[x] + 2 c = the sum of the five a_j of column x,   and  P (P - 1) = 0        `col0Defect`, `colDefect`, `bitDefect`
    (theta)    D_j[x][z] = P_j[x - 1][z] xor P_j[x + 1][z - 1]                                  `thetaDefect`
    (iota)     a_j[0] = chi_0(S_(j-1)) xor the constant's cell                                  `iotaDefect`
    (sigma)    S_j[l] = a_j[l] xor D_j[l mod 5]                                                 `sigma0Defect`, `sigmaDefect`
    (out)      A_12[l] = chi_l(S_11), xor the constant's cell in lane 0                         `outDefect`

Each is a function of the cell and reads cells of its own row and of the two rows above. A term is a product of at most four cells.

* `perm_bits`, `perm_words`: in a table of digits whose first state is of bits and whose constants are `rc12`, where the equations hold
  at every cell (`PermHolds`) the 25 words of row `s + 25` are `keccakP12` of the 25 of row `s`. `p` is any number above nine below
  which the numbers are distinct in the field: only the columns' sums are read over the integers.
* `fillPerm`, `fillPerm_perm`: such a table exists for every first state, at the rows above; so the statement is of something.
-/

namespace Dsig.LastProof

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.BinField Dsig.Crypto.DovetailBitLift
open CommRingOps LawfulCommRing
open Dsig.Emit
open Dsig.Emit.MlDsa (kn piSrc rhoSrc parB dB thB eB roundB)

section KeccakTable

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-! ## Words of the table, by their digits -/

/-- Cell `u` of the word at address `a`. -/
def wordCell (a u : Nat) : Nat := cellAt (a / 32) (a % 32) u

/-- Digit `u` of the word at address `a`. -/
def wordDig (T : Nat → E) (a u : Nat) : Nat := dig (T (wordCell a u))

theorem wordCell_lt {k a u : Nat} (ha : a < 32 * 2 ^ k) (hu : u < 64) : wordCell a u < 2 ^ (11 + k) :=
  cellAt_lt (Nat.div_lt_of_lt_mul ha) (Nat.mod_lt _ (by omega)) hu

theorem wordDig_le (T : Nat → E) (a u : Nat) : wordDig T a u ≤ 4 := dig_le _

/-- A cell of a table of digits is its digit. -/
theorem cell_dig {T : Nat → E} {k : Nat} (hT : Cells T (11 + k)) {a u : Nat} (ha : a < 32 * 2 ^ k) (hu : u < 64) :
    T (wordCell a u) = natToRing (wordDig T a u) :=
  (natToRing_dig (hT _ (wordCell_lt ha hu))).symm

/-- The cell of word `b` of row `r`. -/
theorem wordCell_row (r b u : Nat) (hb : b < 32) : wordCell (32 * r + b) u = cellAt r b u := by
  unfold wordCell
  rw [show (32 * r + b) / 32 = r by omega, show (32 * r + b) % 32 = b by omega]

theorem wordDig_row (T : Nat → E) (r l z : Nat) (hl : l < 32) : wordDig T (32 * r + l) z = dig (T (cellAt r l z)) := by
  unfold wordDig
  rw [wordCell_row r l z hl]

/-- Bit `u` of the word at an address is its digit `u` read modulo two. -/
theorem testBit_memWord (T : Nat → E) (a u : Nat) (hu : u < 64) : (memWord T a).val.testBit u = odd (wordDig T a u) := by
  unfold memWord
  rw [testBit_limbOf, decide_eq_true hu, Bool.true_and]
  unfold blockDigits
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
  rfl

theorem bitE_true : (bitE true : E) = one := rfl
theorem bitE_false : (bitE false : E) = zero := rfl

theorem bitE_nat (b : Bool) : (bitE b : E) = natToRing b.toNat := by
  cases b
  · rfl
  · exact natToRing_one'.symm

theorem sumTo_natToRing (f : Nat → Nat) : ∀ n, sumTo (fun y => (natToRing (f y) : E)) n = natToRing ((List.range n).map f).sum
  | 0 => rfl
  | n + 1 => by
    show add (sumTo (fun y => (natToRing (f y) : E)) n) (natToRing (f n)) = _
    rw [sumTo_natToRing f n, List.range_succ, List.map_append, List.sum_append, natToRing_add]
    simp

theorem mod_two_of_odd {d : Nat} {b : Bool} (h : odd d = b) : d % 2 = b.toNat := by
  unfold odd at h
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
  · rw [h0] at h ⊢
    subst h
    rfl
  · rw [h1] at h ⊢
    subst h
    rfl

/-! ## The words as a state -/

/-- A state by its lanes. -/
def stateOfLanes (f : Nat → UInt64) : KeccakState :=
  { a00 := f 0, a01 := f 1, a02 := f 2, a03 := f 3, a04 := f 4, a05 := f 5, a06 := f 6, a07 := f 7, a08 := f 8, a09 := f 9, a10 := f 10, a11 := f 11, a12 := f 12, a13 := f 13, a14 := f 14, a15 := f 15, a16 := f 16, a17 := f 17, a18 := f 18, a19 := f 19, a20 := f 20, a21 := f 21, a22 := f 22, a23 := f 23, a24 := f 24 }

theorem getLaneKs_stateOfLanes (f : Nat → UInt64) (l : Nat) (hl : l < 25) : getLaneKs (stateOfLanes f) l = f l := by
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
  | _ + 25, h => omega

/-- The word at an address, as the machine's. -/
def wordU (T : Nat → E) (a : Nat) : UInt64 := UInt64.ofNat (memWord T a).val

theorem bit_wordU (T : Nat → E) (a u : Nat) (hu : u < 64) : (wordU T a).toBitVec.getLsbD u = odd (wordDig T a u) := by
  show (BitVec.ofNat 64 (memWord T a).val).getLsbD u = _
  rw [BitVec.getLsbD_ofNat, decide_eq_true hu, Bool.true_and, testBit_memWord T a u hu]

/-- The state in the 25 words of row `r`. -/
def rowState (T : Nat → E) (r : Nat) : KeccakState := stateOfLanes fun l => wordU T (32 * r + l)

theorem stateBit_rowState (T : Nat → E) (r l z : Nat) (hl : l < 25) (hz : z < 64) :
    stateBit (rowState T r) (64 * l + z) = odd (dig (T (cellAt r l z))) := by
  unfold stateBit rowState
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega, getLaneKs_stateOfLanes _ _ hl, bit_wordU T _ z hz,
    wordDig_row T r l z (by omega)]

/-! ## Bits in the field -/

/-- `x xor y` on bits: `x + y - 2 x y`. -/
def xorE (x y : E) : E := sub (add x y) (mul (natToRing 2) (mul x y))

/-- Chi on bits: `B0 xor N`, `N = B2 - B1 B2`. -/
def chiE (b0 b1 b2 : E) : E := xorE b0 (sub b2 (mul b1 b2))

/-- `x (x - 1)`: zero on a bit, and in a field nowhere else. -/
def bitDefect (x : E) : E := mul x (sub x one)

theorem xorE_bit (x y : Bool) : xorE (bitE x : E) (bitE y) = bitE (x ^^ y) := by
  cases x <;> cases y <;> simp only [xorE, bitE, natToRing, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] <;> field_alg

theorem chiE_bit (x y z : Bool) : chiE (bitE x : E) (bitE y) (bitE z) = bitE (chiB x y z) := by
  have hN : sub (bitE z : E) (mul (bitE y) (bitE z)) = bitE (!y && z) := by
    cases y <;> cases z <;> simp only [bitE, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte] <;> field_alg
  unfold chiE chiB
  rw [hN, xorE_bit]

/-- A cell that satisfies the bit equation is the bit its digit reads as. -/
theorem bit_of_defect {x : E} (h : bitDefect x = zero) : x = bitE (odd (dig x)) := by
  rcases LawfulIntegralDomain.mul_eq_zero _ _ h with h0 | h1
  · rw [h0]
    show (zero : E) = bitE (odd (dig (bitE false : E)))
    rw [dig_bitE]
    rfl
  · rw [LawfulCommRing.eq_of_sub_eq_zero h1]
    show (one : E) = bitE (odd (dig (bitE true : E)))
    rw [dig_bitE]
    rfl

theorem bitDefect_bit (b : Bool) : bitDefect (bitE b : E) = zero := by
  cases b <;> simp only [bitDefect, bitE, Bool.false_eq_true, ↓reduceIte] <;> field_alg

/-! ## The equations of a round, by the cell -/

/-- The cell rho and pi bring to place `z` of lane `i`, of a state held in row `q`. -/
def srcCell (q i z : Nat) : Nat := cellAt q (piSrc i) (rhoSrc (piSrc i) z)

/-- Chi of lane `l` at place `z` of the state after theta held in row `q`: a polynomial of three of its cells. -/
def chiAt (T : Nat → E) (q l z : Nat) : E := chiE (T (srcCell q l z)) (T (srcCell q (chi1 l) z)) (T (srcCell q (chi2 l) z))

/-- (columns) of the first round, at the parity of column `x` in row `r`: the first state is the row above. -/
def col0Defect (T : Nat → E) (r x z : Nat) : E :=
  sub (add (T (cellAt r x z)) (mul (natToRing 2) (T (cellAt r (10 + x) z)))) (sumTo (fun y => T (cellAt (r - 1) (x + 5 * y) z)) 5)

/-- Place `z` of lane `l` of the input of the round whose offsets are row `r`, a later round's: the cell of word 25 for lane 0, and chi of
the state after theta in the row above otherwise. -/
def inAt (T : Nat → E) (r l z : Nat) : E := if l = 0 then T (cellAt r 25 z) else chiAt T (r - 1) l z

/-- (columns) of a later round, at the parity of column `x` in row `r`. -/
def colDefect (T : Nat → E) (r x z : Nat) : E :=
  sub (add (T (cellAt r x z)) (mul (natToRing 2) (T (cellAt r (10 + x) z)))) (sumTo (fun y => inAt T r (x + 5 * y) z) 5)

/-- (theta) at the offset in word `b = 5 + x` of row `r`: the parities of columns `x - 1`, and `x + 1` one place back. -/
def thetaDefect (T : Nat → E) (r b z : Nat) : E :=
  sub (T (cellAt r b z)) (xorE (T (cellAt r ((b + 4) % 5) z)) (T (cellAt r ((b + 1) % 5) ((z + 63) % 64))))

/-- (iota) at word 25 of row `r`: lane 0 of the round's input, the constant of the round before (word 27 of the row) in it. -/
def iotaDefect (T : Nat → E) (r z : Nat) : E := sub (T (cellAt r 25 z)) (xorE (chiAt T (r - 1) 0 z) (T (cellAt r 27 z)))

/-- (sigma) of the first round at lane `l` of row `r`: the first state two rows up, the offsets one. -/
def sigma0Defect (T : Nat → E) (r l z : Nat) : E :=
  sub (T (cellAt r l z)) (xorE (T (cellAt (r - 2) l z)) (T (cellAt (r - 1) (5 + l % 5) z)))

/-- (sigma) of a later round at lane `l` of row `r`: chi of the state after theta two rows up (lane 0 from word 25 of the row above),
the offsets one row up. -/
def sigmaDefect (T : Nat → E) (r l z : Nat) : E :=
  sub (T (cellAt r l z))
    (xorE (if l = 0 then T (cellAt (r - 1) 25 z) else chiAt T (r - 2) l z) (T (cellAt (r - 1) (5 + l % 5) z)))

/-- (out) at lane `l` of row `r`: chi of the state after theta in the row above, the last constant (word 27 of the row) in lane 0. -/
def outDefect (T : Nat → E) (r l z : Nat) : E :=
  sub (T (cellAt r l z)) (if l = 0 then xorE (chiAt T (r - 1) 0 z) (T (cellAt r 27 z)) else chiAt T (r - 1) l z)

/-! ## What the rows hold -/

/-- Row `q` holds the bits `g`. -/
def HoldsBits (T : Nat → E) (q : Nat) (g : Nat → Bool) : Prop := ∀ l z, l < 25 → z < 64 → T (cellAt q l z) = bitE (g (64 * l + z))

/-- Row `q` holds the state after theta of the bits `g`. -/
def HoldsTheta (T : Nat → E) (q : Nat) (g : Nat → Bool) : Prop := ∀ l z, l < 25 → z < 64 → T (cellAt q l z) = bitE (thB g l z)

theorem piSrc_lt (i : Nat) : piSrc i < 25 := by
  unfold piSrc
  omega

theorem rhoSrc_lt (l z : Nat) : rhoSrc l z < 64 := Nat.mod_lt _ (by decide)

variable {T : Nat → E}

/-- Chi of a row that holds a state after theta is chi of its bits. -/
theorem chiAt_bits {q : Nat} {g : Nat → Bool} (hS : HoldsTheta T q g) (l z : Nat) :
    chiAt T q l z = bitE (chiB (eB g l z) (eB g (chi1 l) z) (eB g (chi2 l) z)) := by
  unfold chiAt srcCell
  rw [hS _ _ (piSrc_lt _) (rhoSrc_lt _ _), hS _ _ (piSrc_lt _) (rhoSrc_lt _ _), hS _ _ (piSrc_lt _) (rhoSrc_lt _ _), chiE_bit]
  rfl

/-- The input of a later round, as its offsets' row reads it, is the round before's output. -/
theorem inAt_bits {r : Nat} {g : Nat → Bool} {rc : UInt64} (hS : HoldsTheta T (r - 1) g)
    (hrc : ∀ z, z < 64 → T (cellAt r 27 z) = bitE (rc.toNat.testBit z)) (hio : ∀ z, z < 64 → iotaDefect T r z = zero)
    (l z : Nat) (hz : z < 64) : inAt T r l z = bitE (roundB g rc (64 * l + z)) := by
  unfold inAt
  rw [roundB_chi g rc l z hz]
  by_cases h0 : l = 0
  · subst h0
    rw [ite_eq_left rfl, LawfulCommRing.eq_of_sub_eq_zero (hio z hz), chiAt_bits hS, hrc z hz, xorE_bit]
    rfl
  · rw [ite_eq_right h0, chiAt_bits hS, decide_eq_false h0, Bool.false_and, Bool.xor_false]

/-- **A column.** A bit `P` and a digit `c` with `P + 2 c` the sum of the five bits of a column: `P` is the column's parity. -/
theorem par_of_col (p : Nat) (hp : 9 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    {P c : E} (hc : ∃ d, d ≤ 4 ∧ c = natToRing d) (hP : bitDefect P = zero) (g : Nat → Bool) (x z : Nat)
    (h : sub (add P (mul (natToRing 2) c)) (sumTo (fun y => bitE (g (64 * (x + 5 * y) + z))) 5) = zero) :
    P = bitE (parB g x z) := by
  obtain ⟨d, hd, rfl⟩ := hc
  have hsum : sumTo (fun y => (bitE (g (64 * (x + 5 * y) + z)) : E)) 5 = natToRing (colSum g x z) := by
    rw [sumTo_congr 5 (fun y _ => bitE_nat (g (64 * (x + 5 * y) + z))), sumTo_natToRing]
    rfl
  have hb := bit_of_defect hP
  rw [hb, hsum, bitE_nat, ← natToRing_mul, ← natToRing_add] at h
  have h5 := colSum_le g x z
  have h1 := Bool.toNat_le (odd (dig P))
  have hnat := hinj _ _ (by omega) (by omega) (LawfulCommRing.eq_of_sub_eq_zero h)
  have ho := congrArg odd hnat
  rw [odd_add_two_mul, odd_toNat, odd_colSum] at ho
  rw [hb, ho]

/-- **The offsets of a round.** With the round's input bits `g` as the row reads them, a row of digits that satisfies (columns) and
(theta) holds the offsets `dB g` in its words 5 to 9. -/
theorem offsets_of_defects (p : Nat) (hp : 9 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    {k r : Nat} (hT : Cells T (11 + k)) (hr : r < 2 ^ k) (g : Nat → Bool) (a : Nat → Nat → E)
    (ha : ∀ l z, l < 25 → z < 64 → a l z = bitE (g (64 * l + z)))
    (hcol : ∀ x z, x < 5 → z < 64 →
      sub (add (T (cellAt r x z)) (mul (natToRing 2) (T (cellAt r (10 + x) z)))) (sumTo (fun y => a (x + 5 * y) z) 5) = zero)
    (hbit : ∀ x z, x < 5 → z < 64 → bitDefect (T (cellAt r x z)) = zero)
    (hth : ∀ x z, x < 5 → z < 64 → thetaDefect T r (5 + x) z = zero) :
    ∀ x z, x < 5 → z < 64 → T (cellAt r (5 + x) z) = bitE (dB g x z) := by
  have hP : ∀ x z, x < 5 → z < 64 → T (cellAt r x z) = bitE (parB g x z) := by
    intro x z hx hz
    refine par_of_col p hp hinj (hT _ (cellAt_lt hr (show 10 + x < 32 by omega) hz)) (hbit x z hx hz) g x z ?_
    rw [← sumTo_congr 5 (fun y hy => ha (x + 5 * y) z (by omega) hz)]
    exact hcol x z hx hz
  intro x z hx hz
  have h := LawfulCommRing.eq_of_sub_eq_zero (hth x z hx hz)
  rw [h, hP _ _ (Nat.mod_lt _ (by decide)) hz, hP _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), xorE_bit,
    show (5 + x + 4) % 5 = (x + 4) % 5 by omega, show (5 + x + 1) % 5 = (x + 1) % 5 by omega]
  rfl

/-- (sigma) of the first round: the row holds the state after theta of the first state. -/
theorem sigma0_holds {r : Nat} {g : Nat → Bool} (hA : HoldsBits T (r - 2) g)
    (hD : ∀ x z, x < 5 → z < 64 → T (cellAt (r - 1) (5 + x) z) = bitE (dB g x z))
    (hs : ∀ l z, l < 25 → z < 64 → sigma0Defect T r l z = zero) : HoldsTheta T r g := by
  intro l z hl hz
  rw [LawfulCommRing.eq_of_sub_eq_zero (hs l z hl hz), hA l z hl hz, hD _ z (Nat.mod_lt _ (by decide)) hz, xorE_bit]
  rfl

/-- (sigma) of a later round: the row holds the state after theta of the round before's output. -/
theorem sigma_holds {r : Nat} {g : Nat → Bool} {rc : UInt64} (hS : HoldsTheta T (r - 2) g)
    (ha0 : ∀ z, z < 64 → T (cellAt (r - 1) 25 z) = bitE (roundB g rc (64 * 0 + z)))
    (hD : ∀ x z, x < 5 → z < 64 → T (cellAt (r - 1) (5 + x) z) = bitE (dB (roundB g rc) x z))
    (hs : ∀ l z, l < 25 → z < 64 → sigmaDefect T r l z = zero) : HoldsTheta T r (roundB g rc) := by
  intro l z hl hz
  rw [LawfulCommRing.eq_of_sub_eq_zero (hs l z hl hz), hD _ z (Nat.mod_lt _ (by decide)) hz]
  have ha : (if l = 0 then T (cellAt (r - 1) 25 z) else chiAt T (r - 2) l z) = bitE (roundB g rc (64 * l + z)) := by
    by_cases h0 : l = 0
    · subst h0
      rw [ite_eq_left rfl, ha0 z hz]
    · rw [ite_eq_right h0, chiAt_bits hS, roundB_chi g rc l z hz, decide_eq_false h0, Bool.false_and, Bool.xor_false]
  rw [ha, xorE_bit]
  rfl

/-- (out): the row holds the last round's output. -/
theorem out_holds {r : Nat} {g : Nat → Bool} {rc : UInt64} (hS : HoldsTheta T (r - 1) g)
    (hrc : ∀ z, z < 64 → T (cellAt r 27 z) = bitE (rc.toNat.testBit z))
    (ho : ∀ l z, l < 25 → z < 64 → outDefect T r l z = zero) : HoldsBits T r (roundB g rc) := by
  intro l z hl hz
  rw [LawfulCommRing.eq_of_sub_eq_zero (ho l z hl hz), roundB_chi g rc l z hz]
  by_cases h0 : l = 0
  · subst h0
    rw [ite_eq_left rfl, chiAt_bits hS, hrc z hz, xorE_bit]
    rfl
  · rw [ite_eq_right h0, chiAt_bits hS, decide_eq_false h0, Bool.false_and, Bool.xor_false]

/-! ## Twelve rounds -/

/-- The equations of the rows of the permutation whose first state is row `s`, and its constants. -/
structure PermHolds (T : Nat → E) (s : Nat) : Prop where
  col0 : ∀ x z, x < 5 → z < 64 → col0Defect T (s + 1) x z = zero
  bit0 : ∀ x z, x < 5 → z < 64 → bitDefect (T (cellAt (s + 1) x z)) = zero
  theta0 : ∀ x z, x < 5 → z < 64 → thetaDefect T (s + 1) (5 + x) z = zero
  sigma0 : ∀ l z, l < 25 → z < 64 → sigma0Defect T (s + 2) l z = zero
  rc : ∀ j z, j < 12 → z < 64 → T (cellAt (s + 2 * j + 3) 27 z) = bitE ((rc12.getD j 0).toNat.testBit z)
  col : ∀ j x z, j < 11 → x < 5 → z < 64 → colDefect T (s + 2 * j + 3) x z = zero
  bit : ∀ j x z, j < 11 → x < 5 → z < 64 → bitDefect (T (cellAt (s + 2 * j + 3) x z)) = zero
  theta : ∀ j x z, j < 11 → x < 5 → z < 64 → thetaDefect T (s + 2 * j + 3) (5 + x) z = zero
  iota : ∀ j z, j < 11 → z < 64 → iotaDefect T (s + 2 * j + 3) z = zero
  sigma : ∀ j l z, j < 11 → l < 25 → z < 64 → sigmaDefect T (s + 2 * j + 4) l z = zero
  out : ∀ l z, l < 25 → z < 64 → outDefect T (s + 25) l z = zero

/-- The state after theta of each round is in its row. -/
theorem perm_thetas (p : Nat) (hp : 9 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    {k s : Nat} (hT : Cells T (11 + k)) (hs : s + 25 < 2 ^ k) (hP : PermHolds T s) (f : Nat → Bool) (hA : HoldsBits T s f) :
    ∀ j, j < 12 → HoldsTheta T (s + 2 * j + 2) (stAfter f j)
  | 0, _ => by
    have hD := offsets_of_defects p hp hinj hT (show s + 1 < 2 ^ k by omega) f (fun l z => T (cellAt (s + 1 - 1) l z))
      (fun l z hl hz => hA l z hl hz) hP.col0 hP.bit0 hP.theta0
    exact sigma0_holds (r := s + 2) hA hD hP.sigma0
  | j + 1, hj => by
    have ih := perm_thetas p hp hinj hT hs hP f hA j (by omega)
    have hS1 : HoldsTheta T (s + 2 * j + 3 - 1) (stAfter f j) := ih
    have hin := inAt_bits hS1 (fun z hz => hP.rc j z (by omega) hz) (fun z hz => hP.iota j z (by omega) hz)
    have hD := offsets_of_defects p hp hinj hT (show s + 2 * j + 3 < 2 ^ k by omega) (stAfter f (j + 1)) (inAt T (s + 2 * j + 3))
      (fun l z _ hz => hin l z hz) (fun x z hx hz => hP.col j x z (by omega) hx hz) (fun x z hx hz => hP.bit j x z (by omega) hx hz)
      (fun x z hx hz => hP.theta j x z (by omega) hx hz)
    have hS2 : HoldsTheta T (s + 2 * j + 4 - 2) (stAfter f j) := ih
    have h := sigma_holds (r := s + 2 * j + 4) (rc := rc12.getD j 0) hS2
      (fun z hz => by
        have h0 := hin 0 z hz
        unfold inAt at h0
        rwa [ite_eq_left rfl] at h0)
      hD (fun l z hl hz => hP.sigma j l z (by omega) hl hz)
    exact h

/-- **Twelve rounds of the table, on bits.** Where the first state's row holds the bits `f`, the last row holds
`Keccak-p[1600, 12]` of them. -/
theorem perm_bits (p : Nat) (hp : 9 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    {k s : Nat} (hT : Cells T (11 + k)) (hs : s + 25 < 2 ^ k) (hP : PermHolds T s) (f : Nat → Bool) (hA : HoldsBits T s f) :
    HoldsBits T (s + 25) (keccakP12Bits f) := by
  have hS : HoldsTheta T (s + 25 - 1) (stAfter f 11) := perm_thetas p hp hinj hT hs hP f hA 11 (by omega)
  exact out_holds hS (fun z hz => hP.rc 11 z (by omega) hz) hP.out

/-- **A permutation of the table, by its words.** With the first state's cells bits, the 25 words of row `s + 25` are `keccakP12` of
the 25 of row `s`. -/
theorem perm_words (p : Nat) (hp : 9 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    {k s : Nat} (hT : Cells T (11 + k)) (hs : s + 25 < 2 ^ k) (hP : PermHolds T s)
    (hA : ∀ l z, l < 25 → z < 64 → bitDefect (T (cellAt s l z)) = zero) :
    rowState T (s + 25) = keccakP12 (rowState T s) := by
  have hB := perm_bits p hp hinj hT hs hP (stateBit (rowState T s)) (fun l z hl hz => by
    rw [stateBit_rowState T s l z hl hz]
    exact bit_of_defect (hA l z hl hz))
  apply state_ext
  intro n hn
  have hl : n / 64 < 25 := by omega
  have hz : n % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [stateBit_keccakP12 _ n hn, ← show 64 * (n / 64) + n % 64 = n by omega, stateBit_rowState T _ _ _ hl hz, hB _ _ hl hz, dig_bitE,
    odd_toNat]


/-! ## The honest table -/

/-- Cell `u` of word `b` of row `q` of the honest rows of a permutation on the bits `f`: the first state in row 0; each round's parities,
offsets and carries in an odd row, with lane 0 of its input and the constant of the round before from the second round on; the state
after theta in the even row after; the state after in row 25 with the last constant. -/
def fillRow (f : Nat → Bool) (q b u : Nat) : E :=
  if q = 0 then (if b < 25 then bitE (f (64 * b + u)) else zero)
  else if q = 25 then
    (if b < 25 then bitE (keccakP12Bits f (64 * b + u)) else if b = 27 then bitE ((rc12.getD 11 0).toNat.testBit u) else zero)
  else if 25 < q then zero
  else if q % 2 = 1 then
    (if b < 5 then bitE (parB (stAfter f (q / 2)) b u)
     else if b < 10 then bitE (dB (stAfter f (q / 2)) (b - 5) u)
     else if b < 15 then natToRing (colSum (stAfter f (q / 2)) (b - 10) u / 2)
     else if b = 25 ∧ 2 < q then bitE (stAfter f (q / 2) (64 * 0 + u))
     else if b = 27 ∧ 2 < q then bitE ((rc12.getD (q / 2 - 1) 0).toNat.testBit u)
     else zero)
  else (if b < 25 then bitE (thB (stAfter f (q / 2 - 1)) b u) else zero)

/-- The honest table of the permutation of the bits `f` whose first state is row `s`; zero in every other row. -/
def fillPerm (s : Nat) (f : Nat → Bool) (x : Nat) : E :=
  if x / 2048 < s then zero else fillRow f (x / 2048 - s) (x % 32) (x / 32 % 64)

theorem fillRow_digit (f : Nat → Bool) (q b u : Nat) : ∃ d, d ≤ 4 ∧ (fillRow f q b u : E) = natToRing d := by
  have hb : ∀ c : Bool, ∃ d, d ≤ 4 ∧ (bitE c : E) = natToRing d := fun c =>
    ⟨c.toNat, Nat.le_trans (Bool.toNat_le c) (by omega), bitE_nat c⟩
  have hz : ∃ d, d ≤ 4 ∧ (zero : E) = natToRing d := ⟨0, by omega, rfl⟩
  unfold fillRow
  repeat' split
  all_goals first
    | exact hb _
    | exact hz
    | exact ⟨_, by have := colSum_le (stAfter f (q / 2)) (b - 10) u; omega, rfl⟩

/-- The honest table is of digits. -/
theorem fillPerm_cells (s : Nat) (f : Nat → Bool) (n : Nat) : Cells (fillPerm s f : Nat → E) n := by
  intro x _
  unfold fillPerm
  split
  · exact ⟨0, by omega, rfl⟩
  · exact fillRow_digit f _ _ _

theorem fillPerm_at (s : Nat) (f : Nat → Bool) (q b u : Nat) (hb : b < 32) (hu : u < 64) :
    (fillPerm s f (cellAt (s + q) b u) : E) = fillRow f q b u := by
  unfold fillPerm cellAt
  rw [show (b + 32 * u + 2048 * (s + q)) / 2048 = s + q by omega, show (b + 32 * u + 2048 * (s + q)) % 32 = b by omega,
    show (b + 32 * u + 2048 * (s + q)) / 32 % 64 = u by omega, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The five bits of a column, in the field. -/
theorem sum_col_bits (g : Nat → Bool) (x z : Nat) :
    sumTo (fun y => (bitE (g (64 * (x + 5 * y) + z)) : E)) 5 = natToRing (colSum g x z) := by
  rw [sumTo_congr 5 (fun y _ => bitE_nat (g (64 * (x + 5 * y) + z))), sumTo_natToRing]
  rfl

/-- A column's parity and the honest carry satisfy (columns). -/
theorem col_honest (g : Nat → Bool) (x z : Nat) :
    sub (add (bitE (parB g x z) : E) (mul (natToRing 2) (natToRing (colSum g x z / 2)))) (natToRing (colSum g x z)) = zero := by
  have h := mod_two_of_odd (odd_colSum g x z)
  rw [bitE_nat, ← natToRing_mul, ← natToRing_add, show (parB g x z).toNat + 2 * (colSum g x z / 2) = colSum g x z by omega]
  exact sub_self _

/-- What the honest rows hold. -/
theorem fillPerm_holds (s : Nat) (f : Nat → Bool) :
    HoldsBits (fillPerm s f : Nat → E) s f ∧
    (∀ j x z, j < 12 → x < 5 → z < 64 → (fillPerm s f (cellAt (s + 2 * j + 1) x z) : E) = bitE (parB (stAfter f j) x z)) ∧
    (∀ j x z, j < 12 → x < 5 → z < 64 → (fillPerm s f (cellAt (s + 2 * j + 1) (5 + x) z) : E) = bitE (dB (stAfter f j) x z)) ∧
    (∀ j x z, j < 12 → x < 5 → z < 64 →
      (fillPerm s f (cellAt (s + 2 * j + 1) (10 + x) z) : E) = natToRing (colSum (stAfter f j) x z / 2)) ∧
    (∀ j z, j < 11 → z < 64 → (fillPerm s f (cellAt (s + 2 * j + 3) 25 z) : E) = bitE (stAfter f (j + 1) (64 * 0 + z))) ∧
    (∀ j z, j < 12 → z < 64 → (fillPerm s f (cellAt (s + 2 * j + 3) 27 z) : E) = bitE ((rc12.getD j 0).toNat.testBit z)) ∧
    (∀ j, j < 12 → HoldsTheta (fillPerm s f : Nat → E) (s + 2 * j + 2) (stAfter f j)) ∧
    HoldsBits (fillPerm s f : Nat → E) (s + 25) (keccakP12Bits f) := by
  refine ⟨fun l z hl hz => ?_, fun j x z hj hx hz => ?_, fun j x z hj hx hz => ?_, fun j x z hj hx hz => ?_, fun j z hj hz => ?_,
    fun j z hj hz => ?_, fun j hj l z hl hz => ?_, fun l z hl hz => ?_⟩
  · refine (fillPerm_at s f 0 l z (by omega) hz).trans ?_
    unfold fillRow
    rw [ite_eq_left rfl, ite_eq_left hl]
  · rw [show s + 2 * j + 1 = s + (2 * j + 1) by omega, fillPerm_at s f _ x z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hx,
      show (2 * j + 1) / 2 = j by omega]
  · rw [show s + 2 * j + 1 = s + (2 * j + 1) by omega, fillPerm_at s f _ (5 + x) z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show (2 * j + 1) / 2 = j by omega, show 5 + x - 5 = x by omega]
  · rw [show s + 2 * j + 1 = s + (2 * j + 1) by omega, fillPerm_at s f _ (10 + x) z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), show (2 * j + 1) / 2 = j by omega, show 10 + x - 10 = x by omega]
  · rw [show s + 2 * j + 3 = s + (2 * j + 3) by omega, fillPerm_at s f _ 25 z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega⟩, show (2 * j + 3) / 2 = j + 1 by omega]
  · rw [show s + 2 * j + 3 = s + (2 * j + 3) by omega, fillPerm_at s f _ 27 z (by omega) hz]
    unfold fillRow
    by_cases h11 : j = 11
    · subst h11
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega⟩,
        show (2 * j + 3) / 2 - 1 = j by omega]
  · rw [show s + 2 * j + 2 = s + (2 * j + 2) by omega, fillPerm_at s f _ l z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hl,
      show (2 * j + 2) / 2 - 1 = j by omega]
  · rw [fillPerm_at s f 25 l z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left hl]

/-- **The rows can always be filled.** For every first state `f` and every row `s` with 26 rows from it in the table, the honest table is
of digits, holds `f` in the 25 words of row `s`, has each constant in its place and satisfies every equation of the twelve rounds
(`PermHolds`); its last row holds `Keccak-p[1600, 12]` of `f`. -/
theorem fillPerm_perm (s : Nat) (f : Nat → Bool) :
    (∀ n, Cells (fillPerm s f : Nat → E) n) ∧ HoldsBits (fillPerm s f : Nat → E) s f ∧ PermHolds (fillPerm s f : Nat → E) s ∧
    HoldsBits (fillPerm s f : Nat → E) (s + 25) (keccakP12Bits f) := by
  obtain ⟨hA, hP, hD, hC, ha0, hrc, hS, hO⟩ := fillPerm_holds (E := E) s f
  have hin : ∀ j l z, j < 11 → z < 64 →
      inAt (fillPerm s f : Nat → E) (s + 2 * j + 3) l z = bitE (stAfter f (j + 1) (64 * l + z)) := by
    intro j l z hj hz
    unfold inAt
    show _ = bitE (roundB (stAfter f j) (rc12.getD j 0) (64 * l + z))
    rw [roundB_chi _ _ l z hz]
    by_cases h0 : l = 0
    · subst h0
      rw [ite_eq_left rfl, ha0 j z hj hz]
      show bitE (roundB (stAfter f j) (rc12.getD j 0) (64 * 0 + z)) = _
      rw [roundB_chi _ _ 0 z hz]
    · rw [ite_eq_right h0, chiAt_bits (q := s + 2 * j + 3 - 1) (hS j (by omega)), decide_eq_false h0, Bool.false_and, Bool.xor_false]
  have hth : ∀ j x z, j < 12 → x < 5 → z < 64 → thetaDefect (fillPerm s f : Nat → E) (s + 2 * j + 1) (5 + x) z = zero := by
    intro j x z hj hx hz
    unfold thetaDefect
    rw [hD j x z hj hx hz, hP j _ z hj (Nat.mod_lt _ (by decide)) hz,
      hP j _ _ hj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), xorE_bit,
      show (5 + x + 4) % 5 = (x + 4) % 5 by omega, show (5 + x + 1) % 5 = (x + 1) % 5 by omega]
    exact sub_self _
  refine ⟨fillPerm_cells s f, hA, ?_, hO⟩
  refine ⟨fun x z hx hz => ?_, fun x z hx hz => ?_, fun x z hx hz => hth 0 x z (by omega) hx hz, fun l z hl hz => ?_, hrc,
    fun j x z hj hx hz => ?_, fun j x z hj hx hz => ?_, fun j x z hj hx hz => hth (j + 1) x z (by omega) hx hz, fun j z hj hz => ?_,
    fun j l z hj hl hz => ?_, fun l z hl hz => ?_⟩
  · unfold col0Defect
    rw [hP 0 x z (by omega) hx hz, hC 0 x z (by omega) hx hz, show s + 1 - 1 = s from rfl,
      sumTo_congr 5 (fun y hy => hA (x + 5 * y) z (by omega) hz), sum_col_bits]
    exact col_honest f x z
  · rw [hP 0 x z (by omega) hx hz]
    exact bitDefect_bit _
  · unfold sigma0Defect
    rw [hS 0 (by omega) l z hl hz, show s + 2 * 0 + 2 - 2 = s from rfl, hA l z hl hz,
      show s + 2 * 0 + 2 - 1 = s + 2 * 0 + 1 from rfl, hD 0 _ z (by omega) (Nat.mod_lt _ (by decide)) hz, xorE_bit]
    exact sub_self _
  · unfold colDefect
    rw [show s + 2 * j + 3 = s + 2 * (j + 1) + 1 by omega, hP (j + 1) x z (by omega) hx hz, hC (j + 1) x z (by omega) hx hz,
      show s + 2 * (j + 1) + 1 = s + 2 * j + 3 by omega, sumTo_congr 5 (fun y _ => hin j (x + 5 * y) z hj hz), sum_col_bits]
    exact col_honest _ x z
  · rw [show s + 2 * j + 3 = s + 2 * (j + 1) + 1 by omega, hP (j + 1) x z (by omega) hx hz]
    exact bitDefect_bit _
  · have h0 := hin j 0 z hj hz
    unfold inAt at h0
    rw [ite_eq_left rfl] at h0
    unfold iotaDefect
    rw [h0, chiAt_bits (q := s + 2 * j + 3 - 1) (hS j (by omega)), hrc j z (by omega) hz, xorE_bit]
    show sub (bitE (roundB (stAfter f j) (rc12.getD j 0) (64 * 0 + z))) _ = zero
    rw [roundB_chi _ _ 0 z hz]
    exact sub_self _
  · unfold sigmaDefect
    have ha : (if l = 0 then (fillPerm s f (cellAt (s + 2 * j + 4 - 1) 25 z) : E)
        else chiAt (fillPerm s f) (s + 2 * j + 4 - 2) l z) = bitE (stAfter f (j + 1) (64 * l + z)) := by
      have h := hin j l z hj hz
      unfold inAt at h
      exact h
    rw [ha, show s + 2 * j + 4 = s + 2 * (j + 1) + 2 by omega, hS (j + 1) (by omega) l z hl hz,
      show s + 2 * (j + 1) + 2 - 1 = s + 2 * (j + 1) + 1 from rfl, hD (j + 1) _ z (by omega) (Nat.mod_lt _ (by decide)) hz, xorE_bit]
    exact sub_self _
  · unfold outDefect
    rw [hO l z hl hz]
    show sub (bitE (roundB (stAfter f 11) (rc12.getD 11 0) (64 * l + z))) _ = zero
    rw [roundB_chi _ _ l z hz]
    by_cases h0 : l = 0
    · subst h0
      rw [ite_eq_left rfl, chiAt_bits (q := s + 25 - 1) (hS 11 (by omega)), hrc 11 z (by omega) hz, xorE_bit]
      exact sub_self _
    · rw [ite_eq_right h0, chiAt_bits (q := s + 25 - 1) (hS 11 (by omega)), decide_eq_false h0, Bool.false_and, Bool.xor_false]
      exact sub_self _

end KeccakTable

#assert_std_axioms perm_bits perm_words fillPerm_cells fillPerm_perm

end Dsig.LastProof
