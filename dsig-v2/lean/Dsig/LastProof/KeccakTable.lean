-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.KeccakRow
import Dsig.LastProof.Wired

/-!
# `Dsig.LastProof.KeccakTable` — rounds of `Keccak-p[1600, 12]` in the rows of the last proof's table

The table of `Dsig.LastProof.Wired` is rows of 32 words of 64 cells, a cell a digit below five and a word its digits read modulo two
(`memWord`). A state of the permutation is 25 words of one row, and a round is three rows:

    row `a`        words 0 .. 24   the state before
    row `a + 1`    words 0 .. 4    the theta offsets `D`, one word a column
                   words 5 .. 9    the low digit of the carries of (theta)
                   words 10 .. 14  their high digit
    row `a + 2`    words 0 .. 24   the carries of (chi)
    row `a + 3`    words 0 .. 24   the state after                    word 27: the round's constant (fixed)

The state after is the next round's state before, so a permutation is 37 rows: 13 states, 12 rows of offsets and 12 of carries.

A round is the two families of identities of `Dsig.LastProof.KeccakRow`, one equation of the field at every cell of the offsets and of the
state after (`thetaDefect`, `chiDefect`). Their terms are cells of the table at fixed places; the highest is a product of two sums of two.

* `round_of_defects`: in a table of digits whose constant word is the round's, where the equations hold at every cell they hold over the
  integers (`RoundIds`), because neither side reaches the characteristic.
* `perm_of_defects`, `perm_words`: twelve rounds with the constants `rc12`: the 25 words of the last state are `keccakP12` of the first.
* `defects_of_honest`: a table that holds a state's bits, the round's offsets, its output and the carries `thetaCarry`, `chiCarry` (digits
  below five, `honest_digits`) satisfies every equation.
* `fillPerm`, `fillPerm_perm`: such a table exists for every first state, at the rows above; so the statement is of something.

The theorems before `permAt` are of words at any addresses (`RoundAt`, `PermAt`); the rows above are one such choice.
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

/-- Bit `u` of the word at an address is its digit `u` read modulo two. -/
theorem testBit_memWord (T : Nat → E) (a u : Nat) (hu : u < 64) : (memWord T a).val.testBit u = odd (wordDig T a u) := by
  unfold memWord
  rw [testBit_limbOf, decide_eq_true hu, Bool.true_and]
  unfold blockDigits
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
  rfl

/-- Digit `n % 64` of word `n / 64` of the words at the addresses `w`: 25 words as 1,600 digits, five as 320. -/
def lanesDig (T : Nat → E) (w : Nat → Nat) (n : Nat) : Nat := wordDig T (w (n / 64)) (n % 64)

theorem lanesDig_kn (T : Nat → E) (w : Nat → Nat) (l z : Nat) (hz : z < 64) : lanesDig T w (kn l z) = wordDig T (w l) z := by
  unfold lanesDig kn
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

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

/-! ## A round, by the addresses of its words -/

/-- Where the words of a round are: the 25 of the state before, the five of the offsets and of each digit of their carries, the 25 of
the carries of (chi), the 25 of the state after, and the constant's. -/
structure RoundAt where
  a : Nat → Nat
  d : Nat → Nat
  lo : Nat → Nat
  hi : Nat → Nat
  h : Nat → Nat
  o : Nat → Nat
  rc : Nat

/-- Every word of the round is below the address `N`. -/
structure RoundAt.Fits (L : RoundAt) (N : Nat) : Prop where
  a : ∀ l, l < 25 → L.a l < N
  d : ∀ x, x < 5 → L.d x < N
  lo : ∀ x, x < 5 → L.lo x < N
  hi : ∀ x, x < 5 → L.hi x < N
  h : ∀ l, l < 25 → L.h l < N
  o : ∀ l, l < 25 → L.o l < N
  rc : L.rc < N

/-- (theta) of column `x` at place `z`, its two sides subtracted: the ten cells of columns `x - 1` and `x + 1`, less the offset and twice
the carry's two digits. -/
def thetaDefect (T : Nat → E) (L : RoundAt) (x z : Nat) : E :=
  sub (sumTo (fun y => add (T (wordCell (L.a ((x + 4) % 5 + 5 * y)) z)) (T (wordCell (L.a ((x + 1) % 5 + 5 * y)) ((z + 63) % 64)))) 5)
    (add (T (wordCell (L.d x) z)) (mul (natToRing 2) (add (T (wordCell (L.lo x) z)) (mul (natToRing 5) (T (wordCell (L.hi x) z))))))

/-- Place `z` of lane `i` after theta, rho and pi: a sum of two cells. -/
def eE (T : Nat → E) (L : RoundAt) (i z : Nat) : E :=
  add (T (wordCell (L.a (piSrc i)) (rhoSrc (piSrc i) z))) (T (wordCell (L.d (piSrc i % 5)) (rhoSrc (piSrc i) z)))

/-- (chi) of lane `l` at place `z`, its two sides subtracted. -/
def chiDefect (T : Nat → E) (L : RoundAt) (l z : Nat) : E :=
  sub (add (add (add (eE T L l z) (eE T L ((l + 2) % 5 + 5 * (l / 5)) z))
        (mul (eE T L ((l + 1) % 5 + 5 * (l / 5)) z) (eE T L ((l + 2) % 5 + 5 * (l / 5)) z)))
      (if l = 0 then T (wordCell L.rc z) else zero))
    (add (T (wordCell (L.o l) z)) (mul (natToRing 2) (T (wordCell (L.h l) z))))

theorem piSrc_lt (i : Nat) : piSrc i < 25 := by
  unfold piSrc
  omega

theorem rhoSrc_lt (l z : Nat) : rhoSrc l z < 64 := Nat.mod_lt _ (by decide)

/-- (theta) of cells that are the numbers `A`, `d`, `lo`, `hi`: the two sides of the identity over the integers, in the field. -/
theorem thetaDefect_nat (T : Nat → E) (L : RoundAt) (A : Nat → Nat) (x z d lo hi : Nat) (hz : z < 64)
    (hA : ∀ l z', l < 25 → z' < 64 → T (wordCell (L.a l) z') = natToRing (A (kn l z')))
    (hd : T (wordCell (L.d x) z) = natToRing d) (hlo : T (wordCell (L.lo x) z) = natToRing lo)
    (hhi : T (wordCell (L.hi x) z) = natToRing hi) :
    thetaDefect T L x z = sub (natToRing (thetaSum A x z)) (natToRing (d + 2 * (lo + 5 * hi))) := by
  unfold thetaDefect thetaSum
  rw [← sumTo_natToRing, hd, hlo, hhi, natToRing_add d, natToRing_mul 2, natToRing_add lo, natToRing_mul 5]
  congr 1
  apply sumTo_congr
  intro y hy
  rw [hA _ _ (by omega) hz, hA _ _ (by omega) (Nat.mod_lt _ (by decide)), natToRing_add]

theorem eE_nat (T : Nat → E) (L : RoundAt) (A D : Nat → Nat)
    (hA : ∀ l z', l < 25 → z' < 64 → T (wordCell (L.a l) z') = natToRing (A (kn l z')))
    (hD : ∀ x z', x < 5 → z' < 64 → T (wordCell (L.d x) z') = natToRing (D (64 * x + z'))) (i z : Nat) :
    eE T L i z = natToRing (eD A D i z) := by
  unfold eE eD thD
  rw [hA _ _ (piSrc_lt i) (rhoSrc_lt _ _), hD _ _ (Nat.mod_lt _ (by decide)) (rhoSrc_lt _ _), natToRing_add]

/-- (chi) of cells that are the numbers `A`, `D`, `o`, `h` and the constant's bit. -/
theorem chiDefect_nat (T : Nat → E) (L : RoundAt) (A D : Nat → Nat) (rc : UInt64) (l z o h : Nat) (hz : z < 64)
    (hA : ∀ l z', l < 25 → z' < 64 → T (wordCell (L.a l) z') = natToRing (A (kn l z')))
    (hD : ∀ x z', x < 5 → z' < 64 → T (wordCell (L.d x) z') = natToRing (D (64 * x + z')))
    (hrc : T (wordCell L.rc z) = bitE (rc.toNat.testBit z))
    (ho : T (wordCell (L.o l) z) = natToRing o) (hh : T (wordCell (L.h l) z) = natToRing h) :
    chiDefect T L l z = sub (natToRing (chiSum A D rc (64 * l + z))) (natToRing (o + 2 * h)) := by
  unfold chiDefect chiSum
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega, eE_nat T L A D hA hD, eE_nat T L A D hA hD,
    eE_nat T L A D hA hD, ho, hh, hrc, natToRing_add o, natToRing_mul 2, natToRing_add, natToRing_add, natToRing_add, natToRing_mul,
    bitE_nat]
  by_cases h0 : l = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    rfl

/-- The ten digits of (theta), each at most `c`, sum to at most `10 c`. -/
theorem thetaSum_le_of (A : Nat → Nat) (c : Nat) (hA : ∀ m, A m ≤ c) (x z : Nat) : thetaSum A x z ≤ 10 * c := by
  rw [thetaSum_eq]
  have h0 := hA (kn ((x + 4) % 5) z)
  have h1 := hA (kn ((x + 1) % 5) ((z + 63) % 64))
  have h2 := hA (kn ((x + 4) % 5 + 5) z)
  have h3 := hA (kn ((x + 1) % 5 + 5) ((z + 63) % 64))
  have h4 := hA (kn ((x + 4) % 5 + 10) z)
  have h5 := hA (kn ((x + 1) % 5 + 10) ((z + 63) % 64))
  have h6 := hA (kn ((x + 4) % 5 + 15) z)
  have h7 := hA (kn ((x + 1) % 5 + 15) ((z + 63) % 64))
  have h8 := hA (kn ((x + 4) % 5 + 20) z)
  have h9 := hA (kn ((x + 1) % 5 + 20) ((z + 63) % 64))
  omega

/-- On digits below five the left side of (chi) is at most `81`. -/
theorem chiSum_le_of (A D : Nat → Nat) (hA : ∀ m, A m ≤ 4) (hD : ∀ m, D m ≤ 4) (rc : UInt64) (n : Nat) : chiSum A D rc n ≤ 81 := by
  unfold chiSum
  have he : ∀ i z, eD A D i z ≤ 8 := fun i z => Nat.add_le_add (hA _) (hD _)
  have hr : (if n / 64 = 0 then (rc.toNat.testBit (n % 64)).toNat else 0) ≤ 1 := by
    split
    · exact Bool.toNat_le _
    · exact Nat.zero_le _
  have hm := Nat.mul_le_mul (he ((n / 64 + 1) % 5 + 5 * (n / 64 / 5)) (n % 64)) (he ((n / 64 + 2) % 5 + 5 * (n / 64 / 5)) (n % 64))
  have h1 := he (n / 64) (n % 64)
  have h2 := he ((n / 64 + 2) % 5 + 5 * (n / 64 / 5)) (n % 64)
  omega

/-- **A round of the table.** In a table of digits whose constant word is `rc`, where (theta) and (chi) hold in the field at every cell of
the offsets and of the state after, they hold over the integers: the digits are a round's (`RoundIds`), so the state after, read modulo two,
is `roundB` of the state before (`round_of_identities`). `p` is any number below which the numbers are distinct in the field. -/
theorem round_of_defects (p : Nat) (hp : 81 < p)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (k : Nat) (T : Nat → E) (hT : Cells T (11 + k)) (L : RoundAt) (hL : L.Fits (32 * 2 ^ k)) (rc : UInt64)
    (hrc : ∀ z, z < 64 → T (wordCell L.rc z) = bitE (rc.toNat.testBit z))
    (hth : ∀ x z, x < 5 → z < 64 → thetaDefect T L x z = zero)
    (hchi : ∀ l z, l < 25 → z < 64 → chiDefect T L l z = zero) :
    RoundIds (lanesDig T L.a) (lanesDig T L.d) (fun n => lanesDig T L.lo n + 5 * lanesDig T L.hi n) (lanesDig T L.o)
      (lanesDig T L.h) rc := by
  have hA : ∀ l z', l < 25 → z' < 64 → T (wordCell (L.a l) z') = natToRing (lanesDig T L.a (kn l z')) := fun l z' hl hz' => by
    rw [lanesDig_kn T L.a l z' hz']
    exact cell_dig hT (hL.a l hl) hz'
  have hD : ∀ x z', x < 5 → z' < 64 → T (wordCell (L.d x) z') = natToRing (lanesDig T L.d (64 * x + z')) := fun x z' hx hz' => by
    rw [show 64 * x + z' = kn x z' from rfl, lanesDig_kn T L.d x z' hz']
    exact cell_dig hT (hL.d x hx) hz'
  have hlane : ∀ (w : Nat → Nat) (l z : Nat), z < 64 → lanesDig T w (64 * l + z) = wordDig T (w l) z := fun w l z hz =>
    lanesDig_kn T w l z hz
  refine ⟨fun x z hx hz => ?_, fun n hn => ?_⟩
  · have h := hth x z hx hz
    rw [thetaDefect_nat T L (lanesDig T L.a) x z _ _ _ hz hA (cell_dig hT (hL.d x hx) hz) (cell_dig hT (hL.lo x hx) hz)
      (cell_dig hT (hL.hi x hx) hz)] at h
    have hs := thetaSum_le_of (lanesDig T L.a) 4 (fun m => wordDig_le T _ _) x z
    have h1 := wordDig_le T (L.d x) z
    have h2 := wordDig_le T (L.lo x) z
    have h3 := wordDig_le T (L.hi x) z
    rw [hlane L.d x z hz, hlane L.lo x z hz, hlane L.hi x z hz]
    exact hinj _ _ (by omega) (by omega) (LawfulCommRing.eq_of_sub_eq_zero h)
  · have hl : n / 64 < 25 := by omega
    have hz : n % 64 < 64 := Nat.mod_lt _ (by decide)
    have h := hchi (n / 64) (n % 64) hl hz
    rw [chiDefect_nat T L (lanesDig T L.a) (lanesDig T L.d) rc (n / 64) (n % 64) _ _ hz hA hD (hrc _ hz)
      (cell_dig hT (hL.o _ hl) hz) (cell_dig hT (hL.h _ hl) hz), show 64 * (n / 64) + n % 64 = n by omega] at h
    have hs := chiSum_le_of (lanesDig T L.a) (lanesDig T L.d) (fun m => wordDig_le T _ _) (fun m => wordDig_le T _ _) rc n
    have h1 := wordDig_le T (L.o (n / 64)) (n % 64)
    have h2 := wordDig_le T (L.h (n / 64)) (n % 64)
    show chiSum _ _ rc n = wordDig T (L.o (n / 64)) (n % 64) + 2 * wordDig T (L.h (n / 64)) (n % 64)
    exact hinj _ _ (by omega) (by omega) (LawfulCommRing.eq_of_sub_eq_zero h)

/-! ## Twelve rounds -/

/-- Where the words of a permutation are: the 25 of the state after `j` rounds, and each round's offsets, carries and constant. -/
structure PermAt where
  s : Nat → Nat → Nat
  d : Nat → Nat → Nat
  lo : Nat → Nat → Nat
  hi : Nat → Nat → Nat
  h : Nat → Nat → Nat
  rc : Nat → Nat

/-- Round `j` of a permutation: from the state after `j` rounds to the state after `j + 1`. -/
def PermAt.round (P : PermAt) (j : Nat) : RoundAt := ⟨P.s j, P.d j, P.lo j, P.hi j, P.h j, P.s (j + 1), P.rc j⟩

/-- **Twelve rounds of the table.** With each round's constant word that of `rc12` and its equations holding at every cell, the digits of the
last state, read modulo two, are `Keccak-p[1600, 12]` of the first's. -/
theorem perm_of_defects (p : Nat) (hp : 81 < p)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (k : Nat) (T : Nat → E) (hT : Cells T (11 + k)) (P : PermAt) (hP : ∀ j, j < 12 → (P.round j).Fits (32 * 2 ^ k))
    (hrc : ∀ j z, j < 12 → z < 64 → T (wordCell (P.rc j) z) = bitE ((rc12.getD j 0).toNat.testBit z))
    (hth : ∀ j x z, j < 12 → x < 5 → z < 64 → thetaDefect T (P.round j) x z = zero)
    (hchi : ∀ j l z, j < 12 → l < 25 → z < 64 → chiDefect T (P.round j) l z = zero) :
    ∀ n, n < 1600 → odd (lanesDig T (P.s 12) n) = keccakP12Bits (fun m => odd (lanesDig T (P.s 0) m)) n :=
  perm_of_identities (fun j => lanesDig T (P.s j)) (fun j => lanesDig T (P.d j))
    (fun j n => lanesDig T (P.lo j) n + 5 * lanesDig T (P.hi j) n) (fun j => lanesDig T (P.h j))
    (fun j hj => round_of_defects p hp hinj k T hT (P.round j) (hP j hj) (rc12.getD j 0) (fun z hz => hrc j z hj hz)
      (fun x z hx hz => hth j x z hj hx hz) (fun l z hl hz => hchi j l z hj hl hz))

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

/-- The state whose lanes are the words at the addresses `w`. -/
def tableState (T : Nat → E) (w : Nat → Nat) : KeccakState := stateOfLanes fun l => wordU T (w l)

theorem stateBit_tableState (T : Nat → E) (w : Nat → Nat) (n : Nat) (hn : n < 1600) :
    stateBit (tableState T w) n = odd (lanesDig T w n) := by
  unfold stateBit tableState
  rw [getLaneKs_stateOfLanes _ _ (by omega)]
  exact bit_wordU T _ _ (Nat.mod_lt _ (by decide))

/-- `Keccak-p[1600, 12]` on bits reads the 1,600 bits of its argument. -/
theorem keccakP12Bits_congr {f g : Nat → Bool} (h : ∀ n, n < 1600 → f n = g n) :
    ∀ n, n < 1600 → keccakP12Bits f n = keccakP12Bits g n := by
  unfold keccakP12Bits
  generalize rc12 = l
  induction l generalizing f g with
  | nil => exact h
  | cons rc l ih => exact ih (fun n hn => roundB_congr h rc n hn)

/-- **A permutation of the table, by its words.** The 25 words of the last state are `keccakP12` of the 25 of the first. -/
theorem perm_words (p : Nat) (hp : 81 < p)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (k : Nat) (T : Nat → E) (hT : Cells T (11 + k)) (P : PermAt) (hP : ∀ j, j < 12 → (P.round j).Fits (32 * 2 ^ k))
    (hrc : ∀ j z, j < 12 → z < 64 → T (wordCell (P.rc j) z) = bitE ((rc12.getD j 0).toNat.testBit z))
    (hth : ∀ j x z, j < 12 → x < 5 → z < 64 → thetaDefect T (P.round j) x z = zero)
    (hchi : ∀ j l z, j < 12 → l < 25 → z < 64 → chiDefect T (P.round j) l z = zero) :
    tableState T (P.s 12) = keccakP12 (tableState T (P.s 0)) := by
  apply state_ext
  intro n hn
  rw [stateBit_keccakP12 _ n hn, stateBit_tableState T _ n hn, perm_of_defects p hp hinj k T hT P hP hrc hth hchi n hn]
  exact (keccakP12Bits_congr (fun m hm => stateBit_tableState T _ m hm) n hn).symm

/-! ## The honest table -/

/-- A state's bits as digits. -/
def bitN (f : Nat → Bool) (n : Nat) : Nat := (f n).toNat

/-- The theta offsets of a state, as digits. -/
def offN (f : Nat → Bool) (n : Nat) : Nat := (dB f (n / 64) (n % 64)).toNat

/-- The carry of (theta) on a state's bits: at most five, two digits. -/
def thetaCarry (f : Nat → Bool) (n : Nat) : Nat := thetaSum (bitN f) (n / 64) (n % 64) / 2

/-- The carry of (chi) on a state's bits: at most four, one digit. -/
def chiCarry (f : Nat → Bool) (rc : UInt64) (n : Nat) : Nat := chiSum (bitN f) (offN f) rc n / 2

theorem odd_bitN (f : Nat → Bool) : (fun m => odd (bitN f m)) = f := funext fun m => odd_toNat (f m)

theorem mod_two_of_odd {d : Nat} {b : Bool} (h : odd d = b) : d % 2 = b.toNat := by
  unfold odd at h
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
  · rw [h0] at h ⊢
    subst h
    rfl
  · rw [h1] at h ⊢
    subst h
    rfl

/-- A state's bits, its offsets, the round's output and the two carries satisfy the round's identities. -/
theorem honest_ids (f : Nat → Bool) (rc : UInt64) :
    RoundIds (bitN f) (offN f) (thetaCarry f) (fun n => (roundB f rc n).toNat) (chiCarry f rc) rc := by
  have hth : ∀ x z, x < 5 → z < 64 → thetaSum (bitN f) x z = offN f (64 * x + z) + 2 * thetaCarry f (64 * x + z) := by
    intro x z hx hz
    unfold offN thetaCarry
    rw [show (64 * x + z) / 64 = x by omega, show (64 * x + z) % 64 = z by omega]
    have h := mod_two_of_odd (odd_thetaSum (bitN f) x z)
    rw [odd_bitN f] at h
    omega
  have hid : RoundIds (bitN f) (offN f) (thetaCarry f) (fun n => chiSum (bitN f) (offN f) rc n % 2) (chiCarry f rc) rc :=
    ⟨hth, fun n _ => by unfold chiCarry; omega⟩
  refine ⟨hth, fun n hn => ?_⟩
  have h := round_of_identities _ _ _ _ _ rc hid n hn
  rw [odd_bitN f] at h
  have h2 := mod_two_of_odd h
  unfold chiCarry
  omega

theorem bitN_le (f : Nat → Bool) (m : Nat) : bitN f m ≤ 1 := Bool.toNat_le _

theorem offN_le (f : Nat → Bool) (m : Nat) : offN f m ≤ 1 := Bool.toNat_le _

/-- The honest carries are digits: the low digit of (theta)'s is below five and its high digit at most one; (chi)'s is at most four. -/
theorem honest_digits (f : Nat → Bool) (rc : UInt64) (n : Nat) :
    thetaCarry f n % 5 ≤ 4 ∧ thetaCarry f n / 5 ≤ 1 ∧ chiCarry f rc n ≤ 4 := by
  have h1 := thetaSum_le (bitN f) (bitN_le f) (n / 64) (n % 64)
  have h2 := chiSum_le (bitN f) (offN f) (bitN_le f) (offN_le f) rc n
  unfold thetaCarry chiCarry
  omega

/-- The words of a round hold a state's bits, its offsets, the round's output and the honest carries. -/
structure RoundAt.Honest (L : RoundAt) (T : Nat → E) (f : Nat → Bool) (rc : UInt64) : Prop where
  a : ∀ l z, l < 25 → z < 64 → T (wordCell (L.a l) z) = bitE (f (64 * l + z))
  d : ∀ x z, x < 5 → z < 64 → T (wordCell (L.d x) z) = bitE (dB f x z)
  lo : ∀ x z, x < 5 → z < 64 → T (wordCell (L.lo x) z) = natToRing (thetaCarry f (64 * x + z) % 5)
  hi : ∀ x z, x < 5 → z < 64 → T (wordCell (L.hi x) z) = natToRing (thetaCarry f (64 * x + z) / 5)
  h : ∀ l z, l < 25 → z < 64 → T (wordCell (L.h l) z) = natToRing (chiCarry f rc (64 * l + z))
  o : ∀ l z, l < 25 → z < 64 → T (wordCell (L.o l) z) = bitE (roundB f rc (64 * l + z))
  rc : ∀ z, z < 64 → T (wordCell L.rc z) = bitE (rc.toNat.testBit z)

/-- **The honest table satisfies the round.** Every equation of (theta) and (chi) holds, in any field. -/
theorem defects_of_honest (T : Nat → E) (L : RoundAt) (f : Nat → Bool) (rc : UInt64) (h : L.Honest T f rc) :
    (∀ x z, x < 5 → z < 64 → thetaDefect T L x z = zero) ∧ ∀ l z, l < 25 → z < 64 → chiDefect T L l z = zero := by
  have ids := honest_ids f rc
  have hA : ∀ l z', l < 25 → z' < 64 → T (wordCell (L.a l) z') = natToRing (bitN f (kn l z')) := fun l z' hl hz' =>
    (h.a l z' hl hz').trans (bitE_nat _)
  have hD : ∀ x z', x < 5 → z' < 64 → T (wordCell (L.d x) z') = natToRing (offN f (64 * x + z')) := fun x z' hx hz' => by
    rw [h.d x z' hx hz', bitE_nat]
    unfold offN
    rw [show (64 * x + z') / 64 = x by omega, show (64 * x + z') % 64 = z' by omega]
  refine ⟨fun x z hx hz => ?_, fun l z hl hz => ?_⟩
  · rw [thetaDefect_nat T L (bitN f) x z _ _ _ hz hA (hD x z hx hz) (h.lo x z hx hz) (h.hi x z hx hz), ids.theta x z hx hz,
      Nat.mod_add_div]
    exact sub_self _
  · rw [chiDefect_nat T L (bitN f) (offN f) rc l z (roundB f rc (64 * l + z)).toNat (chiCarry f rc (64 * l + z)) hz hA hD (h.rc z hz)
      ((h.o l z hl hz).trans (bitE_nat _)) (h.h l z hl hz), ids.chi (64 * l + z) (by omega)]
    exact sub_self _

/-! ## The rows -/

/-- The words of the round whose state before is row `a`: the offsets and their carries one row down, the carries of (chi) two, the state
after three, with the constant in its word 27. -/
def roundAt (a : Nat) : RoundAt where
  a := fun l => 32 * a + l
  d := fun x => 32 * (a + 1) + x
  lo := fun x => 32 * (a + 1) + (5 + x)
  hi := fun x => 32 * (a + 1) + (10 + x)
  h := fun l => 32 * (a + 2) + l
  o := fun l => 32 * (a + 3) + l
  rc := 32 * (a + 3) + 27

/-- The words of the permutation whose first state is row `s`: 37 rows. -/
def permAt (s : Nat) : PermAt where
  s := fun j l => 32 * (s + 3 * j) + l
  d := fun j x => 32 * (s + 3 * j + 1) + x
  lo := fun j x => 32 * (s + 3 * j + 1) + (5 + x)
  hi := fun j x => 32 * (s + 3 * j + 1) + (10 + x)
  h := fun j l => 32 * (s + 3 * j + 2) + l
  rc := fun j => 32 * (s + 3 * j + 3) + 27

theorem permAt_round (s j : Nat) : (permAt s).round j = roundAt (s + 3 * j) := rfl

theorem roundAt_fits (a k : Nat) (ha : a + 3 < 2 ^ k) : (roundAt a).Fits (32 * 2 ^ k) where
  a := fun l hl => by show 32 * a + l < _; omega
  d := fun x hx => by show 32 * (a + 1) + x < _; omega
  lo := fun x hx => by show 32 * (a + 1) + (5 + x) < _; omega
  hi := fun x hx => by show 32 * (a + 1) + (10 + x) < _; omega
  h := fun l hl => by show 32 * (a + 2) + l < _; omega
  o := fun l hl => by show 32 * (a + 3) + l < _; omega
  rc := by show 32 * (a + 3) + 27 < _; omega

/-- The cell of word `b` of row `r`. -/
theorem wordCell_row (r b u : Nat) (hb : b < 32) : wordCell (32 * r + b) u = cellAt r b u := by
  unfold wordCell
  rw [show (32 * r + b) / 32 = r by omega, show (32 * r + b) % 32 = b by omega]

/-- The state after `j` rounds, on bits. -/
def stAfter (f : Nat → Bool) : Nat → Nat → Bool
  | 0 => f
  | j + 1 => roundB (stAfter f j) (rc12.getD j 0)

theorem stAfter_twelve (f : Nat → Bool) : stAfter f 12 = keccakP12Bits f := rfl

/-- Cell `u` of word `b` of row `q` of the honest rows of a permutation on the bits `f`: states in rows `0, 3, ..`, each round's offsets
and their carries one row after its state, the carries of (chi) two after, the constant in word 27 of the state after. -/
def fillRow (f : Nat → Bool) (q b u : Nat) : E :=
  if 37 ≤ q then zero
  else if q % 3 = 0 then
    if b < 25 then bitE (stAfter f (q / 3) (64 * b + u))
    else if b = 27 ∧ 0 < q then bitE ((rc12.getD (q / 3 - 1) 0).toNat.testBit u)
    else zero
  else if q % 3 = 1 then
    if b < 5 then bitE (dB (stAfter f (q / 3)) b u)
    else if b < 10 then natToRing (thetaCarry (stAfter f (q / 3)) (64 * (b - 5) + u) % 5)
    else if b < 15 then natToRing (thetaCarry (stAfter f (q / 3)) (64 * (b - 10) + u) / 5)
    else zero
  else
    if b < 25 then natToRing (chiCarry (stAfter f (q / 3)) (rc12.getD (q / 3) 0) (64 * b + u))
    else zero

/-- The honest table of the permutation of the bits `f` whose first state is row `s`; zero in every other row. -/
def fillPerm (s : Nat) (f : Nat → Bool) (x : Nat) : E :=
  if x / 2048 < s then zero else fillRow f (x / 2048 - s) (x % 32) (x / 32 % 64)

theorem fillRow_digit (f : Nat → Bool) (q b u : Nat) : ∃ d, d ≤ 4 ∧ (fillRow f q b u : E) = natToRing d := by
  have hb : ∀ c : Bool, ∃ d, d ≤ 4 ∧ (bitE c : E) = natToRing d := fun c =>
    ⟨c.toNat, Nat.le_trans (Bool.toNat_le c) (by omega), bitE_nat c⟩
  have hz : ∃ d, d ≤ 4 ∧ (zero : E) = natToRing d := ⟨0, by omega, rfl⟩
  unfold fillRow
  split
  · exact hz
  split
  · split
    · exact hb _
    split
    · exact hb _
    · exact hz
  split
  · split
    · exact hb _
    split
    · exact ⟨_, (honest_digits _ 0 _).1, rfl⟩
    split
    · exact ⟨_, Nat.le_trans (honest_digits _ 0 _).2.1 (by omega), rfl⟩
    · exact hz
  · split
    · exact ⟨_, (honest_digits _ _ _).2.2, rfl⟩
    · exact hz

/-- The honest table is of digits. -/
theorem fillPerm_cells (s : Nat) (f : Nat → Bool) (n : Nat) : Cells (fillPerm s f : Nat → E) n := by
  intro x _
  unfold fillPerm
  split
  · exact ⟨0, by omega, rfl⟩
  · exact fillRow_digit f _ _ _

theorem fillPerm_at (s : Nat) (f : Nat → Bool) (q b u : Nat) (hb : b < 32) (hu : u < 64) :
    (fillPerm s f (wordCell (32 * (s + q) + b) u) : E) = fillRow f q b u := by
  rw [wordCell_row _ _ _ hb]
  unfold fillPerm cellAt
  rw [show (b + 32 * u + 2048 * (s + q)) / 2048 = s + q by omega, show (b + 32 * u + 2048 * (s + q)) % 32 = b by omega,
    show (b + 32 * u + 2048 * (s + q)) / 32 % 64 = u by omega, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The honest rows hold each round's honest words. -/
theorem fillPerm_honest (s : Nat) (f : Nat → Bool) (j : Nat) (hj : j < 12) :
    ((permAt s).round j).Honest (fillPerm s f : Nat → E) (stAfter f j) (rc12.getD j 0) where
  a := fun l z hl hz => by
    show fillPerm s f (wordCell (32 * (s + 3 * j) + l) z) = _
    rw [fillPerm_at s f _ l z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hl, show 3 * j / 3 = j by omega]
  d := fun x z hx hz => by
    show fillPerm s f (wordCell (32 * (s + (3 * j + 1)) + x) z) = _
    rw [fillPerm_at s f _ x z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hx, show (3 * j + 1) / 3 = j by omega]
  lo := fun x z hx hz => by
    show fillPerm s f (wordCell (32 * (s + (3 * j + 1)) + (5 + x)) z) = _
    rw [fillPerm_at s f _ (5 + x) z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (3 * j + 1) / 3 = j by omega, show 5 + x - 5 = x by omega]
  hi := fun x z hx hz => by
    show fillPerm s f (wordCell (32 * (s + (3 * j + 1)) + (10 + x)) z) = _
    rw [fillPerm_at s f _ (10 + x) z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show (3 * j + 1) / 3 = j by omega, show 10 + x - 10 = x by omega]
  h := fun l z hl hz => by
    show fillPerm s f (wordCell (32 * (s + (3 * j + 2)) + l) z) = _
    rw [fillPerm_at s f _ l z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hl, show (3 * j + 2) / 3 = j by omega]
  o := fun l z hl hz => by
    show fillPerm s f (wordCell (32 * (s + 3 * (j + 1)) + l) z) = _
    rw [fillPerm_at s f _ l z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hl, show 3 * (j + 1) / 3 = j + 1 by omega]
    rfl
  rc := fun z hz => by
    show fillPerm s f (wordCell (32 * (s + (3 * j + 3)) + 27) z) = _
    rw [fillPerm_at s f _ 27 z (by omega) hz]
    unfold fillRow
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega⟩,
      show (3 * j + 3) / 3 - 1 = j by omega]

/-- **The rows can always be filled.** For every first state `f` and every row `s` with 37 rows from it in the table, the honest table is
of digits, holds `f` in the 25 words of row `s`, has each round's constant in its place, and satisfies every equation of the twelve
rounds; so its last state's words are `keccakP12` of its first's. -/
theorem fillPerm_perm (p : Nat) (hp : 81 < p)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (s k : Nat) (hs : s + 36 < 2 ^ k) (f : Nat → Bool) :
    Cells (fillPerm s f : Nat → E) (11 + k) ∧
    (∀ n, n < 1600 → stateBit (tableState (fillPerm s f : Nat → E) ((permAt s).s 0)) n = f n) ∧
    (∀ j z, j < 12 → z < 64 →
      (fillPerm s f (wordCell ((permAt s).rc j) z) : E) = bitE ((rc12.getD j 0).toNat.testBit z)) ∧
    (∀ j x z, j < 12 → x < 5 → z < 64 → thetaDefect (fillPerm s f : Nat → E) ((permAt s).round j) x z = zero) ∧
    (∀ j l z, j < 12 → l < 25 → z < 64 → chiDefect (fillPerm s f : Nat → E) ((permAt s).round j) l z = zero) ∧
    tableState (fillPerm s f : Nat → E) ((permAt s).s 12) = keccakP12 (tableState (fillPerm s f : Nat → E) ((permAt s).s 0)) := by
  have hrc : ∀ j z, j < 12 → z < 64 →
      (fillPerm s f (wordCell ((permAt s).rc j) z) : E) = bitE ((rc12.getD j 0).toNat.testBit z) := fun j z hj hz =>
    (fillPerm_honest s f j hj).rc z hz
  have hth : ∀ j x z, j < 12 → x < 5 → z < 64 → thetaDefect (fillPerm s f : Nat → E) ((permAt s).round j) x z = zero :=
    fun j x z hj hx hz => (defects_of_honest _ _ _ _ (fillPerm_honest s f j hj)).1 x z hx hz
  have hchi : ∀ j l z, j < 12 → l < 25 → z < 64 → chiDefect (fillPerm s f : Nat → E) ((permAt s).round j) l z = zero :=
    fun j l z hj hl hz => (defects_of_honest _ _ _ _ (fillPerm_honest s f j hj)).2 l z hl hz
  refine ⟨fillPerm_cells s f _, fun n hn => ?_, hrc, hth, hchi, ?_⟩
  · rw [stateBit_tableState _ _ n hn]
    have ha := (fillPerm_honest (E := E) s f 0 (by omega)).a (n / 64) (n % 64) (by omega) (Nat.mod_lt _ (by decide))
    show odd (dig (fillPerm s f (wordCell (((permAt s).round 0).a (n / 64)) (n % 64)) : E)) = f n
    rw [ha, dig_bitE, show 64 * (n / 64) + n % 64 = n by omega]
    exact odd_toNat _
  · exact perm_words p hp hinj k _ (fillPerm_cells s f _) (permAt s)
      (fun j hj => by rw [permAt_round]; exact roundAt_fits _ k (by omega)) hrc hth hchi

end KeccakTable

#assert_std_axioms round_of_defects perm_of_defects perm_words honest_ids honest_digits defects_of_honest fillPerm_cells fillPerm_perm

end Dsig.LastProof
